import OMAStatements.S_oeis_a301743
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A301743. Ten short differences and a sparse-range estimate

Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Original question by Eric Angelini and Jean-Marc Falcoz at https://oeis.org/A301743.
Statement by Sudharsan Rajendiran. The three validity lemmas are from @qxy2003.
The finite seed and guarded cut are adapted from #400065 and #385781 by
@bjquinn after @brennanmceachran and @qxy2003. The branching deficit
estimate follows StuckTransfer by Liuning Peng with Antigravity. Apache-2.0.

H counts distinct values below X=10^n. A pair at distance h is counted
when its smaller value is below X and both values occur. The first
condition bounds the combined count at distances 1 through 9, the second
tests distance 10 on a subsequence. Both are open.

The key quantitative issue is the zero-density case. Mark values having a
forward neighbour within ten and charge their parents. The resulting
two-step recurrence has growth at most 31/10, below the square root of ten.
Thus even one cutoff with small normalized pair count has a positive
absolute density bound. Independently, a telescoping boundary estimate
shows that the deficit of actual neighbours divided by X tends to zero.
-/

namespace OMA.R_oeis_a301743_R3
open OMA.S_oeis_a301743
open scoped Classical

/-- Eventual upper bound on the total number of pairs at the nine
distances strictly less than the decimal base. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a →
    let T := fun n : ℕ => (Finset.range (10^n)).filter (fun x => ∃ i, a i=x)
    let B := fun n : ℕ => ∑ d ∈ Finset.range 9,
      ((T n).filter (fun x => ∃ i, a i=x+(d+1))).card
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L*10^n*B n ≤ (9*L+1)*(T n).card^2

/-- A subsequence upper bound on pairs with the same units digit and
difference exactly ten. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a →
    let T := fun n : ℕ => (Finset.range (10^n)).filter (fun x => ∃ i, a i=x)
    let B := fun n : ℕ => ((T n).filter (fun x => ∃ i, a i=x+10)).card
    ∀ L N : ℕ, ∃ n ≥ N, L*10^n*B n ≤ (L+1)*(T n).card^2

theorem decay (G E : ℕ → ℕ) (h : ∀ n, G (n+1)+E n ≤ 10*G n) (L : ℕ) :
    ∃ N, ∀ n ≥ N, L*E n ≤ 10^n := by
  have ex : ∃ m : ℕ, ∃ k : ℕ, 10*L*G k / 10^k = m := ⟨_,0,rfl⟩
  let m := Nat.find ex
  obtain ⟨k,hk⟩ := Nat.find_spec ex
  have small (n : ℕ) (kn : k ≤ n) : 10*L*G n < (m+1)*10^n := by
    induction n, kn using Nat.le_induction with
    | base =>
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mp
      rw [hk]
      exact Nat.lt_succ_self m
    | succ n _ ih =>
      have g := Nat.mul_le_mul_left (10*L) (h n)
      rw [Nat.mul_add,Nat.mul_left_comm (10*L) 10] at g
      rw [pow_succ',Nat.mul_left_comm (m+1) 10]
      omega
  refine ⟨k,?_⟩
  intro n hn
  have b : m*10^(n+1) ≤ 10*L*G (n+1) :=
    (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.find_min' ex ⟨n+1,rfl⟩)
  rw [pow_succ',Nat.mul_left_comm m 10,Nat.mul_assoc 10 L] at b
  have t := Nat.mul_le_mul_left L (h n)
  rw [Nat.mul_add,Nat.mul_left_comm L 10] at t
  have f := small n hn
  rw [Nat.add_mul,one_mul,Nat.mul_assoc 10 L] at f
  omega


theorem prefix_extendible {a : ℕ → ℕ} (hex : ∃ f, Valid f) (ha : IsLexEarliest a)
    (n : ℕ) : ∃ f, Valid f ∧ ∀ i < n, f i = a i := by
  induction n with
  | zero =>
    obtain ⟨f, hf⟩ := hex
    exact ⟨f, hf, by omega⟩
  | succ n ih =>
    obtain ⟨g, hg, hag⟩ := ih
    let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}
    have hS : S.Nonempty := ⟨g n, g, hg, hag, rfl⟩
    obtain ⟨f, hf, haf, hlast⟩ := Nat.sInf_mem hS
    refine ⟨f, hf, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hj | rfl
    · exact haf i hj
    · exact hlast.trans (ha _).symm

theorem digitStr_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    digitStr f n = digitStr g n := by
  apply List.flatMap_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem valid_of_lex {a : ℕ → ℕ} (hex : ∃ f, Valid f) (ha : IsLexEarliest a) : Valid a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (i+1)
    rw [← ha' i (by omega)]
    exact hf.1 i
  · intro i j h
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (max i j + 1)
    apply hf.2.1
    rwa [ha' i (by omega), ha' j (by omega)]
  · intro n m
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (max n (m+1))
    have hn : digitStr f n = digitStr a n := digitStr_congr fun i hi => ha' i (by omega)
    have hm : digitStr (fun i => f i + f (i+1)) m =
        digitStr (fun i => a i + a (i+1)) m :=
      digitStr_congr fun i hi => by rw [ha' i (by omega), ha' (i+1) (by omega)]
    rw [← hn, ← hm]
    exact hf.2.2 n m

-- Adapted from the guarded cut of #400065, based on @bjquinn in #385781.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem parser {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Valid a ∧ a 0=1 ∧ a 3=8 ∧
    ∀ i ≥ 12, ∀ m d : ℕ, ∀ w : List ℕ, 0 < m → d≠0 →
      (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m).reverse ++ d::w → ∃ j < i, a j=m := by
  let digits (x : ℕ) := (Nat.digits 10 x).reverse
  let sums (a : ℕ → ℕ) (i : ℕ) := a i + a (i+1)
  have step (a : ℕ → ℕ) (n : ℕ) : digitStr a (n+1) = digitStr a n ++ digits (a n) := by
    simp [digitStr,digits,List.range_succ]
  have pref (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : digitStr a n <+: digitStr a m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih => exact ih.trans ⟨_,(step a (n+k)).symm⟩
  have agree {a f : ℕ → ℕ} {n : ℕ} (h : ∀ i<n, a i=f i) : digitStr a n = digitStr f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step,step f,ih (fun i hi => h i (by omega)),h n (by omega)]
  let fib (t r k : ℕ) :=
    (Nat.rec (motive := fun _ => ℕ × ℕ) (t,r) (fun _ z => (z.2,z.1+z.2)) k).1
  have fib_pos {t r : ℕ} (ht : 0<t) (hr : 0<r) (k : ℕ) : 0 < fib t r k := by
    induction k using Nat.twoStepInduction with
    | zero => exact ht
    | one => exact hr
    | more k ih _ => change 0 < fib t r k + _; omega

  have extend (a : ℕ → ℕ) (n r : ℕ) (pos : ∀ i≤n,0<a i)
      (inj : ∀ i≤n, ∀ j≤n, a i = a j → i=j)
      (fresh : ∀ i≤n, a i<r)
      (sync : digitStr (sums a) n = digitStr a (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i≤n, f i = a i) ∧ f (n+1) = r := by
    let u := fib (a n) r
    let f (i : ℕ) := if i<n then a i else u (i-n)
    have after (k : ℕ) : f (n+k) = u k := by simp [f]
    have before (i : ℕ) (hi : i≤n) : f i=a i := by
      rcases lt_or_eq_of_le hi with h|rfl
      · simp [f,h]
      · simp [f,u,fib]
    have h0 := pos n le_rfl
    have hr : 0<r := lt_trans h0 (fresh n le_rfl)
    have up : StrictMono u := strictMono_nat_of_lt_succ (by
      intro k
      cases k with
      | zero => exact fresh n le_rfl
      | succ k => change u (k+1)<u k+u (k+1); have := fib_pos h0 hr k; dsimp [u] at *; omega)
    have beyond {i j : ℕ} (hi : i≤n) (hj : n<j) : f i<f j := by
      rw [before i hi, show j=n+(j-n) by omega,after]
      exact (fresh i hi).trans_le (up.monotone (show 1≤j-n by omega))
    have fi : Function.Injective f := by
      intro i j e
      by_cases hi : i≤n <;> by_cases hj : j≤n
      · exact inj i hi j hj ((before i hi).symm.trans (e.trans (before j hj)))
      · exact False.elim ((beyond hi (by omega)).ne e)
      · exact False.elim ((beyond hj (by omega)).ne e.symm)
      · have ee : u (i-n)=u (j-n) := by simpa [f,show ¬i<n by omega,show ¬j<n by omega] using e
        have := up.injective ee
        omega
    have fp (i : ℕ) : 0<f i := by
      by_cases h : i≤n
      · rw [before i h]; exact pos i h
      · simp only [f,if_neg (show ¬i<n by omega)]; exact fib_pos h0 hr _
    have align (k : ℕ) : digitStr (sums f) (n+k) = digitStr f (n+k+2) := by
      induction k with
      | zero =>
        rw [Nat.add_zero,step f (n+1),after]
        have left := agree (a := sums f) (f := sums a) (n:=n) (fun i h => by
          simp [sums,before i (by omega),before (i+1) (by omega)])
        rw [left,sync,agree (a:=f) (f:=a) (n:=n+1) (fun i h => before i (by omega))]
        rfl
      | succ k ih =>
        change digitStr (sums f) ((n+k)+1) = digitStr f ((n+k+2)+1)
        rw [step (sums f) (n+k),step f (n+k+2),ih]
        congr 2
        change f (n+k)+f (n+(k+1)) = f (n+(k+2))
        rw [after,after,after]
    refine ⟨f,⟨fp,fi,?_⟩,before,after 1⟩
    intro N M
    have h := pref (sums f) (show M ≤ n+(N+M) by omega)
    rw [align] at h
    exact List.prefix_or_prefix_of_prefix (pref f (show N ≤ n+(N+M)+2 by omega)) h

  let compat (A B : List ℕ) : Prop := A <+: B ∨ B <+: A
  have digits_start {v : ℕ} (hv : 0<v) : ∃ h t, digits v = h::t ∧ h≠0 := by
    have hne : (Nat.digits 10 v) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne'
    have h := Nat.getLast_digit_ne_zero 10 hv.ne'
    rw [List.getLast_eq_head_reverse hne] at h
    change (digits v).head _ ≠ 0 at h
    have nz : digits v ≠ [] := fun eq => hne (List.reverse_eq_nil_iff.mp eq)
    exact ⟨(digits v).head nz,(digits v).tail,(List.cons_head_tail nz).symm,h⟩
  have cancel {A B P : List ℕ} : compat (P++A) (P++B) ↔ compat A B := by
    simp [compat]
  have mismatch {d e : ℕ} {x y : List ℕ} (hc : compat (d::x) (e::y)) : d=e := by
    rcases hc with ⟨t,h⟩|⟨t,h⟩ <;> simp_all
  have valid_cuts (f : ℕ → ℕ) (hf : Valid f) (n m : ℕ) :
      compat (digitStr f n) (digitStr (sums f) m) ∧
      (∀ t, digitStr (sums f) m ≠ digitStr f n ++ 0::t) ∧
      (∀ t, digitStr f n ≠ digitStr (sums f) m ++ 0::t) := by
    refine ⟨hf.2.2 n m,?_,?_⟩
    · intro t ht
      obtain ⟨h,r,hr,hn⟩ := digits_start (hf.1 n)
      have hc : compat (digitStr f (n+1)) (digitStr (sums f) m) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc))
    · intro t ht
      have hpos : 0<sums f m := by dsimp [sums]; have := hf.1 m; omega
      obtain ⟨h,r,hr,hn⟩ := digits_start hpos
      have hc : compat (digitStr f n) (digitStr (sums f) (m+1)) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc)).symm

  let put (a : ℕ → ℕ) (n m i : ℕ) := if i=n then m else a i
  have insert_at (a : ℕ → ℕ) (ha : Valid a) (n m r : ℕ)
      (hm : 0 < m) (miss : ∀ i<n, a i≠m)
      (large : ∀ i<n, a i<r) (hmr : m<r)
      (sync : digitStr (sums (put a n m)) n = digitStr (put a n m) (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i<n, f i=a i) ∧ f n=m := by
    let b := put a n m
    have pre (i : ℕ) (h : i<n) : b i = a i := by simp [b,put,h.ne]
    have atn : b n=m := by simp [b,put]
    have pos (i : ℕ) (h : i≤n) : 0<b i := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact ha.1 i
      · rwa [atn]
    have fresh (i : ℕ) (h : i≤n) : b i<r := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact large i h
      · rwa [atn]
    have inj (i : ℕ) (hi : i≤n) (j : ℕ) (hj : j≤n) (e : b i=b j) : i=j := by
      rcases lt_or_eq_of_le hi with hi|rfl <;> rcases lt_or_eq_of_le hj with hj|rfl
      · exact ha.2.1 ((pre i hi).symm.trans (e.trans (pre j hj)))
      · exact False.elim (miss i hi ((pre i hi).symm.trans (e.trans atn)))
      · exact False.elim (miss j hj ((pre j hj).symm.trans (e.symm.trans atn)))
      · rfl
    obtain ⟨f,hf,hpre,_⟩ := extend b n r pos inj fresh sync
    exact ⟨f,hf,fun i hi => (hpre i hi.le).trans (pre i hi),(hpre n le_rfl).trans atn⟩

  -- Numeric dominance alone needs a tie condition on lengths.
  let safe (a : ℕ → ℕ) (n r : ℕ) : Prop :=
    digitStr (sums a) n = digitStr a (n+1) ++ digits r ∧
    (∀ i ≤ n, a i < r) ∧
    ((∀ i ≤ n, (digits (a i)).length < (digits r).length) ∨
      (digits (a n)).length = (digits r).length)

  let cut (r x : ℕ) : Prop :=
    ∃ u, digits r = digits x ++ u ∧ ∀ v, u ≠ 0::v

  have len_mono {x y : ℕ} (h : x ≤ y) : (digits x).length ≤ (digits y).length := by
    simp only [digits,List.length_reverse]
    rw [Nat.digits_length_le_iff (by decide : 1<10)]
    exact lt_of_le_of_lt h ((Nat.digits_length_le_iff (by decide : 1<10) y).mp le_rfl)

  have lt_by_len {x y : ℕ} (h : (digits x).length < (digits y).length) : x < y :=
    lt_of_not_ge (fun h' => h.not_ge (len_mono h'))

  have normal {u : List ℕ} (h : ∀ x ∈ u, x < 10) (h0 : ∀ v, u ≠ 0::v) :
      ∃ r, digits r = u := by
    refine ⟨Nat.ofDigits 10 u.reverse, ?_⟩
    unfold digits
    rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using h) ?_, List.reverse_reverse]
    intro hn
    rw [List.getLast_eq_head_reverse hn]
    cases u with
    | nil => simp at hn
    | cons x l =>
      have hx : x ≠ 0 := by rintro rfl; exact h0 l rfl
      simpa using hx

  have dig_bound (v : ℕ) : ∀ d ∈ digits v, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [digits] using hd : d ∈ Nat.digits 10 v)

  -- A proper cut either preserves a strict length gap or creates one.
  have transition {a : ℕ → ℕ} {n r x : ℕ} (hs : safe a n r) (hp : 0 < a n)
      (hx : 0 < x) (hc : cut r x) :
      ∃ s, (∀ i ≤ n, a i < s) ∧ x < s ∧
      (((∀ i ≤ n, (digits (a i)).length < (digits s).length) ∧
         (digits x).length < (digits s).length) ∨ (digits x).length = (digits s).length) ∧
      digitStr (sums a) n ++ digits (a n + x) =
        digitStr a (n+1) ++ digits x ++ digits s := by
    obtain ⟨hs,hi,hl⟩ := hs
    obtain ⟨u,hu,hn⟩ := hc
    have hy := len_mono (Nat.le_add_left x (a n))
    have hz := len_mono (Nat.le_add_right (a n) x)
    cases u with
    | nil =>
      have hr : r = x := Nat.digits_inj_iff.mp (List.reverse_injective (by simpa [digits] using hu : (Nat.digits 10 r).reverse = (Nat.digits 10 x).reverse))
      subst x
      refine ⟨a n + r, fun i h => (hi i h).trans_le (Nat.le_add_left _ _), by omega, ?_, by rw [hs]⟩
      rcases hy.eq_or_lt with h|h
      · exact Or.inr h
      · exact Or.inl ⟨fun i h' => lt_of_le_of_lt (len_mono (hi i h').le) h,h⟩
    | cons d v =>
      obtain ⟨s,he⟩ := normal (u := (d::v) ++ digits (a n+x)) (by
        intro b hb
        rcases List.mem_append.mp hb with h|h
        · apply dig_bound r b; rw [hu]; exact List.mem_append_right _ h
        · exact dig_bound _ b h) (by
          intro w hw
          have hd := (List.cons.inj hw).1
          exact hn v (by rw [hd]))
      have h1 := congrArg List.length hu
      have h2 := congrArg List.length he
      simp only [List.length_append,List.length_cons] at h1 h2
      have hshort (i : ℕ) (h : i ≤ n) : (digits (a i)).length < (digits s).length := by
        rcases hl with l|l
        · have := l i h; omega
        · have := len_mono (hi i h).le; omega
      have hxs : (digits x).length < (digits s).length := by omega
      refine ⟨s,fun i h => lt_by_len (hshort i h),lt_by_len hxs,Or.inl ⟨hshort,hxs⟩,?_⟩
      rw [hs,hu,he]
      simp only [List.append_assoc]

  have insert_cut {a : ℕ → ℕ} {n r x : ℕ} (hv : Valid a) (hs : safe a n r)
      (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨s,hlt,hx',_,he⟩ := transition hs (hv.1 n) hx hc
    apply insert_at a hv (n+1) x s hx (fun i h => miss i (by omega)) (fun i h => hlt i (by omega)) hx'
    have hp (i : ℕ) (h : i ≤ n) : put a (n+1) x i = a i := by
      simp [put,show i ≠ n+1 by omega]
    have hq : put a (n+1) x (n+1) = x := by simp [put]
    have l : digitStr (sums (put a (n+1) x)) n = digitStr (sums a) n :=
      agree (fun i h => by simp [sums,hp i (by omega),hp (i+1) (by omega)])
    have m : digitStr (put a (n+1) x) (n+1) = digitStr a (n+1) :=
      agree (fun i h => hp i (by omega))
    rw [step (sums _) n,step (put _ _ _) (n+1),l,m,hq,show sums (put a (n+1) x) n = a n + x by
      simp only [sums,hp n le_rfl,hq]]
    exact he

  have lex_bound {a : ℕ → ℕ} {n r x : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      a (n+1) ≤ x := by
    obtain ⟨f,hf,he,hx'⟩ := insert_cut hv hs hx miss hc
    rw [ha (n+1)]
    exact Nat.sInf_le ⟨f,hf,he,hx'⟩

  have actual_cut {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : cut r (a (n+1)) := by
    have hle : a (n+1) ≤ r := lex_bound ha hv hs ((hv.1 n).trans (hs.2.1 n le_rfl))
      (fun i h => (hs.2.1 i h).ne) ⟨[],by simp,by simp⟩
    have hlen := len_mono hle
    obtain ⟨hc,h0,_⟩ := valid_cuts a hv (n+1+1) n
    rw [step a (n+1),hs.1] at hc h0
    have hpre : digits (a (n+1)) <+: digits r := by
      rcases cancel.mp hc with h|⟨u,hu⟩
      · exact h
      · have ht := congrArg List.length hu
        rw [List.length_append] at ht
        have nil : u = [] := List.length_eq_zero_iff.mp (by omega)
        rw [nil,List.append_nil] at hu
        rw [hu]
    obtain ⟨u,hu⟩ := hpre
    refine ⟨u,hu.symm,fun v he => h0 v ?_⟩
    rw [← hu,he,List.append_assoc]

  have advance {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : ∃ s, safe a (n+1) s := by
    obtain ⟨s,hlt,hx,hl,he⟩ := transition hs (hv.1 n) (hv.1 _) (actual_cut ha hv hs)
    refine ⟨s,?_,?_,?_⟩
    · rw [step (sums a) n,step a (n+1)]
      exact he
    · intro i hi
      rcases lt_or_eq_of_le hi with h|rfl
      · exact hlt i (by omega)
      · exact hx
    · rcases hl with ⟨hl,hl'⟩|h
      · left
        intro i hi
        rcases lt_or_eq_of_le hi with h|rfl
        · exact hl i (by omega)
        · exact hl'
      · exact Or.inr h

  -- Check the seed with the kernel, including all smaller positive candidates.
  let seed (i : ℕ) := [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0

  have seed_extend : ∃ f, Valid f ∧ ∀ i ≤ 11, f i = seed i := by
    have pos : ∀ i : Fin 12, 0 < seed i := by decide
    have inj : ∀ i j : Fin 12, seed i = seed j → i = j := by decide
    have gt : ∀ i : Fin 12, seed i < 9100 := by decide
    have sync : digitStr (sums seed) 11 = digitStr seed 12 ++ digits 9100 := by decide
    obtain ⟨f,hf,hpre,_⟩ := extend seed 11 9100 (fun i hi => pos ⟨i,by omega⟩)
      (fun i hi j hj e => congrArg Fin.val (inj ⟨i,by omega⟩ ⟨j,by omega⟩ e))
      (fun i hi => gt ⟨i,by omega⟩) sync
    exact ⟨f,hf,hpre⟩

  let fits (U V : List ℕ) : Bool :=
    (U.isPrefixOf V && (V.drop U.length).head? != some 0) ||
    (V.isPrefixOf U && (U.drop V.length).head? != some 0)

  have fits_ok (a : ℕ → ℕ) (hv : Valid a) (n m : ℕ) :
      fits (digitStr a n) (digitStr (sums a) m) = true := by
    obtain ⟨hc,h0,h1⟩ := valid_cuts a hv n m
    unfold fits
    rw [Bool.or_eq_true]
    rcases hc with ⟨t,ht⟩|⟨t,ht⟩
    · left
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h0 u ht.symm
        simp [hd]
    · right
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h1 u ht.symm
        simp [hd]

  let allowed (n x : ℕ) : Bool :=
    fits (digitStr (put seed n x) (n+1)) (digitStr (sums (put seed n x)) n)

  have rejected : ∀ n : Fin 12, ∀ x : Fin (seed n), 0 < (x : ℕ) →
      allowed n x = true → ∃ i : Fin n, seed i = x := by decide +kernel

  have initial {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) :
      ∀ i ≤ 11, a i = seed i := by
    obtain ⟨f,hf,hpre⟩ := seed_extend
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have high : a n ≤ seed n := by
        rw [ha n]
        exact Nat.sInf_le ⟨f,hf,fun i h => (hpre i (by omega)).trans (ih i h (by omega)).symm,hpre n hn⟩
      by_contra hne
      have low := high.lt_of_ne hne
      have he (i : ℕ) (h : i ≤ n) : put seed n (a n) i = a i := by
        rcases lt_or_eq_of_le h with h'|rfl
        · simp [put,h'.ne,ih i h' (by omega)]
        · simp [put]
      have he' : allowed n (a n) = true := by
        unfold allowed
        have hp : digitStr (put seed n (a n)) (n+1) = digitStr a (n+1) := agree (fun i h => he i (by omega))
        have hq : digitStr (sums (put seed n (a n))) n = digitStr (sums a) n := agree
          (fun i h => by simp only [sums,he i (by omega),he (i+1) (by omega)])
        rw [hp,hq]
        exact fits_ok a hv _ _
      obtain ⟨i,hi⟩ := rejected ⟨n,by omega⟩ ⟨a n,low⟩ (hv.1 n) he'
      have ilt : i.val < n := i.isLt
      have eq := hv.2.1 ((ih i.val ilt (by omega)).trans hi)
      omega

  have first_safe {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) : safe a 11 9100 := by
    have h := initial ha hv
    have sh : digitStr (sums a) 11 = digitStr (sums seed) 11 :=
      agree (fun i hi => by simp only [sums,h i (by omega),h (i+1) (by omega)])
    have th : digitStr a 12 = digitStr seed 12 := agree (fun i hi => h i (by omega))
    have hh : ∀ i : Fin 12, (digits (seed i)).length < (digits 9100).length := by decide
    have ht (i : ℕ) (hi : i ≤ 11) : (digits (a i)).length < (digits 9100).length := by
      rw [h i hi]; exact hh ⟨i,by omega⟩
    refine ⟨?_,fun i hi => lt_by_len (ht i hi),Or.inl ht⟩
    rw [sh,th]
    decide

  have safe_forever {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) (n : ℕ)
      (hn : 11 ≤ n) : ∃ r, safe a n r := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨9100,first_safe ha hv⟩
    | succ n hn ih =>
      obtain ⟨r,hr⟩ := ih
      exact advance ha hv hr

  have queue_rule {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (n : ℕ) (h : 11 ≤ n) :
      ∃ r, safe a n r ∧ cut r (a (n+1)) ∧
      ∀ x, 0 < x → cut r x → (∀ i ≤ n, a i ≠ x) →
        a (n+1) ≤ x ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨r,hr⟩ := safe_forever ha hv n h
    exact ⟨r,hr,actual_cut ha hv hr,fun x hx hc hm =>
      ⟨lex_bound ha hv hr hx hm hc, insert_cut hv hr hx hm hc⟩⟩

  obtain ⟨w0,good,_⟩ := seed_extend
  have hv := valid_of_lex ⟨w0,good⟩ ha
  refine ⟨hv,initial ha hv 0 (by decide),initial ha hv 3 (by decide),?_⟩
  intro n h m d u hm hd he
  change digits (a n) = digits m ++ d :: u at he
  cases n with
  | zero => omega
  | succ n =>
      obtain ⟨r,hs,⟨w,hw,_⟩,hl⟩ := queue_rule ha hv n (by omega)
      have hc : cut r m := by
        refine ⟨d :: (u ++ w),?_,by simp [hd]⟩
        rw [hw,he,List.append_assoc,List.cons_append]
      by_contra hno
      have hb := (hl m hm hc (fun i hi h' => hno ⟨i,by omega,h'⟩)).1
      have ht := len_mono hb
      rw [he,List.length_append,List.length_cons] at ht
      omega

theorem trunc {P : ℕ → Prop} (closed : ∀ x, P x → P (x/10))
    {x : ℕ} (hx : P x) (k : ℕ) : P (x/10^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have h := closed _ ih
    rwa [Nat.div_div_eq_div_mul, ←pow_succ] at h

theorem pref_closed (a : ℕ → ℕ) (x : ℕ)
    (h : ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse) :
    ∃ i ≥ 12, (Nat.digits 10 (x/10)).reverse <+: (Nat.digits 10 (a i)).reverse := by
  by_cases hz : x = 0
  · simpa [hz] using h
  obtain ⟨i,hi,hp⟩ := h
  have hd : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
    have he := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
    rwa [Nat.mod_add_div] at he
  rw [hd,List.reverse_cons] at hp
  exact ⟨i,hi,(List.prefix_append _ _).trans hp⟩

theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_filter]
    intro x _ hp hnp
    exact hnp hp

theorem small_power (r : ℕ) (h : 1000^r ≤ 9900*961^r) : r < 240 := by
  by_contra! big
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le big
  have strict : 9900*961^240 < (1000:ℕ)^240 := by decide
  have a := Nat.mul_lt_mul_of_pos_right strict (by positivity : 0 < 961^t)
  have b := Nat.mul_le_mul_left (1000^240) (Nat.pow_le_pow_left (by decide : 961≤1000) t)
  rw [ht,pow_add 1000 240,pow_add 961 240,←Nat.mul_assoc 9900] at h
  exact (a.trans_le b).not_ge h

theorem first_edge (P : ℕ → Prop) {x d : ℕ} (here : P x) (gone : ¬P (x+d)) :
    ∃ r < d, P (x+r) ∧ ¬P (x+r+1) := by
  induction d with
  | zero => exact (gone here).elim
  | succ d ih =>
    by_cases pre : P (x+d)
    · exact ⟨d,by omega,pre,gone⟩
    obtain ⟨r,l,h⟩ := ih pre
    exact ⟨r,by omega,h⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem counts (h1 : H1) (h2 : H2) {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (h1st : a 0=1) (h8 : a 3=8)
    (guard : ∀ i ≥ 12, ∀ m d : ℕ, ∀ w : List ℕ, 0 < m → d≠0 →
      (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m).reverse ++ d::w → ∃ j < i, a j=m) :
    ∀ m, 0 < m → ∃ i, a i=m := by
  let Guarded := fun (b : ℕ → ℕ) (r : ℕ) =>
    ∀ i ≥ r, ∀ m d : ℕ, ∀ w : List ℕ, 0 < m → d≠0 →
      (Nat.digits 10 (b i)).reverse = (Nat.digits 10 m).reverse ++ d::w → ∃ j < i, b j=m
  let postSeedPref := fun (b : ℕ → ℕ) (x : ℕ) =>
    ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (b i)).reverse
  let prefSet := fun (P : ℕ → Prop) (n : ℕ) => (Finset.range (10^n)).filter P
  let rightDef := fun (P : ℕ → Prop) (n : ℕ) =>
    (prefSet P n).filter fun x => ∃ d < 10, ¬P (10*x+d)
  let termsBelow := fun (b : ℕ → ℕ) (n : ℕ) =>
    (Finset.range (10^n)).filter fun x => ∃ i, b i=x
  let H := fun (b : ℕ → ℕ) (n : ℕ) => (termsBelow b n).card
  let A := fun (b : ℕ → ℕ) (n : ℕ) => (prefSet (postSeedPref b) n).card
  let starts := fun (b : ℕ → ℕ) (n d : ℕ) => (termsBelow b n).filter fun x => ∃ i, b i=x+(d+1)
  let pairs := fun (b : ℕ → ℕ) (n : ℕ) => ∑ d ∈ Finset.range 10, (starts b n d).card
  let flagged := fun (b : ℕ → ℕ) (n : ℕ) => (Finset.range 10).biUnion (starts b n)
  let kept := fun (b : ℕ → ℕ) (j n : ℕ) => termsBelow b (j+2) \
      (Finset.range 100 ∪ (Finset.range 12).image b ∪ flagged b n)
  let clean := fun (b : ℕ → ℕ) (j n : ℕ) => (kept b j n).filter (fun x => x/10 ∉ flagged b n)
  let edge := fun (P : ℕ → Prop) (n : ℕ) => (prefSet P n).filter (fun x => ¬P (x+1))
  let budget := fun (b : ℕ → ℕ) (n : ℕ) =>
    153*A b n + 13*(edge (postSeedPref b) n).card + 26
  let light := fun (b : ℕ → ℕ) (k n : ℕ) =>
    k+2 ≤ n ∧ (10^k*10^n)*pairs b n ≤ (10*10^k+1)*(H b n)^2
  let loss := fun (b : ℕ → ℕ) (n : ℕ) => 10*H b n-pairs b n
  have step {a : ℕ → ℕ} (cut : Guarded a 12) (n : ℕ) :
      A a (n+1) ≤ A a n + 9*(H a n+1) := by
    let P := prefSet (postSeedPref a) n
    let Q := termsBelow a n
    let T := P.image (fun x => 10*x)
    let U := (Finset.Ico 1 10 ×ˢ insert 0 Q).image (fun z => z.1+10*z.2)
    have sub : prefSet (postSeedPref a) (n+1) ⊆ T ∪ U := by
      intro x hx
      obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hx
      have lt := Finset.mem_range.mp hl
      have hq : x/10 < 10^n := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr
        (by rw [←pow_succ];exact lt)
      by_cases hz : x%10=0
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨x/10,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,pref_closed a _ hp⟩,by omega⟩)
      · obtain ⟨i,hi,p⟩ := hp
        have e := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (Or.inl hz)
        rw [Nat.mod_add_div] at e
        obtain ⟨w,hw⟩ := p
        rw [e,List.reverse_cons,List.append_assoc] at hw
        have mem : x/10 ∈ insert 0 Q := by
          by_cases h : x/10=0
          · exact Finset.mem_insert.mpr (Or.inl h)
          obtain ⟨j,_,he⟩ := cut i hi (x/10) _ w (by omega) hz hw.symm
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,j,he⟩)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(x%10,x/10),Finset.mem_product.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,mem⟩,Nat.mod_add_div x _⟩)
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le ?_))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Nat.card_Ico]
    exact Nat.mul_le_mul_left 9 (Finset.card_insert_le _ _)

  have A_succ_add_R_le (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
      (prefSet P (t + 1)).card + (rightDef P t).card ≤ 10 * (prefSet P t).card := by
    let All := prefSet P t ×ˢ Finset.range 10
    let Present := All.filter (fun p => P (10 * p.1 + p.2))
    let Missing := All.filter (fun p => ¬ P (10 * p.1 + p.2))
    have hsplit : Present.card + Missing.card = All.card :=
      card_filter_add_not All (fun p => P (10 * p.1 + p.2))
    have hAll : All.card = 10 * (prefSet P t).card := by
      dsimp only [All]
      rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
    have hPres : (prefSet P (t + 1)).card ≤ Present.card := by
      have hsub : (prefSet P (t + 1)).image (fun y => (y / 10, y % 10)) ⊆ Present := by
        intro p hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
        simp only [prefSet, Finset.mem_filter, Finset.mem_range] at hy
        obtain ⟨hy_lt, hyP⟩ := hy
        have hq_lt : y / 10 < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
        have hmod_lt : y % 10 < 10 := Nat.mod_lt y (by decide)
        have hy_eq : 10 * (y / 10) + y % 10 = y := Nat.div_add_mod y 10
        simp only [Present, All, prefSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨hq_lt, hdiv y hyP⟩, hmod_lt⟩, by rwa [hy_eq]⟩
      have hinj : Set.InjOn (fun y => (y / 10, y % 10)) ↑(prefSet P (t + 1)) := by
        intro y1 _ y2 _ heq
        have h1 : y1 / 10 = y2 / 10 := congrArg Prod.fst heq
        have h2 : y1 % 10 = y2 % 10 := congrArg Prod.snd heq
        omega
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hMiss : (rightDef P t).card ≤ Missing.card := by
      have hsub : rightDef P t ⊆ Missing.image Prod.fst := by
        intro z hz
        simp only [rightDef, Finset.mem_filter] at hz
        obtain ⟨hzA, c, hc10, hnot⟩ := hz
        refine Finset.mem_image.mpr ⟨(z, c), ?_, rfl⟩
        simp only [Missing, All, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hzA, hc10⟩, hnot⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    omega

  have force {a : ℕ → ℕ} (cut : Guarded a 12) {x d : ℕ} (hx : 0<x)
      (hd : d ≠ 0) (dl : d < 10) (p : postSeedPref a (10*x+d)) : ∃ i, a i=x := by
    obtain ⟨i,hi,w,e⟩ := p
    rw [Nat.add_comm (10*x),Nat.digits_add 10 (by decide) d x dl (Or.inl hd),
        List.reverse_cons,List.append_assoc] at e
    obtain ⟨j,_,h⟩ := cut i hi x d w hx hd e.symm
    exact ⟨j,h⟩

  have pairs_bound (a : ℕ → ℕ) (n : ℕ) : pairs a n ≤ 10*H a n := by
    calc
      pairs a n ≤ ∑ _d ∈ Finset.range 10, H a n :=
        Finset.sum_le_sum (fun d _ => Finset.card_filter_le _ _)
      _ = 10*H a n := by simp

  have one_pair {n : ℕ} (hn : 0 < n) : 0 < pairs a n := by
    have h1 := h1st
    have mem : 1 ∈ starts a n 6 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.one_lt_pow hn.ne' (by decide)),0,h1⟩,3,h8⟩
    exact (Finset.card_pos.mpr ⟨1,mem⟩).trans_le (Finset.single_le_sum
      (f:=fun d => (starts a n d).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by decide : 6<10)))

  have flagged_le (a : ℕ → ℕ) (n : ℕ) :
      (flagged a n).card ≤ pairs a n := Finset.card_biUnion_le

  have separate {a : ℕ → ℕ} {n x y : ℕ} (hx : x ∈ termsBelow a n)
      (hy : y ∈ termsBelow a n) (ok : x ∉ flagged a n) (lt : x < y) :
      x+10 < y := by
    by_contra! no
    obtain ⟨_,i,e⟩ := Finset.mem_filter.mp hy
    apply ok
    refine Finset.mem_biUnion.mpr ⟨y-x-1,Finset.mem_range.mpr (by omega),?_⟩
    exact Finset.mem_filter.mpr ⟨hx,i,by omega⟩

  have close_eq {a : ℕ → ℕ} {n x y : ℕ} (hx : x ∈ termsBelow a n)
      (hy : y ∈ termsBelow a n) (ax : x ∉ flagged a n) (ay : y ∉ flagged a n)
      (lx : x ≤ y+10) (ly : y ≤ x+10) : x=y := by
    rcases lt_trichotomy x y with l|e|g
    · exact (ly.not_gt (separate hx hy ax l)).elim
    · exact e
    · exact (lx.not_gt (separate hy hx ay g)).elim

  have facts {a : ℕ → ℕ} {j n x : ℕ} (jn : j+2 ≤ n) (hx : x ∈ kept a j n) :
      100 ≤ x ∧ x < 10^(j+2) ∧ x ∈ termsBelow a n ∧ x ∉ flagged a n ∧
      postSeedPref a x := by
    obtain ⟨t,h⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨l,i,e⟩ := Finset.mem_filter.mp t
    have lo := Finset.mem_range.mp l
    have big : 100 ≤ x := by
      by_contra! small
      exact h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr small)))
    have late : 12 ≤ i := by
      by_contra! sm
      exact h (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr sm,e⟩)))
    exact ⟨big,lo, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lo.trans_le (Nat.pow_le_pow_right (by decide) jn)),i,e⟩,
      fun hf => h (Finset.mem_union_right _ hf), i,late,by rw [e]⟩

  have charge {a : ℕ → ℕ} {j n : ℕ} (jn : j+2 ≤ n) :
      H a (j+2) ≤ (clean a j n).card + 112 + 2*pairs a n := by
    let V := kept a j n \ clean a j n
    have inj : Set.InjOn (fun x : ℕ => x/10) V := by
      intro x hx y hy eq
      obtain ⟨_,_,tx,nx,_⟩ := facts jn (Finset.mem_sdiff.mp hx).1
      obtain ⟨_,_,ty,ny,_⟩ := facts jn (Finset.mem_sdiff.mp hy).1
      change x/10 = y/10 at eq
      exact close_eq tx ty nx ny (by omega) (by omega)
    have sb : V.image (fun x => x/10) ⊆ flagged a n := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hx
      by_contra miss
      exact no (Finset.mem_filter.mpr ⟨yes,miss⟩)
    have h1 := Finset.card_le_card sb
    rw [Finset.card_image_of_injOn inj] at h1
    have cover : termsBelow a (j+2) ⊆ (clean a j n ∪ V) ∪
        (Finset.range 100 ∪ (Finset.range 12).image a ∪ flagged a n) := by
      intro x hx
      by_cases h : x ∈ Finset.range 100 ∪ (Finset.range 12).image a ∪ flagged a n
      · exact Finset.mem_union_right _ h
      apply Finset.mem_union_left
      by_cases c : x ∈ clean a j n
      · exact Finset.mem_union_left _ c
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,h⟩,c⟩)
    have c := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))))
    rw [Finset.card_range] at c
    have q := flagged_le a n
    have e : ((Finset.range 12).image a).card ≤ 12 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    unfold H
    omega

  have columns {a : ℕ → ℕ} (ha : Guarded a 12)
      {j n x : ℕ} (jn : j+2 ≤ n) (hx : x ∈ clean a j n) :
      x/100 ∈ prefSet (postSeedPref a) j ∧
      ((x/10)%10 ≠ 0 → x/100 ∈ termsBelow a j) ∧
      (x%10 ≠ 0 → x/10 ∈ termsBelow a n) := by
    obtain ⟨big,small,mem,_,pre⟩ := facts jn (Finset.mem_filter.mp hx).1
    have lt : x/100 < 10^j := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr
      rw [pow_add] at small
      exact small
    have child (z : ℕ) (hz : 10 ≤ z) (p : postSeedPref a z) (nz : z%10 ≠ 0) :
        ∃ i, a i = z/10 := by
      apply force ha (by omega : 0 < z/10)
        nz (by omega)
      rwa [Nat.add_comm,Nat.mod_add_div]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,trunc (pref_closed a) pre 2⟩,?_,?_⟩
    · intro nz
      have h := child (x/10) (by omega) (pref_closed a x pre) nz
      rw [Nat.div_div_eq_div_mul] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,h⟩
    · intro nz
      have h := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),child x (by omega) pre nz⟩

  have six_labels {a : ℕ → ℕ} (ha : Guarded a 12)
      {j n : ℕ} (jn : j+2 ≤ n) :
      (clean a j n).card ≤ A a j + 5*H a j := by
    let label := fun x : ℕ =>
      if x/100 ∈ termsBelow a j ∧ x%10=0 then (x/10)%10/2+1 else 0
    let f := fun x : ℕ => (x/100,label x)
    have inj : Set.InjOn f (clean a j n) := by
      intro x hx y hy eq
      obtain ⟨_,_,tx,nx,_⟩ := facts jn (Finset.mem_filter.mp hx).1
      obtain ⟨_,_,ty,ny,_⟩ := facts jn (Finset.mem_filter.mp hy).1
      obtain ⟨_,cx,px⟩ := columns ha jn hx
      obtain ⟨_,cy,py⟩ := columns ha jn hy
      have eq1 : x/100=y/100 := congrArg Prod.fst eq
      have eq2 : label x=label y := congrArg Prod.snd eq
      unfold label at eq2
      rw [eq1] at eq2 cx
      by_cases hit : y/100 ∈ termsBelow a j
      · simp only [hit,true_and] at eq2
        by_cases lx : x%10=0
        · rw [if_pos lx] at eq2
          by_cases ly : y%10=0
          · rw [if_pos ly] at eq2
            exact close_eq tx ty nx ny (by omega) (by omega)
          rw [if_neg ly] at eq2
          omega
        rw [if_neg lx] at eq2
        have ly : y%10 ≠ 0 := by
          intro e
          rw [if_pos e] at eq2
          omega
        have ax := (Finset.mem_filter.mp hx).2
        have ay := (Finset.mem_filter.mp hy).2
        have same := close_eq (px lx) (py ly) ax ay (by omega) (by omega)
        exact close_eq tx ty nx ny (by omega) (by omega)
      · have a1 : (x/10)%10=0 := by by_contra h;exact hit (cx h)
        have a2 : (y/10)%10=0 := by by_contra h;exact hit (cy h)
        exact close_eq tx ty nx ny (by omega) (by omega)
    have sub : (clean a j n).image f ⊆
        (prefSet (postSeedPref a) j ×ˢ {0}) ∪ (termsBelow a j ×ˢ Finset.Icc 1 5) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      by_cases h : x/100 ∈ termsBelow a j ∧ x%10=0
      · apply Finset.mem_union_right
        refine Finset.mem_product.mpr ⟨h.1,?_⟩
        change label x ∈ Finset.Icc 1 5
        rw [show label x = (x/10)%10/2+1 by unfold label; rw [if_pos h]]
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨(columns ha jn hx).1,
        Finset.mem_singleton.mpr (show label x=0 by unfold label;rw [if_neg h])⟩
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_singleton,
      mul_one,Finset.card_product,Nat.card_Icc] at h
    change (clean a j n).card ≤ (prefSet (postSeedPref a) j).card + 5*(termsBelow a j).card
    rw [Nat.mul_comm 5]
    exact h

  have two_steps {a : ℕ → ℕ} (ha : Guarded a 12) {j n : ℕ} (jn : j+2 ≤ n) :
      H a (j+2) ≤ A a j + 5*H a j + 112 + 2*pairs a n :=
    (charge jn).trans (Nat.add_le_add_right (Nat.add_le_add_right (six_labels ha jn) _) _)

  have a_max (a : ℕ → ℕ) (j : ℕ) : A a j ≤ 10^j :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le

  have h_max (a : ℕ → ℕ) (j : ℕ) : H a j ≤ 10^j :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le

  have envelope {a : ℕ → ℕ} (ha : Guarded a 12)
      (m n : ℕ) (low : pairs a n < 10*10^m) :
      ∀ r : ℕ, m+r ≤ n →
        10^r * (A a (m+r) + 2*pairs a n + 113) ≤ 135 * 31^r * 10^m ∧
        10^r * (H a (m+r) + 1) ≤ 30 * 31^r * 10^m := by
    let B := fun j => A a j + 2*pairs a n + 113
    let G := fun j => H a j + 1
    have b (j) : B (j+1) ≤ B j + 9*G j := by
      have h := step ha j
      unfold B G
      omega
    have g (j : ℕ) (hj : j+2 ≤ n) : G (j+2) ≤ B j + 5*G j := by
      have h := two_steps ha hj
      unfold B G
      omega
    have pos : 0 < 10^m := by positivity
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      cases r with
      | zero =>
        have x := a_max a m
        have y := h_max a m
        simp only [pow_zero,Nat.add_zero,one_mul,mul_one]
        constructor <;> omega
      | succ r =>
        have up := ih r (by omega) (by omega)
        change 10^r*B (m+r) ≤ 135*31^r*10^m ∧ 10^r*G (m+r) ≤ 30*31^r*10^m at up
        constructor
        · change 10^(r+1)*B (m+(r+1)) ≤ 135*31^(r+1)*10^m
          rw [←Nat.add_assoc m r 1]
          calc
            _ ≤ 10^(r+1)*(B (m+r)+9*G (m+r)) := Nat.mul_le_mul_left _ (b _)
            _ = 10*(10^r*B (m+r))+90*(10^r*G (m+r)) := by ring
            _ ≤ 10*(135*31^r*10^m)+90*(30*31^r*10^m) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ up.1) (Nat.mul_le_mul_left _ up.2)
            _ ≤ 135*31^(r+1)*10^m := by
              rw [pow_succ 31]
              nlinarith only [Nat.zero_le (31^r*10^m)]
        · cases r with
          | zero =>
            have x := h_max a (m+1)
            rw [pow_succ'] at x
            norm_num
            omega
          | succ r =>
            have prev := ih r (by omega) (by omega)
            change 10^r*B (m+r) ≤ 135*31^r*10^m ∧ 10^r*G (m+r) ≤ 30*31^r*10^m at prev
            change 10^(r+2)*G (m+(r+2)) ≤ 30*31^(r+2)*10^m
            rw [←Nat.add_assoc m r 2]
            calc
              _ ≤ 10^(r+2)*(B (m+r)+5*G (m+r)) := Nat.mul_le_mul_left _ (g _ (by omega))
              _ = 100*(10^r*B (m+r))+500*(10^r*G (m+r)) := by ring
              _ ≤ 100*(135*31^r*10^m)+500*(30*31^r*10^m) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ prev.1) (Nat.mul_le_mul_left _ prev.2)
              _ ≤ 30*31^(r+2)*10^m := by
                rw [pow_add 31 r 2]
                nlinarith only [Nat.zero_le (31^r*10^m)]

  have density_from_pairs
      {n : ℕ} (hn : 0 < n) (cost : 10^n*pairs a n ≤ 11*(H a n)^2) :
      10^n ≤ 10^121 * H a n := by
    let C := pairs a n
    have cp : 0 < C := one_pair hn
    let X := 10^n
    have base : X ≤ 10^239*C := by
      by_cases large : X ≤ C
      · exact large.trans (Nat.le_mul_of_pos_left _ (by positivity))
      let m := Nat.log 10 C
      have h : 10^m ≤ C ∧ C < 10^(m+1) :=
        (Nat.log_eq_iff (.inr ⟨by decide,cp.ne'⟩)).mp rfl
      have mn : m ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
        (h.1.trans (lt_of_not_ge large).le)
      let r := n-m
      have eq : n=m+r := by unfold r;omega
      have g : 10^r * H a n ≤ 30 * 31^r * 10^m := by
        have low : pairs a n < 10*10^m := by have h2 := h.2;rw [pow_succ'] at h2;exact h2
        have f := (envelope guard m n low r eq.ge).2
        rw [←eq] at f
        exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) f
      have t : 1000^r ≤ 9900*961^r := by
        apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (10^m)^2)
        calc
          1000^r*(10^m)^2 = (10^r)^2*(X*10^m) := by
            have xe : X = 10^m*10^r := by unfold X;rw [eq,pow_add]
            have power : (1000:ℕ)^r = (10^r)^3 := by
              rw [show (1000:ℕ)=10^3 by decide,←pow_mul,Nat.mul_comm 3 r,pow_mul]
            rw [xe,power]
            ring
          _ ≤ (10^r)^2*(11*(H a n)^2) := Nat.mul_le_mul_left _
            ((Nat.mul_le_mul_left X h.1).trans cost)
          _ = 11*(10^r*H a n)^2 := by ring
          _ ≤ 11*(30*31^r*10^m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 2)
          _ = 9900*961^r*(10^m)^2 := by
            have e : (961:ℕ)^r = (31^r)^2 := by
              rw [show (961:ℕ)=31^2 by decide,←pow_mul,Nat.mul_comm 2 r,pow_mul]
            rw [e]
            ring
      have rr : r ≤ 239 := by have := small_power r t;omega
      have ex : X = 10^r*10^m := by unfold X;rw [eq,Nat.add_comm,pow_add]
      rw [ex]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) rr) h.1
    have sq : X^2 ≤ (10^121*H a n)^2 := by
      calc
        X^2 = X*X := by ring
        _ ≤ X*(10^239*C) := Nat.mul_le_mul_left X base
        _ = 10^239*(X*C) := by ring
        _ ≤ 10^239*(11*(H a n)^2) := Nat.mul_le_mul_left _ cost
        _ ≤ (10^121*H a n)^2 := by
          rw [mul_pow,←Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide)
    by_contra! too
    exact (Nat.pow_lt_pow_left too (by decide : (2:ℕ) ≠ 0)).not_ge sq

  have edge_step (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) (n : ℕ) :
      (edge P (n+1)).card ≤ (edge P n).card + 11*(rightDef P n).card + 1 := by
    let T := (edge P n).image fun p => 10*p+9
    let S := ((rightDef P n) ×ˢ Finset.range 10).image fun z => 10*z.1+z.2
    let U := (rightDef P n).image fun p => 10*p-1
    have sub : edge P (n+1) ⊆ ((T ∪ S) ∪ U) ∪ {10^(n+1)-1} := by
      intro x hx
      obtain ⟨h,nxt⟩ := Finset.mem_filter.mp hx
      obtain ⟨l,hp⟩ := Finset.mem_filter.mp h
      have lt := Finset.mem_range.mp l
      rw [pow_succ] at lt
      have p : x/10 ∈ prefSet P n :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),closed x hp⟩
      by_cases last : x%10 = 9
      · by_cases q : P (x/10+1)
        · by_cases top : x/10+1=10^n
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by rw [pow_succ];omega))
          have bad : x/10+1 ∈ rightDef P n := by
            simp only [rightDef,Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),q⟩,0,by decide,?_⟩
            rwa [show 10*(x/10+1)+0=x+1 by omega]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x/10+1,bad,by omega⟩))
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x/10,Finset.mem_filter.mpr ⟨p,q⟩,by omega⟩)))
      have bad : x/10 ∈ rightDef P n := by
        simp only [rightDef,Finset.mem_filter]
        refine ⟨p,x%10+1,by omega,?_⟩
        rwa [show 10*(x/10)+(x%10+1)=x+1 by omega]
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(x/10,x%10),Finset.mem_product.mpr
        ⟨bad,Finset.mem_range.mpr (by omega)⟩,by change 10*(x/10)+x%10=x;omega⟩
    have t : T.card ≤ (edge P n).card := Finset.card_image_le
    have s : S.card ≤ (rightDef P n).card*10 := Finset.card_image_le.trans
      (by rw [Finset.card_product,Finset.card_range])
    have u : U.card ≤ (rightDef P n).card := Finset.card_image_le
    have b := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add t s)) u)) (Finset.card_singleton _).le))
    omega

  have shift_loss {a : ℕ → ℕ} (cut : Guarded a 12) (n d : ℕ) :
      H a n ≤ (starts a n d).card + 12 + (d+1) +
        (rightDef (postSeedPref a) n).card + (edge (postSeedPref a) n).card*(d+1) := by
    let P := postSeedPref a
    let U := (starts a n d) ∪ (Finset.range 12).image a ∪ Finset.Ico (10^n-(d+1)) (10^n)
    let V := (rightDef P n).image fun y => y-(d+1)
    let T := ((edge P n) ×ˢ Finset.range (d+1)).image fun z => z.1-z.2
    have sub : termsBelow a n ⊆ (U ∪ V) ∪ T := by
      intro x hx
      obtain ⟨l,i,e⟩ := Finset.mem_filter.mp hx
      have xl := Finset.mem_range.mp l
      by_cases k : x ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ k)
      have late : 12 ≤ i := by
        by_contra! s
        exact k (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr s,e⟩)))
      have px : P x := ⟨i,late,by rw [e]⟩
      have small : x+(d+1)<10^n := by
        by_contra! b
        exact k (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,xl⟩))
      by_cases present : P (x+(d+1))
      · have rd : x+(d+1) ∈ rightDef P n := by
          simp only [rightDef,Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,present⟩,1,by decide,?_⟩
          intro haveChild
          have hit := force cut (by omega : 0 < x+(d+1)) (by decide : 1 ≠ 0) (by decide) haveChild
          exact k (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx,hit⟩)))
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x+(d+1),rd,by omega⟩))
      obtain ⟨r,hr,py,absent⟩ := first_edge P px present
      have mem : x+r ∈ edge P n := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),py⟩,absent⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x+r,r), Finset.mem_product.mpr
        ⟨mem,Finset.mem_range.mpr hr⟩,by change x+r-r=x;omega⟩)
    have v : V.card ≤ (rightDef P n).card := Finset.card_image_le
    have t : T.card ≤ (edge P n).card*(d+1) := Finset.card_image_le.trans
      (by rw [Finset.card_product,Finset.card_range])
    have u : U.card ≤ (starts a n d).card+12+(d+1) := by
      unfold U
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
        (Finset.card_image_le.trans (Finset.card_range _).le) _)) ?_)
      rw [Nat.card_Ico]
      omega
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add u v)) t))

  have budget_step {a : ℕ → ℕ} (cut : Guarded a 12) (n : ℕ) :
      budget a (n+1) + 10*H a n ≤ 10*budget a n + pairs a n := by
    let P := postSeedPref a
    let R := (rightDef P n).card
    let B := (edge P n).card
    have every (d : ℕ) (hd : d ∈ Finset.range 10) :
        H a n ≤ (starts a n d).card+(22+R+10*B) := by
      have lt := Finset.mem_range.mp hd
      have h := shift_loss cut n d
      change H a n ≤ _ + 12 + (d+1) + R + B*(d+1) at h
      have b := Nat.mul_le_mul_left B (show d+1 ≤ 10 by omega)
      omega
    have sum := Finset.sum_le_sum every
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
    have e := edge_step P (pref_closed a) n
    have r := A_succ_add_R_le P (pref_closed a) n
    change (edge P (n+1)).card ≤ B+11*R+1 at e
    change A a (n+1) + R ≤ 10*A a n at r
    change 10*H a n ≤ pairs a n+10*(22+R+10*B) at sum
    change 153*A a (n+1)+13*(edge P (n+1)).card+26+10*H a n ≤
      10*(153*A a n+13*B+26)+pairs a n
    omega

  have termsBelow_le_prefSet_add_seed (a : ℕ → ℕ) (n : ℕ) :
      (termsBelow a n).card ≤ (prefSet (postSeedPref a) n).card + 12 := by
    have hsub : termsBelow a n ⊆ prefSet (postSeedPref a) n ∪ (Finset.range 12).image a := by
      intro x hx
      obtain ⟨hx_lt, i, hi⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union]
      by_cases hi12 : i < 12
      · right
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi12, hi⟩
      · left
        exact Finset.mem_filter.mpr ⟨hx_lt, ⟨i, by omega, by rw [hi]⟩⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hseed : ((Finset.range 12).image a).card ≤ 12 :=
      Finset.card_image_le.trans (by simp)
    omega

  have density_cap {a : ℕ → ℕ} (cut : Guarded a 12)
      {m k : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) (hk : 10*m+9 < 10^k)
      {n : ℕ} (hn : k+2 ≤ n) :
      (10*10^k+1)*H a n + 10^n ≤ 10*10^k*10^n := by
    let P := postSeedPref a
    have hole : ¬P (10*m+9) := by
      intro p
      obtain ⟨i,e⟩ := force cut hm (by decide : (9:ℕ) ≠ 0) (by decide) p
      exact miss i e
    have sub : prefSet P k ⊆ (Finset.range (10^k)).erase (10*m+9) := by
      intro x hx
      obtain ⟨l,p⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun eq => hole (eq ▸ p),l⟩
    have first : A a k + 1 ≤ 10^k := by
      have h := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk),Finset.card_range] at h
      change A a k ≤ 10^k-1 at h
      omega
    have all (j : ℕ) : A a (k+j)+10^j ≤ 10^(k+j) := by
      induction j with
      | zero => simpa using first
      | succ i ih =>
        have h := A_succ_add_R_le P (pref_closed a) (k+i)
        change A a (k+i+1)+_ ≤ 10*A a (k+i) at h
        rw [←Nat.add_assoc k i 1,pow_succ' 10 i,pow_succ' 10 (k+i)]
        omega
    let t := n-k
    have eq : k+t=n := by unfold t;omega
    have v := all t
    rw [eq] at v
    have big : 100 ≤ 10^t := Nat.pow_le_pow_right (by decide : 0 < 10) (by unfold t;omega : 2≤t)
    have e := termsBelow_le_prefSet_add_seed a n
    change H a n ≤ A a n+12 at e
    have l : 2*H a n + 10^t ≤ 2*10^n := by omega
    have u := Nat.mul_le_mul_left (10^k) l
    rw [Nat.mul_add,Nat.mul_left_comm (10^k) 2,←pow_add 10 k t,eq,Nat.mul_left_comm (10^k) 2] at u
    rw [Nat.add_mul,one_mul,Nat.mul_assoc 10,Nat.mul_assoc 10]
    omega

  have pay {a : ℕ → ℕ} (cut : Guarded a 12)
      {m k : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) (hk : 10*m+9 < 10^k)
      {n : ℕ} (good : light a k n) : H a n ≤ 10^k * loss a n := by
    have cap := density_cap cut hm miss hk good.1
    have debt : 10^k*pairs a n + H a n ≤ 10^k*(10*H a n) := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^n)
      calc
        10^n*(10^k*pairs a n+H a n) = 10^k*10^n*pairs a n+10^n*H a n := by ring
        _ ≤ (10*10^k+1)*(H a n)^2+10^n*H a n := Nat.add_le_add_right good.2 _
        _ = ((10*10^k+1)*H a n+10^n)*H a n := by ring
        _ ≤ 10*10^k*10^n*H a n := Nat.mul_le_mul_right _ cap
        _ = 10^n*(10^k*(10*H a n)) := by ring
    unfold loss
    rw [Nat.mul_sub]
    omega

  have lift (k N : ℕ) : ∃ n ≥ N, light a k n := by
    obtain ⟨M,hM⟩ := h1 a ha (2*10^k)
    obtain ⟨n,hn,z⟩ := h2 a ha (2*10^k) (N+M+k+2)
    have e : 2*10^k*10^n*(∑ d ∈ Finset.range 9, (starts a n d).card) ≤
        (9*(2*10^k)+1)*(H a n)^2 := hM n (by omega)
    have y : 2*10^k*10^n*(starts a n 9).card ≤ (2*10^k+1)*(H a n)^2 := z
    have eq : pairs a n = (∑ d ∈ Finset.range 9, (starts a n d).card) +
        (starts a n 9).card := Finset.sum_range_succ _ 9
    refine ⟨n,by omega,by omega,?_⟩
    rw [eq]
    nlinarith only [e,y]
  have decrease (n : ℕ) : budget a (n+1)+loss a n ≤ 10*budget a n := by
    have h := budget_step guard n
    have b := pairs_bound a n
    unfold loss
    omega
  intro m hm
  by_contra! miss
  let k := 10*m+9
  let W := 10^121+1
  obtain ⟨N,hN⟩ := decay (budget a) (loss a) decrease (W*10^k)
  obtain ⟨n,hn,good⟩ := lift k N
  have slip := pay guard hm miss (show 10*m+9 < 10^k from Nat.lt_pow_self (by decide)) good
  have upper : W*H a n ≤ 10^n := by
    have s := Nat.mul_le_mul_left W slip
    rw [←Nat.mul_assoc] at s
    exact s.trans (hN n hn)
  obtain ⟨n0,low⟩ := good
  have cheap : 10^n*pairs a n ≤ 11*(H a n)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<10^k)
    rw [←Nat.mul_assoc (10^k) (10^n),←Nat.mul_assoc (10^k) 11]
    have pos : 0 < 10^k := by positivity
    exact low.trans (Nat.mul_le_mul_right _ (by omega))
  have den := density_from_pairs (by omega : 0 < n) cheap
  have pos : 0 < 10^n := by positivity
  unfold W at upper
  rw [Nat.add_mul,one_mul] at upper
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301743.main := by
  intro h1 h2 a ha
  obtain ⟨hv,e,f,g⟩ := parser ha
  exact ⟨hv.2.1,hv.1,counts h1 h2 ha e f g⟩

end OMA.R_oeis_a301743_R3
