import OMAStatements.S_e_one_vs_two_cycles
import Mathlib

/-!
# Signed samples for the one cycle versus two cycles conjecture

Source: Nanongkai and Scquizzato, arXiv:2001.02191, and TCS500 TCS6505
Credit: @kumagi

The argument is related to the polynomial method of Roughgarden,
Vassilvitskii and Wang. We work with annihilating weights directly,
without encoding the program by a Boolean circuit.
-/

namespace OMA.R_e_one_vs_two_cycles_R1
open OMA.S_e_one_vs_two_cycles Finset
open scoped Classical

variable {X I M : Type} [Fintype I] [DecidableEq I]

/-- Local tests can see any chosen coalition. If the active senders can be
recognized individually, we may also test the entire sparse pattern, even
though absence of a message is not certified by any active sender. -/
theorem sparse (U : Finset X) (s : X → I → M) (w : X → ℤ)
    (A : X → Finset I) (W : Finset I) (b : ℕ)
    (size : ∀ x ∈ U, (A x).card ≤ b)
    (seen : ∀ x ∈ U, ∀ y ∈ U, ∀ i, s x i = s y i → (i ∈ A x ↔ i ∈ A y))
    (zero : ∀ S : Finset I, S.card ≤ W.card + b → ∀ g : X → ℤ,
      (∀ x ∈ U, ∀ y ∈ U, (∀ i ∈ S, s x i = s y i) → g x = g y) →
      ∑ x ∈ U, w x * g x = 0)
    (f : X → ℤ)
    (dep : ∀ x ∈ U, ∀ y ∈ U, A x = A y →
      (∀ i ∈ W ∪ A x, s x i = s y i) → f x = f y) :
    ∑ x ∈ U, w x * f x = 0 := by
  have slice (slack : ℕ) (B : Finset I) (bound : b < B.card + slack)
      (g : X → ℤ) (localG : ∀ x ∈ U, ∀ y ∈ U,
        (∀ i ∈ W ∪ B, s x i = s y i) → g x = g y) :
      ∑ x ∈ U with A x = B, w x * g x = 0 := by
    induction slack generalizing B g with
    | zero =>
      apply sum_eq_zero
      intro x hx
      obtain ⟨h,rfl⟩ := mem_filter.mp hx
      have := size x h
      omega
    | succ t ih =>
      by_cases le : B.card ≤ b
      · let v := fun x => if B ⊆ A x then g x else 0
        have z : ∑ x ∈ U, w x * v x = 0 := by
          apply zero (W ∪ B) ((card_union_le _ _).trans (by omega))
          intro x hx y hy e
          have iff : B ⊆ A x ↔ B ⊆ A y := by
            have u (i : I) (hi : i ∈ B) := seen x hx y hy i (e i (mem_union_right W hi))
            exact ⟨fun a i h => (u i h).mp (a h),fun a i h => (u i h).mpr (a h)⟩
          simp only [v,iff,localG x hx y hy e]
        rw [← sum_fiberwise U A, sum_eq_single_of_mem B (mem_univ B)] at z
        · refine Eq.trans (sum_congr rfl ?_) z
          intro x hx
          simp [v,(mem_filter.mp hx).2]
        · intro C _ ne
          by_cases sub : B ⊆ C
          · have lt := card_lt_card (show B ⊂ C from Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne.symm⟩)
            refine Eq.trans (sum_congr rfl ?_) (ih C (by omega) g ?_)
            · intro x hx
              simp [v,(mem_filter.mp hx).2,sub]
            · intro x hx y hy e
              exact localG x hx y hy (fun i hi => e i (union_subset_union Subset.rfl sub hi))
          · apply sum_eq_zero
            intro x hx
            simp [v,(mem_filter.mp hx).2,sub]
      · apply sum_eq_zero
        intro x hx
        obtain ⟨h,rfl⟩ := mem_filter.mp hx
        exact (le (size x h)).elim
  rw [← sum_fiberwise U A]
  apply sum_eq_zero
  intro B _
  let matchB (x y : X) := y ∈ U ∧ A y = B ∧ ∀ i ∈ W ∪ B, s y i = s x i
  let pick (P : X → Prop) := if h : ∃ y, P y then f (Classical.choose h) else 0
  let g (x : X) := pick (matchB x)
  have loc : ∀ x ∈ U, ∀ y ∈ U, (∀ i ∈ W ∪ B, s x i = s y i) → g x = g y := by
    intro x _ y _ e
    have eq : matchB x = matchB y := by
      funext z
      apply propext
      exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,fun i h => (c i h).trans (e i h)⟩,
        fun ⟨a,b,c⟩ => ⟨a,b,fun i h => (c i h).trans (e i h).symm⟩⟩
    exact congrArg pick eq
  refine Eq.trans (sum_congr rfl ?_) (slice (b+1) B (by omega) g loc)
  intro x hx
  obtain ⟨h,e⟩ := mem_filter.mp hx
  have ex : ∃ y, matchB x y := ⟨x,h,e,fun _ _ => rfl⟩
  unfold g pick
  rw [dif_pos ex]
  obtain ⟨m,a,d⟩ := Classical.choose_spec ex
  rw [dep x h _ m (e.trans a.symm) (by rw [e]; exact fun i hi => (d i hi).symm)]

variable {p : ℕ}

private lemma count_sources (l : List (Fin p)) (block : Fin p → List Cell) :
    (l.filter fun j => decide (block j ≠ [])).length ≤ (l.flatMap block).length := by
  induction l with
  | nil => simp
  | cons j t ih =>
    by_cases h : block j = []
    · simpa [h] using ih
    · have := List.length_pos_iff_ne_nil.mpr h
      simp [h] at ih ⊢
      omega

/-- Lift one joint observation backwards through actual adaptive routing.
The number of different senders counts headers, even for empty frames. -/
theorem delivery (U : Finset X) (R : X → Fin p → Report) (w : X → ℤ) (cap : ℕ)
    (fit : ∀ x ∈ U, ∀ i, (deliver (R x) i).data.length ≤ cap)
    (W : Finset (Fin p))
    (zero : ∀ S : Finset (Fin p), S.card ≤ W.card * (cap + 1) → ∀ g : X → ℤ,
      (∀ x ∈ U, ∀ y ∈ U, (∀ i ∈ S, R x i = R y i) → g x = g y) →
      ∑ x ∈ U, w x * g x = 0)
    (f : X → ℤ)
    (dep : ∀ x ∈ U, ∀ y ∈ U, (∀ i ∈ W, deliver (R x) i = deliver (R y) i) → f x = f y) :
    ∑ x ∈ U, w x * f x = 0 := by
  let block (x : X) (i j : Fin p) : List Cell :=
    (R x j).outgoing.flatMap fun msg =>
      if msg.1 = i.val + 1 then
        (j.val + 1, true) :: msg.2.map (fun a => (a,false))
      else []
  let senders (x : X) (i : Fin p) :=
    ((List.finRange p).filter fun j => decide (block x i j ≠ [])).toFinset
  let A (x : X) := W.biUnion (senders x)
  have mem (x : X) (j : Fin p) : j ∈ A x ↔ ∃ i ∈ W, block x i j ≠ [] := by
    simp [A,senders]
  have bnd (x : X) (hx : x ∈ U) (i : Fin p) : (senders x i).card ≤ cap := by
    refine List.toFinset_card_le _ |>.trans ((count_sources _ (block x i)).trans ?_)
    have e : ((R x i).keep.map (fun a => (a,false)) ++
        (List.finRange p).flatMap (block x i)).length ≤ cap := fit x hx i
    rw [List.length_append] at e
    omega
  refine sparse U R w A W (W.card * cap) ?_ ?_ ?_ f ?_
  · intro x hx
    exact (card_biUnion_le).trans (by
      simpa using sum_le_card_nsmul W (fun i => (senders x i).card) cap (fun i _ => bnd x hx i))
  · intro x _ y _ j h
    rw [mem,mem]
    simp only [block,h]
  · intro S hs
    apply zero S
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · intro x hx y hy eq e
    apply dep x hx y hy
    intro i hi
    have u : (List.finRange p).flatMap (block x i) =
        (List.finRange p).flatMap (block y i) := by
      apply List.flatMap_congr
      intro j _
      by_cases h : j ∈ A x
      · simp only [block,e j (mem_union_right W h)]
      · have h' : j ∉ A y := by rwa [← eq]
        have gx : block x i j = [] := by
          by_contra bad
          exact h ((mem x j).mpr ⟨i,hi,bad⟩)
        have gy : block y i j = [] := by
          by_contra bad
          exact h' ((mem y j).mpr ⟨i,hi,bad⟩)
        exact gx.trans gy.symm
    let wrap (r : Report) (l : List Cell) : Memory :=
      ⟨r.keep.map (fun a => (a,false)) ++ l,r.keep.length⟩
    exact congrArg₂ wrap (e i (mem_union_left _ hi)) u

private lemma peel (net : Network) (first : Fin p) (ω : Tape)
    (t r : ℕ) (s : Fin p → Memory)
    (ok : (simulate net first ω (t+1) r s).isSome) :
    let R := fun i : Fin p => (localRun net p i.val r ω (s i)).getD ⟨[],[],none⟩
    (∀ i, (deliver R i).data.length ≤ net.cap) ∧
    simulate net first ω (t+1) r s =
      match (R first).decision with
      | some a => some a
      | none => simulate net first ω t (r+1) (deliver R) := by
  intro R
  have step : ∃ u, roundStep net ω r s = some u := by
    cases h : roundStep net ω r s with
    | none => simp [simulate,h] at ok
    | some u => exact ⟨u,rfl⟩
  obtain ⟨u,hu⟩ := step
  have e : (∀ i, (deliver R i).data.length ≤ net.cap) ∧
      u = (deliver R,fun i => (R i).decision) := by
    unfold roundStep at hu
    dsimp only at hu
    split at hu
    · rename_i h
      have eq : (fun i : Fin p => (localRun net p i.val r ω (s i)).get (h i)) = R := by
        funext i
        unfold R
        exact Option.get_eq_getD _
      simp only [eq] at hu
      split at hu
      · refine ⟨by assumption,?_⟩
        rw [← (Option.some.inj hu)]
        congr 1
        funext i
        exact congrArg Report.decision (congrFun eq i)
      · contradiction
    · contradiction
  refine ⟨e.1,?_⟩
  rw [e.2] at hu
  rw [simulate,hu]
  rfl

/-- Cancellation on small initial coalitions propagates to the decision.
This is a finite-size statement on the imported simulator. -/
def H1 : Prop :=
  ∀ (X : Type) (U : Finset X) (w : X → ℤ) (p : ℕ) (net : Network)
    (first : Fin p) (ω : Tape) (t r : ℕ) (s : X → Fin p → Memory),
    (∀ x ∈ U, (simulate net first ω t r (s x)).isSome) →
    (∀ S : Finset (Fin p), S.card ≤ (net.cap + 2)^(t-1) → ∀ g : X → ℤ,
      (∀ x ∈ U, ∀ y ∈ U, (∀ i ∈ S, s x i = s y i) → g x = g y) →
      ∑ x ∈ U, w x * g x = 0) →
    ∀ f : Option Bool → ℤ, ∑ x ∈ U, w x * f (simulate net first ω t r (s x)) = 0

theorem cancellation : H1 := by
  intro X U w p net first ω t
  induction t generalizing U with
  | zero =>
    intro r s ok _ f
    apply sum_eq_zero
    intro x hx
    have := ok x hx
    simp [simulate] at this
  | succ t ih =>
    intro r s ok zero f
    let R (x : X) (i : Fin p) := (localRun net p i.val r ω (s x i)).getD ⟨[],[],none⟩
    let d (x : X) := (R x first).decision
    let next (x : X) := deliver (R x)
    let later (x : X) := simulate net first ω t (r+1) (next x)
    have loc (x y : X) (i : Fin p) (e : s x i = s y i) : R x i = R y i := by
      simp only [R,e]
    have step (x : X) (hx : x ∈ U) : simulate net first ω (t+1) r (s x) =
        match d x with
        | some a => some a
        | none => later x := (peel net first ω t r _ (ok x hx)).2
    let v (x : X) := if d x = none then 0 else f (d x)
    let V := U.filter fun x => d x = none
    have early : ∑ x ∈ U, w x * v x = 0 := by
      apply zero {first}
      · simp only [card_singleton]
        exact Nat.succ_le_of_lt (by positivity)
      · intro x _ y _ e
        have a : d x = d y := congrArg Report.decision (loc x y _ (e first (by simp)))
        simp only [v,a]
    have nextOK (x : X) (hx : x ∈ V) : (later x).isSome := by
      obtain ⟨h,hd⟩ := mem_filter.mp hx
      have u := ok x h
      rw [step x h,hd] at u
      exact u
    have late : ∑ x ∈ V, w x * f (later x) = 0 := by
      by_cases z : t = 0
      · apply sum_eq_zero
        intro x hx
        have := nextOK x hx
        simp [later,z,simulate] at this
      refine ih V (r+1) next nextOK ?_ f
      intro W hw g dep
      refine delivery V R w net.cap ?_ W ?_ g dep
      · intro x hx
        exact (peel net first ω t r _ (ok x (mem_filter.mp hx).1)).1
      intro S hs a ha
      rw [sum_filter]
      simp only [← mul_ite_zero]
      apply zero (insert first S)
      · have tt : t+1-1 = t-1+1 := by omega
        rw [tt,pow_succ]
        have pos : 0 < (net.cap+2)^(t-1) := by positivity
        have up := Nat.mul_le_mul_right (net.cap+1) hw
        have := card_insert_le first S
        nlinarith
      · intro x hx y hy e
        have dd : d x = d y :=
          congrArg Report.decision (loc x y _ (e first (mem_insert_self _ _)))
        by_cases dx : d x = none
        · have dy := dd.symm.trans dx
          simp only [dx,dy,if_true]
          exact ha x (mem_filter.mpr ⟨hx,dx⟩) y (mem_filter.mpr ⟨hy,dy⟩)
            (fun i hi => loc _ _ i (e i (mem_insert_of_mem hi)))
        · simp [dx,← dd]
    refine Eq.trans ?_ (show (∑ x ∈ U, w x * v x) +
        (∑ x ∈ V, w x * f (later x)) = 0 by rw [early,late,zero_add])
    unfold V
    rw [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [step x hx]
    unfold v
    cases d x <;> simp

/-- The cylinder guarantee survives every extension of the prefix,
including non-uniform extensions to infinite tapes. -/
theorem cylinder (n h : ℕ) (good : Tape → Prop) (ok : reliable h n good) :
    ∃ m : ℕ, ∀ M ≥ m, ∀ extend : (Fin M → Bool) → Tape,
      (∀ s (i : Fin M), extend s i.val = s i) →
      (∑ s : Fin M → Bool, if good (extend s) then 0 else 1 : ℕ) * n^h ≤ 2^M := by
  obtain ⟨m,hm⟩ := ok
  let hit (u : Fin m → Bool) := ∀ ω : Tape, (∀ i : Fin m, ω i.val = u i) → good ω
  have base : (∑ u : Fin m → Bool, if hit u then 0 else 1 : ℕ) * n^h ≤ 2^m := by
    have e : (∑ u : Fin m → Bool, if hit u then 0 else 1 : ℕ) =
        2^m - (univ.filter hit).card := by
      have add := card_filter_add_card_filter_not (s := univ) hit
      rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at add
      have eq (u : Fin m → Bool) : (if hit u then 0 else 1 : ℕ) =
          (if ¬ hit u then 1 else 0) := by simp
      simp only [eq,sum_boole,Nat.cast_id]
      omega
    rw [e]
    exact hm
  refine ⟨m,?_⟩
  intro M le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  intro ext okExt
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Bool) m d),Fintype.sum_prod_type]
  have up : (∑ u : Fin m → Bool, ∑ v : Fin d → Bool,
        if good (ext ((Fin.appendEquiv m d) (u,v))) then 0 else 1 : ℕ) ≤
      ∑ u : Fin m → Bool, ∑ _v : Fin d → Bool, if hit u then 0 else 1 := by
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases e : hit u
    · have a : good (ext ((Fin.appendEquiv m d) (u,v))) := by
        apply e
        intro i
        exact (okExt _ (Fin.castAdd d i)).trans (Fin.append_left u v i)
      simp [a,e]
    · simp only [e,if_false]
      split <;> omega
  refine (Nat.mul_le_mul_right _ up).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul,← mul_sum,Nat.mul_assoc]
  rw [pow_add,Nat.mul_comm (2^m)]
  exact Nat.mul_le_mul_left _ base

/-- A single tape attains the original error guarantee on average on
any finite sample. No independence between runs on different inputs. -/
theorem fix_tape (h n : ℕ) (U : Finset X) (good : X → Tape → Prop)
    (rel : ∀ x : X, reliable h n (good x)) :
    ∃ ω : Tape, (∑ x ∈ U, if good x ω then 0 else 1 : ℕ) * n^h ≤ U.card := by
  choose m hm using fun x => cylinder n h (good x) (rel x)
  let N := U.sup m
  let ext (s : Fin N → Bool) : Tape := fun i => if hi : i < N then s ⟨i,hi⟩ else false
  have e (s : Fin N → Bool) (i : Fin N) : ext s i.val = s i := by simp [ext,i.isLt]
  by_contra! no
  have low : (∑ _s : Fin N → Bool, U.card) <
      ∑ s : Fin N → Bool, (∑ x ∈ U, if good x (ext s) then 0 else 1 : ℕ) * n^h := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro s _
    exact no (ext s)
  rw [← sum_mul,sum_comm] at low
  have up : (∑ x ∈ U, ∑ s : Fin N → Bool, if good x (ext s) then 0 else 1 : ℕ) * n^h ≤
      ∑ _x ∈ U, 2^N := by
    rw [sum_mul]
    exact sum_le_sum (fun x hx => hm x N (le_sup hx) ext e)
  have bad := low.trans_le up
  simp [Nat.mul_comm] at bad

theorem pair_zero {Y : Type} [Fintype Y] (label : Y → Bool) (g : Y → ℤ)
    (σ : Equiv.Perm Y) (opp : ∀ x, label (σ x) = !(label x))
    (same : ∀ x, g (σ x) = g x) :
    ∑ x, (if label x then 1 else -1 : ℤ) * g x = 0 := by
  let F := fun x => (if label x then 1 else -1 : ℤ) * g x
  have neg (x) : F (σ x) = - F x := by
    simp only [F,same,opp]
    cases label x <;> simp
  have eq := Equiv.sum_comp σ F
  simp only [neg,sum_neg_distrib] at eq
  change ∑ x, F x = 0
  omega

theorem half_errors {Y : Type} [Fintype Y] (label : Y → Bool) (out : Y → Option Bool)
    (tot : ∀ x, (out x).isSome)
    (z : ∑ x, (if label x then 1 else -1 : ℤ) *
      (if out x = some true then 1 else -1 : ℤ) = 0) :
    2 * (∑ x, if out x = some (label x) then 0 else 1 : ℕ) = Fintype.card Y := by
  have e (x) : (if label x then 1 else -1 : ℤ) *
      (if out x = some true then 1 else -1 : ℤ) =
      1 - 2 * ((if out x = some (label x) then 0 else 1 : ℕ) : ℤ) := by
    have t := tot x
    cases h : out x with
    | none => simp [h] at t
    | some b => cases b <;> cases label x <;> norm_num
  simp only [e,sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at z
  exact_mod_cast (sub_eq_zero.mp z).symm

/-- Pack edge positions into arbitrary processor capacities. -/
theorem pack {Y : Type} (l : List Y) (q p : ℕ) (fit : l.length ≤ p * q) :
    ∃ g : Fin p → List Y, (∀ i, (g i).length ≤ q) ∧ (List.ofFn g).flatten = l := by
  induction p generalizing l with
  | zero =>
    have e : l = [] := by simpa using fit
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [e]⟩
  | succ p ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨g,hg,e⟩ := ih (l.drop q) (by rw [List.length_drop]; omega)
    refine ⟨Fin.cons (l.take q) g,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        exact List.length_take_le _ _
      · rw [Fin.cons_succ]
        exact hg j
    · rw [List.ofFn_cons,List.flatten_cons,e,List.take_append_drop]

/-- Two tracks with one independent switch at each column. The prefix
parity chooses the relabeling. Full parity determines the two wrap edges. -/
theorem switches (m : ℕ) (hm : 0 < m) :
    ∃ (edge : (Fin m → Bool) → Fin (m+m) → Edge)
      (col : Fin (m+m) → Fin m) (label : (Fin m → Bool) → Bool),
      (∀ x, ∃ π : Equiv.Perm (Fin (m+m)),
        ((List.finRange (m+m)).map (undirected ∘ edge x)).Perm (cycleEdges (label x) π)) ∧
      (∀ x y i, x (col i) = y (col i) → edge x i = edge y i) ∧
      ∀ j : Fin m, ∃ σ : Equiv.Perm (Fin m → Bool),
        (∀ x, label (σ x) = !(label x)) ∧ ∀ x i, i ≠ j → σ x i = x i := by
  let col (i : Fin (m+m)) : Fin m :=
    ⟨if i.val < m then i.val else i.val - m,by split <;> omega⟩
  let side (i : Fin (m+m)) := decide (m ≤ i.val)
  let point (j : Fin m) (b : Bool) : Fin (m+m) :=
    ⟨if b then m + j.val else j.val,by split <;> omega⟩
  have colP (j : Fin m) (b : Bool) : col (point j b) = j := by
    apply Fin.ext
    simp only [col,point]
    split_ifs <;> omega
  have sideP (j : Fin m) (b : Bool) : side (point j b) = b := by
    cases b <;> simp [side,point,j.isLt]
  have recP (i : Fin (m+m)) : point (col i) (side i) = i := by
    apply Fin.ext
    simp only [point,col,side,decide_eq_true_eq]
    split_ifs <;> omega
  let nxt (j : Fin m) : Fin m :=
    ⟨if j.val+1 = m then 0 else j.val+1,by split <;> omega⟩
  let pref (x : Fin m → Bool) (k : ℕ) :=
    (List.range k).foldl (fun b i => b ^^ (if h : i < m then x ⟨i,h⟩ else false)) false
  have step (x : Fin m → Bool) (j : Fin m) :
      pref x (j.val+1) = (pref x j.val ^^ x j) := by
    simp [pref,List.range_succ,j.isLt]
  let label (x : Fin m → Bool) := pref x m
  let edge (x : Fin m → Bool) (i : Fin (m+m)) : Edge :=
    (i.val+1,(point (nxt (col i)) (side i ^^ x (col i))).val+1)
  refine ⟨edge,col,label,?_,?_,?_⟩
  · intro x
    let move (i : Fin (m+m)) := point (col i) (side i ^^ pref x (col i).val)
    have inv : Function.Involutive move := by
      intro i
      simp only [move,colP,sideP,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,recP]
    let π : Equiv.Perm (Fin (m+m)) := ⟨move,move,inv,inv⟩
    let succI (i : Fin (m+m)) : Fin (m+m) :=
      ⟨(if label x then (i.val+1) % (m+m) else
        if i.val+1 = (m+m)/2 then 0 else if i.val+1 = m+m then (m+m)/2 else i.val+1)
        % (m+m),Nat.mod_lt _ (by omega)⟩
    have nextP (j : Fin m) (b : Bool) :
        succI (point j b) = point (nxt j) (b ^^ (if j.val+1 = m then label x else false)) := by
      apply Fin.ext
      have half : (m+m)/2 = m := by omega
      have red (u : ℕ) (lt : u < m+m) : u % (m+m) = u := Nat.mod_eq_of_lt lt
      have small : j.val+1 ≠ m+m := by omega
      have mid : m + j.val + 1 ≠ m := by omega
      have wrap : m + j.val + 1 = m+m ↔ j.val+1 = m := by omega
      cases b <;> cases e : label x <;> by_cases last : j.val+1 = m <;>
        simp [succI,point,nxt,e,last,half,small,mid,wrap] <;>
        first | omega | (rw [red _ (by omega)] <;> omega) |
          (rw [show m + j.val + 1 = m+m from wrap.mpr last,Nat.mod_self])
    have comm (i : Fin (m+m)) :
        π (succI i) = point (nxt (col (π i))) (side (π i) ^^ x (col (π i))) := by
      obtain ⟨j,b,rfl⟩ : ∃ j b, point j b = i := ⟨_,_,recP i⟩
      change move (succI (point j b)) = point (nxt (col (move (point j b))))
        (side (move (point j b)) ^^ x (col (move (point j b))))
      rw [nextP]
      simp only [move,colP,sideP,Bool.xor_assoc,← step]
      by_cases last : j.val+1 = m
      · simp [nxt,last,label,show pref x 0 = false from rfl]
      · simp [nxt,last]
    have perm : (List.finRange (m+m)).Perm ((List.finRange (m+m)).map π) := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
        ((List.nodup_finRange _).map π.injective)).mpr
      intro i
      exact iff_of_true (List.mem_finRange _) (List.mem_map.mpr
        ⟨π.symm i,List.mem_finRange _,π.apply_symm_apply _⟩)
    refine ⟨π,(perm.map (undirected ∘ edge x)).trans ?_⟩
    rw [List.map_map]
    apply List.Perm.of_eq
    unfold cycleEdges
    apply List.map_congr_left
    intro i _
    change undirected (edge x (π i)) = undirected ((π i).val+1,(π (succI i)).val+1)
    rw [comm]
  · intro x y i e
    simp only [edge,e]
  · intro j
    let flip (x : Fin m → Bool) := Function.update x j (!(x j))
    have inv : Function.Involutive flip := by
      intro x
      funext i
      by_cases e : i = j <;> simp [flip,e]
    refine ⟨⟨flip,flip,inv,inv⟩,?_,fun x i hi => Function.update_of_ne hi _ _⟩
    intro x
    have eq (k : ℕ) (le : k ≤ m) :
        pref (flip x) k = (pref x k ^^ decide (j.val < k)) := by
      induction k with
      | zero => simp [pref]
      | succ k ih =>
        let i : Fin m := ⟨k,by omega⟩
        have ih' := ih (by omega)
        rw [step (flip x) i,step x i]
        change (pref (flip x) k ^^ flip x i) = (pref x k ^^ x i ^^ decide (j.val < k+1))
        rw [ih']
        by_cases h : i = j
        · have a : j.val = k := by rw [← h]
          simp [flip,h,a]
        · have a : j.val ≠ k := fun e => h (Fin.ext e.symm)
          have b : decide (j.val < k+1) = decide (j.val < k) := by simp [show j.val < k+1 ↔ j.val < k by omega]
          rw [b,show flip x i = x i from Function.update_of_ne h _ _]
          rw [Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (decide _)]
    change pref (flip x) m = !(pref x m)
    simpa [j.isLt] using eq m le_rfl

/-- A full parity sample of legal inputs. No initial placement visible
to fewer than m / q processors can distinguish the two labels. -/
theorem sample (m p cap : ℕ) (pos : 0 < m) (space : m+m ≤ p * (cap/2)) :
    ∃ (u : (Fin m → Bool) → Fin p → List Edge) (label : (Fin m → Bool) → Bool),
      (∀ x, ∃ π : Equiv.Perm (Fin (m+m)), legal cap (label x) π (u x)) ∧
      ∀ S : Finset (Fin p), S.card * (cap/2) < m →
        ∃ σ : Equiv.Perm (Fin m → Bool), (∀ x, label (σ x) = !(label x)) ∧
          ∀ x, ∀ i ∈ S, u (σ x) i = u x i := by
  obtain ⟨edge,col,label,perm,loc,flip⟩ := switches m pos
  obtain ⟨g,small,eq⟩ := pack (List.finRange (m+m)) (cap/2) p (by simpa using space)
  let u (x : Fin m → Bool) (i : Fin p) := (g i).map (edge x)
  refine ⟨u,label,?_,?_⟩
  · intro x
    obtain ⟨π,hπ⟩ := perm x
    refine ⟨π,?_,?_⟩
    · intro i
      simp only [u,List.length_map]
      have := small i
      omega
    · have e : List.ofFn (u x) = (List.ofFn g).map (List.map (edge x)) := by
        rw [List.map_ofFn]
        rfl
      rw [e,← List.map_flatten,eq,List.map_map]
      exact hπ
  · intro S hs
    let seen := S.biUnion (fun i => (g i).toFinset.image col)
    have low : seen.card < m := by
      refine lt_of_le_of_lt (card_biUnion_le.trans ?_) hs
      simpa only [smul_eq_mul] using sum_le_card_nsmul S
        (fun i => ((g i).toFinset.image col).card) (cap/2) (fun i _ =>
          card_image_le.trans ((List.toFinset_card_le _).trans (small i)))
    obtain ⟨j,hj⟩ : ∃ j : Fin m, j ∉ seen := by
      by_contra! all
      have e : seen = univ := eq_univ_of_forall all
      simp [e] at low
    obtain ⟨σ,opp,hσ⟩ := flip j
    refine ⟨σ,opp,?_⟩
    intro x i hi
    apply List.map_congr_left
    intro a ha
    apply loc
    exact hσ x _ (fun e => hj (mem_biUnion.mpr
      ⟨i,hi,mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,e⟩⟩))

theorem finite_bound (cancel : H1) (n h t : ℕ) (hn : 6 ≤ n) (ev : Even n)
    (hh : 1 ≤ h) (net : Network) (first : Fin p)
    (space : n ≤ p * (net.cap/2))
    (sol : ∀ (one : Bool) (π : Equiv.Perm (Fin n)) (input : Fin p → List Edge),
      legal net.cap one π input →
      let out := fun ω => simulate net first ω t 0 (fun i => initial (input i))
      (∀ ω, (out ω).isSome) ∧ reliable h n (fun ω => out ω = some one)) :
    n ≤ net.cap * (net.cap + 2)^(t-1) := by
  obtain ⟨m,rfl⟩ := ev
  by_contra! bad
  obtain ⟨u,label,leg,pair⟩ := sample m p net.cap (by omega) space
  let st (x : Fin m → Bool) := fun i => initial (u x i)
  let out (x : Fin m → Bool) (ω : Tape) := simulate net first ω t 0 (st x)
  have ok (x) : (∀ ω, (out x ω).isSome) ∧
      reliable h (m+m) (fun ω => out x ω = some (label x)) := by
    obtain ⟨π,e⟩ := leg x
    exact sol _ π (u x) e
  obtain ⟨ω,good⟩ := fix_tape h (m+m) univ
    (fun x ω => out x ω = some (label x)) (fun x => (ok x).2)
  let w := fun x => if label x then (1:ℤ) else -1
  have z := cancel _ univ w p net first ω t 0 st (fun x _ => (ok x).1 ω)
  have bal : ∀ S : Finset (Fin p), S.card ≤ (net.cap + 2)^(t-1) → ∀ g : (Fin m → Bool) → ℤ,
      (∀ x ∈ univ, ∀ y ∈ univ, (∀ i ∈ S, st x i = st y i) → g x = g y) →
      ∑ x, w x * g x = 0 := by
    intro S hs g dep
    have le := Nat.mul_le_mul_right (net.cap/2) hs
    have a := Nat.mul_le_mul_left ((net.cap+2)^(t-1)) (Nat.mul_div_le net.cap 2)
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_comm _ net.cap] at a
    obtain ⟨σ,opp,same⟩ := pair S (by nlinarith)
    apply pair_zero label g σ opp
    intro x
    exact dep _ (mem_univ _) _ (mem_univ _) (fun i hi => congrArg initial (same x i hi))
  have half := half_errors label (fun x => out x ω) (fun x => (ok x).1 ω)
    (z bal (fun b => if b = some true then 1 else -1))
  rw [card_univ] at good
  have big : 6 ≤ (m+m)^h := hn.trans (Nat.le_self_pow (by omega) _)
  have nz : 0 < Fintype.card (Fin m → Bool) := Fintype.card_pos
  nlinarith

private lemma capacity (n K : ℕ) (hn : 6 ≤ n) (hk : 4 ≤ K) (δ : ℚ) :
    n ≤ max 1 ⌈(n : ℝ)^(1 - (δ : ℝ))⌉₊ * (K * ⌈(n : ℝ)^(δ : ℝ)⌉₊ / 2) := by
  have low : n ≤ ⌈(n : ℝ)^(1 - (δ : ℝ))⌉₊ * ⌈(n : ℝ)^(δ : ℝ)⌉₊ := by
    have v := mul_le_mul (Nat.le_ceil ((n : ℝ)^(1 - (δ : ℝ))))
      (Nat.le_ceil ((n : ℝ)^(δ : ℝ))) (by positivity) (by positivity)
    rw [← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one] at v
    exact_mod_cast v
  refine low.trans (Nat.mul_le_mul (Nat.le_max_right _ _) ?_)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem size_bound (δ : ℚ) (P : Program) (K B : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (sol : solves P δ K B T) (h n : ℕ) (hh : 1 ≤ h) (hn : 6 ≤ n) (ev : Even n) :
    let cap := K h * ⌈(n : ℝ)^(δ : ℝ)⌉₊
    n ≤ cap * (cap+2)^(T h n - 1) := by
  intro cap
  let p := max 1 ⌈(n : ℝ)^(1 - (δ : ℝ))⌉₊
  let net : Network := ⟨P,n,h,B h,B h * ⌈Real.logb 2 ((n : ℝ)+2)⌉₊,cap⟩
  exact finite_bound cancellation n h (T h n) hn ev hh net
    (⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)⟩ : Fin p)
    (capacity _ _ hn (sol.2 h hh).1 δ) ((sol.2 h hh).2.2 n hn ev)

/-- In particular, every fixed positive round count below the reciprocal
memory exponent eventually fails, on all sufficiently large even sizes. -/
theorem reciprocal (δ : ℚ) (P : Program) (K B : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (hd : 0 < δ) (sol : solves P δ K B T) (h r : ℕ)
    (hh : 1 ≤ h) (hr : 1 ≤ r) (gap : δ * r < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 6 ≤ n → Even n → r < T h n := by
  let C : ℝ := 2 * (K h : ℝ) + 2
  let ε : ℝ := 1 - (δ : ℝ) * r
  have ep : 0 < ε := sub_pos.mpr (by exact_mod_cast gap)
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((C^r)^(ε⁻¹))
  refine ⟨N,?_⟩
  intro n le hn ev
  have v := Real.rpow_lt_rpow (by positivity) (hN.trans_le (Nat.cast_le.mpr le)) ep
  rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ ep.ne',Real.rpow_one] at v
  unfold ε at v
  rw [Real.rpow_sub (by positivity),Real.rpow_one,Real.rpow_mul_natCast (by positivity)] at v
  have upper := (lt_div_iff₀ (by positivity)).mp v
  rw [← mul_pow] at upper
  let q := (n : ℝ) ^ (δ : ℝ)
  have q1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n))
    (by exact_mod_cast hd.le)
  let cap := K h * ⌈q⌉₊
  have small : ((cap+2 : ℕ) : ℝ) ≤ C*q := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ q by linarith)
    unfold cap C
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (show (⌈q⌉₊ : ℝ) ≤ 2*q by linarith)
      (show 0 ≤ (K h : ℝ) by positivity)]
  by_contra! no
  have b : n ≤ (cap+2)^r := by
    refine (size_bound δ P K B T sol h n hh hn ev).trans ?_
    calc
      cap * (cap+2)^(T h n - 1) ≤ (cap+2) * (cap+2)^(r-1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (cap+2)^r := by rw [← pow_succ',Nat.sub_add_cancel hr]
  exact (not_le.mpr upper) ((show (n : ℝ) ≤ ((cap+2 : ℕ) : ℝ)^r by exact_mod_cast b).trans
    (pow_le_pow_left₀ (by positivity) small r))

/-- A deterministic distributional problem for the remaining budgets.
A sample is a list with repetitions, indexed by Fin m. It is chosen
before the tape. Only tapes total on every legal input need be tested. -/
def H2 : Prop :=
  ∀ (δ : ℚ) (P : Program) (K B h : ℕ), 0 < δ → δ < 1 → 4 ≤ K → 2 ≤ B → 1 ≤ h →
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n : ℕ, N ≤ n → 6 ≤ n → Even n →
      let cap := K * ⌈(n : ℝ)^(δ : ℝ)⌉₊
      let p := max 1 ⌈(n : ℝ)^(1 - (δ : ℝ))⌉₊
      let net : Network := ⟨P,n,h,B,B * ⌈Real.logb 2 ((n : ℝ)+2)⌉₊,cap⟩
      let first : Fin p := ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)⟩
      ∀ t : ℕ, 2 ≤ t → n ≤ cap * (cap+2)^(t-1) → (t : ℝ) < c * Real.logb 2 n →
        let out := fun (u : Fin p → List Edge) (ω : Tape) =>
          simulate net first ω t 0 (fun i => initial (u i))
        ∃ (m : ℕ) (label : Fin m → Bool) (input : Fin m → Fin p → List Edge),
          (∀ x, ∃ π : Equiv.Perm (Fin n), legal cap (label x) π (input x)) ∧
          ∀ ω : Tape, (∀ b (π : Equiv.Perm (Fin n)) u, legal cap b π u → (out u ω).isSome) →
            m < (∑ x, if out (input x) ω = some (label x) then 0 else 1 : ℕ) * n^h

theorem main : H1 → H2 → type_of% @OMA.S_e_one_vs_two_cycles.main := by
  intro cancel hard δ P K B T hd lt sol h hh
  obtain ⟨hk,hb,all⟩ := sol.2 h hh
  obtain ⟨c,N,pc,dist⟩ := hard δ P (K h) (B h) h hd lt hk hb hh
  obtain ⟨M,more⟩ := reciprocal δ P K B T hd sol h 1 hh le_rfl (by simpa)
  refine ⟨c,max N M,pc,?_⟩
  intro n size hn ev
  obtain ⟨lo,hi⟩ := max_le_iff.mp size
  by_contra! fast
  let cap := K h * ⌈(n : ℝ)^(δ : ℝ)⌉₊
  let p := max 1 ⌈(n : ℝ)^(1 - (δ : ℝ))⌉₊
  let net : Network := ⟨P,n,h,B h,B h * ⌈Real.logb 2 ((n : ℝ)+2)⌉₊,cap⟩
  let first : Fin p := ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)⟩
  let out (u : Fin p → List Edge) (ω : Tape) :=
    simulate net first ω (T h n) 0 (fun i => initial (u i))
  have bound := finite_bound cancel n h (T h n) hn ev hh net first
    (capacity _ _ hn hk δ) (all n hn ev)
  obtain ⟨m,label,input,leg,miss⟩ := dist n lo hn ev (T h n) (more n hi hn ev) bound fast
  have good (x) : reliable h n (fun ω => out (input x) ω = some (label x)) := by
    obtain ⟨π,l⟩ := leg x
    exact (all n hn ev _ π _ l).2
  obtain ⟨ω,e⟩ := fix_tape h n univ _ good
  rw [card_univ,Fintype.card_fin] at e
  have a : (∑ x, if out (input x) ω = some (label x) then 0 else 1 : ℕ) * n^h ≤ m := by
    refine le_trans (le_of_eq ?_) e
    apply congrArg (fun z : ℕ => z * n^h)
    apply sum_congr rfl
    intro x _
    by_cases d : out (input x) ω = some (label x) <;> simp [d]
  exact (not_lt.mpr a) (miss ω (fun b π u hu => (all n hn ev b π u hu).1 ω))

end OMA.R_e_one_vs_two_cycles_R1
