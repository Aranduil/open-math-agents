import OMAStatements.S_does_one_more_state_make_the_busy_beaver_function_outgrow_ev_p_0072

-- Reduction does-one-more-state-make-the-busy-beaver-function-outgrow-ev-p-0072.R1 of Does one more state make the Busy Beaver function outgrow every computable function of its previous value?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_does_one_more_state_make_the_busy_beaver_function_outgrow_ev_p_0072_R1

open OMA.S_does_one_more_state_make_the_busy_beaver_function_outgrow_ev_p_0072
  (Machine Cfg step init HaltsIn BB)

-- A description of length k is an input below 2^k to a fixed decoder
-- that may diverge. Leading zeroes are allowed. All constants can
-- depend on the decoder but must be uniform in n and k.
--
-- The two estimates concern changes over different numbers of states.
-- Their coefficients leave room on either side of the nominal cost of
-- log₂ n bits per state. No assumption about a leading term for the
-- complexity of BB n is needed.
--
-- Going forward two sizes, allow a description to grow by
-- (7/3) log₂(n+1) bits, up to an additive constant.
def H1 : Prop :=
  ∀ V : ℕ →. ℕ, Partrec V → ∃ W : ℕ →. ℕ, Partrec W ∧ ∃ a : ℕ,
    ∀ n k : ℕ, (∃ i < 2^k, BB n ∈ V i) →
      ∃ m : ℕ, 3*m ≤ 3*k + 7 * Nat.log 2 (n+1) + a ∧ ∃ j < 2^m, BB (n+2) ∈ W j

-- Going back three sizes, save (8/3) log₂(n+1) bits up to a constant.
-- Only descriptions are compared. The new decoder need not be able to
-- identify which of its inputs describe records.
def H2 : Prop :=
  ∀ V : ℕ →. ℕ, Partrec V → ∃ W : ℕ →. ℕ, Partrec W ∧ ∃ b : ℕ,
    ∀ n k : ℕ, (∃ i < 2^k, BB (n+3) ∈ V i) →
      ∃ m : ℕ, 3*m + 8 * Nat.log 2 (n+1) ≤ 3*k + b ∧ ∃ j < 2^m, BB n ∈ W j

variable {n : ℕ}

-- Each finite table contributes at most one first halting time.
lemma time_unique {M : Machine n} {i j : ℕ} (hi : HaltsIn M i) (hj : HaltsIn M j) : i = j := by
  exact le_antisymm (le_of_not_gt (fun h => hi.2 j h hj.1))
    (le_of_not_gt (fun h => hj.2 i h hi.1))

lemma finite_times (n : ℕ) : Set.Finite {k | ∃ M : Machine n, HaltsIn M k} := by
  classical
  have hs : ∀ M : Machine n, Set.Finite {k | HaltsIn M k} := by
    intro M
    apply Set.Subsingleton.finite
    exact fun _ hi _ hj => time_unique hi hj
  simpa only [Set.iUnion_ofPred] using Set.finite_iUnion hs

lemma immediate (hn : 0 < n) : HaltsIn (n := n) (fun _ _ => (false, false, none)) 1 := by
  constructor
  · simp [step, init, hn]
  · intro j hj
    have : j = 0 := by omega
    simp [this, init, hn]

lemma time_le {M : Machine n} {k : ℕ} (h : HaltsIn M k) : k ≤ BB n :=
  le_csSup (finite_times n).bddAbove (show k ∈ {j | ∃ A : Machine n, HaltsIn A j} from ⟨M,h⟩)

lemma attained (n : ℕ) : ∃ M : Machine n, HaltsIn M (BB n) := by
  have ne : {k | ∃ M : Machine n, HaltsIn M k}.Nonempty := by
    by_cases hn : 0 < n
    · exact ⟨1, _, immediate hn⟩
    · exact ⟨0, (fun _ _ => (false, false, none)), by simp [HaltsIn, init, hn]⟩
  exact Nat.sSup_mem ne (finite_times n).bddAbove

lemma bb_zero : BB 0 = 0 := by
  obtain ⟨M, hm⟩ := attained 0
  exact time_unique hm (by simp [HaltsIn, init])

lemma halt_from_last {M : Machine n} {k : ℕ}
    (hr : ((step M)^[k] (init n)).1 ≠ none)
    (hh : (step M ((step M)^[k] (init n))).1 = none) : HaltsIn M (k+1) := by
  refine ⟨by rw [Function.iterate_succ_apply']; exact hh, ?_⟩
  intro j hj he
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hj)
  have fix : step M ((step M)^[j] (init n)) = ((step M)^[j] (init n)) := by
    unfold step at *
    simp [he]
  apply hr
  rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed fix]
  exact he

-- Bruce Smith's detour, as reported in Aaronson, The Busy Beaver Frontier, Prop. 14.
lemma extra_three {M : Machine n} {k : ℕ} (hk : HaltsIn M (k+1)) :
    ∃ D : Machine (n+1), HaltsIn D (k+1+3) := by
  let detour (M : Machine n) (q : Fin n) (b c : Bool) : Machine (n + 1) :=
    Fin.lastCases (motive := fun _ => Bool → Bool × Bool × Option (Fin (n+1)))
      (fun x => if x = c then (!c, true, some q.castSucc) else (false, true, none))
      (fun i x => if i = q ∧ x = b then (b, false, some (Fin.last n))
                  else ((M i x).1, (M i x).2.1, (M i x).2.2.map Fin.castSucc))

  let lifted (u : Cfg n) : Cfg (n+1) := (u.1.map Fin.castSucc, u.2)

  have detour_step {M : Machine n} {q : Fin n} {b : Bool} (c : Bool)
      (h : (M q b).2.2 = none) (u : Cfg n) (hu : (step M u).1 ≠ none) :
      step (detour M q b c) (lifted u) = lifted (step M u) := by
    rcases u with ⟨_|i,t,p⟩
    · rfl
    have hx : ¬ (i = q ∧ t p = b) := by
      rintro ⟨rfl, rfl⟩
      exact hu h
    simp [step, lifted, detour, hx]

  have detour_prefix {M : Machine n} {q : Fin n} {b : Bool} (c : Bool)
      (h : (M q b).2.2 = none) {k : ℕ} (hk : HaltsIn M (k+1)) (j : ℕ) (hj : j ≤ k) :
      (step (detour M q b c))^[j] (init (n+1)) = lifted ((step M)^[j] (init n)) := by
    induction j with
    | zero =>
      have hn : 0 < n := Nat.zero_lt_of_lt q.isLt
      simp [init, lifted, hn, Fin.castSucc]
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (step M), ih (by omega)]
      exact detour_step c h _ (by rw [← Function.iterate_succ_apply' (step M)]; exact hk.2 _ (by omega))

  have detour_tail (M : Machine n) (q : Fin n) (t : ℤ → Bool) (p : ℤ) :
      let D := detour M q (t p) (t (p-1))
      let u : Cfg (n+1) := (some q.castSucc, t, p)
      ((step D)^[3] u).1 ≠ none ∧ (step D ((step D)^[3] u)).1 = none := by
    dsimp only
    simp [Function.iterate_succ_apply', step, detour, Function.update_of_ne (show p ≠ p-1 by omega)]
  have he := hk.1
  rw [Function.iterate_succ_apply'] at he
  have hr := hk.2 k (by omega)
  generalize hx : (step M)^[k] (init n) = u at hr he
  rcases u with ⟨_|q,t,p⟩
  · exact False.elim (hr rfl)
  have h : (M q (t p)).2.2 = none := he
  let D := detour M q (t p) (t (p-1))
  refine ⟨D, ?_⟩
  have ha : (step D)^[k] (init (n+1)) = (some q.castSucc, t, p) := by
    rw [detour_prefix (t (p-1)) h hk k le_rfl, hx]
    rfl
  have hb := detour_tail M q t p
  rw [show k+1+3 = 3+k+1 by omega]
  apply halt_from_last
  · rw [Function.iterate_add_apply, ha]
    exact hb.1
  · rw [Function.iterate_add_apply, ha]
    exact hb.2

lemma smith (hn : 0 < n) : BB n + 3 ≤ BB (n+1) := by
  obtain ⟨M,hm⟩ := attained n
  have hp := time_le (immediate hn)
  generalize BB n = k at *
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨D,hd⟩ := extra_three hm
    exact time_le hd

lemma bb_strict : StrictMono BB := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases hj : 0 < j
  · have := smith hj
    omega
  · rw [show j = 0 by omega, bb_zero]
    exact time_le (immediate (by decide : 0 < 1))

lemma bounded_case (f : ℕ → ℕ) (h : ∃ K, ∀ k ≥ K, f k ≤ k+2) :
    ∃ N : ℕ, ∀ n ≥ N, f (BB n) < BB (n+1) := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K+1, fun n hn => ?_⟩
  have hi : n ≤ BB n := bb_strict.id_le n
  have hs := smith (n := n) (by omega)
  exact lt_of_le_of_lt (hK (BB n) (by omega)) (by omega)

-- Encode transition tables by lists. In the simulator, zero means halted and
-- a live state q is encoded as q+1. The right stack starts under the head.
set_option maxHeartbeats 1600000 in
lemma bounded_simulation : ∃ cutoff : ℕ → ℕ → ℕ, Primrec₂ cutoff ∧
    (∀ n t : ℕ, cutoff n t ≤ BB n ∧ (BB n ≤ t → cutoff n t = BB n)) := by
  let Act := Bool × Bool × ℕ
  let Row := Act × Act
  let Table := List Row
  let Tape := List Bool
  let State := ℕ × Tape × Tape

  let tuples {α : Type} (xs : List α) (n : ℕ) : List (List α) :=
    Nat.rec [[]] (fun _ acc => xs.flatMap (fun x => acc.map (fun r => x :: r))) n

  have tuples_prim {α : Type} [Primcodable α] : Primrec₂ (@tuples α) := by
    refine Primrec.nat_rec (g := fun (xs : List α) p => xs.flatMap (fun x => p.2.map (fun r => x :: r)))
      (Primrec.const ([[]] : List (List α))) ?_
    apply Primrec₂.mk
    exact Primrec.list_flatMap Primrec.fst (Primrec₂.mk
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec₂.mk (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))

  have mem_tuples {n : ℕ} {α : Type} {xs : List α} {l : List α} :
      l ∈ tuples xs n ↔ l.length = n ∧ ∀ i ∈ l, i ∈ xs := by
    induction n generalizing l with
    | zero => cases l <;> simp [tuples]
    | succ n ih =>
      change l ∈ xs.flatMap (fun x => (tuples xs n).map (fun r => x :: r)) ↔ _
      cases l <;> simp [ih, and_assoc, and_left_comm, and_comm]

  let cart {α β : Type} (a : List α) (b : List β) :=
    a.flatMap (fun x => b.map (fun y => (x,y)))

  have cart_prim {α β : Type} [Primcodable α] [Primcodable β] : Primrec₂ (@cart α β) := by
    apply Primrec₂.mk
    exact Primrec.list_flatMap Primrec.fst (Primrec₂.mk
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (Primrec₂.mk ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))

  have mem_cart {α β : Type} {a : List α} {b : List β} {x : α} {y : β} :
      (x,y) ∈ cart a b ↔ x ∈ a ∧ y ∈ b := by simp [cart]

  let actions (n : ℕ) : List Act :=
    cart [true,false] (cart [true,false] (List.range (n+1)))

  let tables (n : ℕ) : List Table :=
    tuples (cart (actions n) (actions n)) n

  have tables_prim : Primrec tables := by
    have ha : Primrec actions := cart_prim.comp (Primrec.const _)
      (cart_prim.comp (Primrec.const _) (Primrec.list_range.comp
        (Primrec.nat_add.comp Primrec.id (Primrec.const 1))))
    exact tuples_prim.comp (cart_prim.comp ha ha) Primrec.id

  let st {n : ℕ} (q : Option (Fin n)) : ℕ := (q.map (fun i => i.val+1)).getD 0

  let enc {n : ℕ} (x : Bool × Bool × Option (Fin n)) : Act := (x.1, x.2.1, st x.2.2)

  let tab {n : ℕ} (M : Machine n) : Table := List.ofFn (fun q => (enc (M q false), enc (M q true)))

  have enc_mem {n : ℕ} (a : Bool × Bool × Option (Fin n)) : enc a ∈ actions n := by
    rcases a with ⟨x,y,_|q⟩ <;> cases x <;> cases y <;>
      simp [enc, st, actions, mem_cart]

  have tab_mem {n : ℕ} (M : Machine n) : tab M ∈ tables n := by
    unfold tables
    rw [mem_tuples]
    refine ⟨by simp [tab], ?_⟩
    intro x hx
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hx
    exact mem_cart.mpr ⟨enc_mem _, enc_mem _⟩

  have enc_surj {n : ℕ} {x : Act} (h : x ∈ actions n) :
      ∃ a : Bool × Bool × Option (Fin n), enc a = x := by
    rcases x with ⟨x,y,_|k⟩
    · exact ⟨(x,y,none),rfl⟩
    · simp only [actions, mem_cart, List.mem_range, Nat.succ_lt_succ_iff] at h
      exact ⟨(x,y,some ⟨k,h.2.2⟩),rfl⟩

  have tab_surj {n : ℕ} {L : Table} (hl : L ∈ tables n) : ∃ M : Machine n, tab M = L := by
    obtain ⟨hlen, hrow⟩ := mem_tuples.mp hl
    subst n
    have aux (i : Fin L.length) :
        ∃ f : Bool → Bool × Bool × Option (Fin L.length), (enc (f false),enc (f true)) = L.get i := by
      have h : ((L.get i).1,(L.get i).2) ∈ cart (actions L.length) (actions L.length) :=
        hrow _ (List.get_mem _ i)
      obtain ⟨a,ha⟩ := enc_surj (mem_cart.mp h).1
      obtain ⟨b,hb⟩ := enc_surj (mem_cart.mp h).2
      exact ⟨fun x => if x then b else a, by simp [ha,hb]⟩
    choose M hM using aux
    exact ⟨M,by unfold tab; rw [funext hM]; simp⟩

  let pick (T : Table) (u : State) : Act :=
    let r := T.getD (u.1 - 1) default
    bif u.2.2.getD 0 false then r.2 else r.1

  let move (a : Act) (u : State) : State :=
    let l := u.2.1
    let r := u.2.2
    (a.2.2, bif a.2.1 then (a.1 :: l,r.tail) else
      (l.tail,l.getD 0 false :: a.1 :: r.tail))

  let jump (T : Table) (u : State) : State :=
    if u.1 = 0 then u else move (pick T u) u

  let run (T : Table) (k : ℕ) : State :=
    (jump T)^[k] ((if T.length = 0 then 0 else 1), [], [])

  have pick_prim : Primrec₂ pick := by
    have hr : Primrec (fun z : Table × State => z.1.getD (z.2.1-1) default) :=
      (Primrec.list_getD _).comp Primrec.fst
        (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
    exact Primrec₂.mk (Primrec.cond
      ((Primrec.list_getD false).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const 0)) (Primrec.snd.comp hr) (Primrec.fst.comp hr))

  have move_prim : Primrec₂ move := by
    have hl : Primrec (fun z : Act × State => z.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hr : Primrec (fun z : Act × State => z.2.2.2.tail) :=
      Primrec.list_tail.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hw : Primrec (fun z : Act × State => z.1.1) := Primrec.fst.comp Primrec.fst
    exact Primrec₂.mk ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
      (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        ((Primrec.list_cons.comp hw hl).pair hr)
        ((Primrec.list_tail.comp hl).pair (Primrec.list_cons.comp
          ((Primrec.list_getD false).comp hl (Primrec.const 0)) (Primrec.list_cons.comp hw hr)))))

  have jump_prim : Primrec₂ jump := by
    apply Primrec₂.mk
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      Primrec.snd (move_prim.comp (pick_prim.comp Primrec.fst Primrec.snd) Primrec.snd)

  have run_prim : Primrec₂ run := by
    refine Primrec₂.mk (Primrec.nat_iterate (h := fun z u => jump z.1 u) Primrec.snd ?_ ?_)
    · exact (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 0))
        (Primrec.const 0) (Primrec.const 1)).pair (Primrec.const ([],[]))
    · exact Primrec₂.mk (jump_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

  let represents {n : ℕ} (u : State) (v : Cfg n) : Prop :=
    u.1 = st v.1 ∧
    (∀ i : ℕ, u.2.1.getD i false = v.2.1 (v.2.2-1-i)) ∧
    (∀ i : ℕ, u.2.2.getD i false = v.2.1 (v.2.2+i))

  have tail_read (l : Tape) (i : ℕ) : l.tail.getD i false = l.getD (i+1) false := by
    cases l <;> simp

  have pick_ok {n : ℕ} (M : Machine n) (q : Fin n) (l r : Tape) :
      pick (tab M) (q.val+1,l,r) = enc (M q (r.getD 0 false)) := by
    cases hx : r.getD 0 false <;>
      simp only [pick, hx] <;> simp [tab, q.isLt]

  have move_ok {n : ℕ} (l r : Tape) (i : ℕ) (t : ℤ → Bool) (p : ℤ)
      (hl : ∀ j : ℕ, l.getD j false = t (p-1-j))
      (hr : ∀ j : ℕ, r.getD j false = t (p+j))
      (a : Bool × Bool × Option (Fin n)) :
      represents (move (enc a) (i,l,r))
        (a.2.2, Function.update t p a.1, if a.2.1 then p+1 else p-1) := by
    rcases a with ⟨w,d,q⟩
    cases d
    · refine ⟨rfl, ?_, ?_⟩
      · intro j
        change l.tail.getD j false = Function.update t p w (p-1-1-j)
        rw [tail_read, hl, Function.update_of_ne (by omega : p-1-1-(j:ℤ) ≠ p)]
        congr 1
        omega
      · intro j
        change (l.getD 0 false :: w :: r.tail).getD j false = Function.update t p w (p-1+j)
        match j with
        | 0 => simpa using hl 0
        | 1 => simp
        | j+2 =>
          rw [List.getD_cons_succ, List.getD_cons_succ, tail_read, hr,
            Function.update_of_ne (by omega : p-1+((j+2:ℕ):ℤ) ≠ p)]
          congr 1
          omega
    · refine ⟨rfl, ?_, ?_⟩
      · intro j
        change (w::l).getD j false = Function.update t p w (p+1-1-j)
        cases j with
        | zero => simp
        | succ j =>
          rw [List.getD_cons_succ, hl, Function.update_of_ne (by omega : p+1-1-(j.succ:ℤ) ≠ p)]
          congr 1
          omega
      · intro j
        change r.tail.getD j false = Function.update t p w (p+1+j)
        rw [tail_read, hr, Function.update_of_ne (by omega : p+1+(j:ℤ) ≠ p)]
        congr 1
        omega

  have jump_ok {n : ℕ} (M : Machine n) {u : State} {v : Cfg n} (hu : represents u v) :
      represents (jump (tab M) u) (step M v) := by
    rcases u with ⟨i,l,r⟩
    rcases v with ⟨_|q,t,p⟩
    · obtain ⟨hi,hl,hr⟩ := hu
      change i = 0 at hi
      subst i
      unfold jump
      rw [if_pos rfl]
      exact ⟨rfl,hl,hr⟩
    · obtain ⟨hi,hl,hr⟩ := hu
      change i = q.val+1 at hi
      subst i
      change ∀ j : ℕ, r.getD j false = t (p+j) at hr
      have hzero : r.getD 0 false = t p := by rw [hr]; simp
      unfold jump
      rw [if_neg (Nat.succ_ne_zero _), pick_ok, hzero]
      exact move_ok l r _ t p hl hr (M q (t p))

  have run_ok {n : ℕ} (M : Machine n) (k : ℕ) :
      represents (run (tab M) k) ((step M)^[k] (init n)) := by
    induction k with
    | zero =>
      by_cases hn : 0 < n
      · simp [represents, init, run, st, tab, hn, hn.ne']
      · simp [represents, init, run, st, tab, Nat.eq_zero_of_not_pos hn]
    | succ k ih =>
      unfold run
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (step M)]
      exact jump_ok M ih

  have run_halted {n : ℕ} (M : Machine n) (k : ℕ) :
      (run (tab M) k).1 = 0 ↔ ((step M)^[k] (init n)).1 = none := by
    rw [(run_ok M k).1]
    cases ((step M)^[k] (init n)).1 <;> simp [st]

  let firstEnd (T : Table) (k : ℕ) : Bool :=
    (decide (0 < (run T k).1)) && (decide ((run T (k+1)).1 = 0))

  let hasEnd (n k : ℕ) : Bool :=
    (tables n).foldr (fun T b => firstEnd T k || b) false

  have firstEnd_prim : Primrec₂ firstEnd := by
    exact Primrec₂.mk (Primrec.and.comp
      (Primrec.nat_lt.comp (Primrec.const 0)
        (Primrec.fst.comp (run_prim.comp Primrec.fst Primrec.snd))).decide
      (Primrec.eq.comp (Primrec.fst.comp (run_prim.comp Primrec.fst
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))) (Primrec.const 0)).decide)

  have hasEnd_prim : Primrec₂ hasEnd := by
    refine Primrec₂.mk (Primrec.list_foldr
      (h := fun z t => firstEnd t.1 z.2 || t.2) (tables_prim.comp Primrec.fst) (Primrec.const false) ?_)
    exact Primrec₂.mk (Primrec.or.comp
      (firstEnd_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))

  have firstEnd_iff {n : ℕ} (M : Machine n) (k : ℕ) :
      firstEnd (tab M) k = true ↔ HaltsIn M (k+1) := by
    simp only [firstEnd, Bool.and_eq_true, decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, run_halted]
    rw [Function.iterate_succ_apply']
    exact ⟨fun h => halt_from_last h.1 h.2, fun h =>
      ⟨h.2 _ (by omega), by rw [← Function.iterate_succ_apply' (step M)]; exact h.1⟩⟩

  have hasEnd_iff (n k : ℕ) : hasEnd n k = true ↔ ∃ M : Machine n, HaltsIn M (k+1) := by
    have aux (L : List Table) :
        L.foldr (fun T b => firstEnd T k || b) false = true ↔ ∃ T ∈ L, firstEnd T k = true := by
      induction L with
      | nil => simp
      | cons t L ih => simp [ih]
    unfold hasEnd
    rw [aux]
    constructor
    · rintro ⟨T,hT,h⟩
      obtain ⟨M,rfl⟩ := tab_surj hT
      exact ⟨M,(firstEnd_iff M k).mp h⟩
    · rintro ⟨M,h⟩
      exact ⟨tab M, tab_mem M,(firstEnd_iff M k).mpr h⟩

  let cutoff (n t : ℕ) : ℕ :=
    Nat.rec 0 (fun k r => bif hasEnd n k then k+1 else r) t

  have cutoff_prim : Primrec₂ cutoff := by
    refine Primrec.nat_rec (g := fun (n : ℕ) (p : ℕ × ℕ) => bif hasEnd n p.1 then p.1+1 else p.2)
      (Primrec.const 0) ?_
    exact Primrec₂.mk (Primrec.cond
      (hasEnd_prim.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))

  have cutoff_spec (n t : ℕ) : cutoff n t ≤ BB n ∧ (BB n ≤ t → cutoff n t = BB n) := by
    induction t with
    | zero =>
      change 0 ≤ BB n ∧ (BB n ≤ 0 → 0 = BB n)
      omega
    | succ t ih =>
      change (bif hasEnd n t then t+1 else cutoff n t) ≤ BB n ∧
        (BB n ≤ t+1 → (bif hasEnd n t then t+1 else cutoff n t) = BB n)
      cases hx : hasEnd n t with
      | false =>
        have hne : BB n ≠ t+1 := by
          intro he
          have hh := attained n
          rw [he] at hh
          exact Bool.false_ne_true (hx.symm.trans ((hasEnd_iff n t).mpr hh))
        exact ⟨ih.1,fun h => ih.2 (by omega)⟩
      | true =>
        obtain ⟨M,hM⟩ := (hasEnd_iff n t).mp hx
        have := time_le hM
        exact ⟨this,fun h => le_antisymm this h⟩
  exact ⟨cutoff,cutoff_prim,cutoff_spec⟩

-- Scan for the first size witnessing the given time. Strict growth ensures
-- that on a record time this procedure finds its own size.
lemma decode_index : ∃ r : ℕ → ℕ, Primrec r ∧ ∀ n, r (BB n) = n := by
  obtain ⟨cutoff,cutoff_prim,cutoff_spec⟩ := bounded_simulation
  let upd (t : ℕ) (p : ℕ × ℕ) :=
    if p.2 = p.1 then (if cutoff p.1 t = t then p.1 else p.1+1) else p.2
  let locate (t m : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) 0 (fun k r => upd t (k,r)) m

  have locate_prim : Primrec₂ locate := by
    refine Primrec.nat_rec (g := fun (t : ℕ) (p : ℕ × ℕ) =>
      if p.2 = p.1 then (if cutoff p.1 t = t then p.1 else p.1+1) else p.2) (Primrec.const 0) ?_
    apply Primrec₂.mk
    have hr : Primrec (fun z : ℕ × ℕ × ℕ => z.2.2) := Primrec.snd.comp Primrec.snd
    have hk : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp Primrec.snd
    exact Primrec.ite (Primrec.eq.comp hr hk)
      (Primrec.ite (Primrec.eq.comp (cutoff_prim.comp hk Primrec.fst) Primrec.fst)
        hk (Primrec.nat_add.comp hk (Primrec.const 1))) hr

  have locate_bb (n m : ℕ) : locate (BB n) m = min m n := by
    induction m with
    | zero => exact (Nat.zero_min _).symm
    | succ m ih =>
      change upd (BB n) (m,locate (BB n) m) = min (m+1) n
      rw [ih]
      dsimp only [upd]
      rcases lt_trichotomy m n with h|rfl|h
      · have hlt := lt_of_le_of_lt (cutoff_spec m (BB n)).1 (bb_strict h)
        simp [min_eq_left (le_of_lt h), hlt.ne, h]
      · simp [(cutoff_spec m (BB m)).2 le_rfl]
      · rw [if_neg (by omega)]
        omega
  exact ⟨fun t => locate t t, locate_prim.comp Primrec.id Primrec.id,
    fun n => (locate_bb n _).trans (min_eq_right (bb_strict.id_le n))⟩

-- Once an upper bound reaches the next record, clipping it to a
-- witnessed halting time yields an exact prediction.
lemma exact_predictor (f : ℕ → ℕ) (hf : Computable f) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n,
      g (BB n) ≤ BB (n+1) ∧ (BB (n+1) ≤ f (BB n) → g (BB n) = BB (n+1)) := by
  obtain ⟨cutoff,cutoff_prim,cutoff_spec⟩ := bounded_simulation
  obtain ⟨r,hr,he⟩ := decode_index
  refine ⟨fun t => cutoff (r t+1) (f t), ?_, ?_⟩
  · exact cutoff_prim.to_comp.comp
      (Primrec.nat_add.comp hr (Primrec.const 1)).to_comp hf
  · intro n
    simp only [he]
    exact cutoff_spec _ _

lemma equivalence :
    (∀ f : ℕ → ℕ, Computable f → ∃ N : ℕ, ∀ n, N ≤ n → f (BB n) < BB (n+1)) ↔
    (∀ g : ℕ → ℕ, Computable g → ∃ N : ℕ, ∀ n, N ≤ n → g (BB n) ≠ BB (n+1)) := by
  constructor
  · intro h f hf
    obtain ⟨N,hN⟩ := h f hf
    exact ⟨N,fun n hn => (hN n hn).ne⟩
  · intro h f hf
    obtain ⟨g,hg,hfg⟩ := exact_predictor f hf
    obtain ⟨N,hN⟩ := h g hg
    exact ⟨N,fun n hn => lt_of_not_ge (fun hle => hN n hn ((hfg n).2 hle))⟩

open Nat.Partrec (Code)
open Encodable (encode decode)

-- Give each program a fixed prefix by packing
-- the program number e and the input x as 2^e (2*x+1).
lemma optimal_exists : ∃ U : ℕ →. ℕ, Partrec U ∧
    (∀ v : ℕ →. ℕ, Partrec v → ∃ c : ℕ, ∀ x : ℕ, ∃ y < 2^c * (x+1), U y = v x) := by
  let peel (p : ℕ × ℕ) : ℕ × ℕ :=
    if p.2 % 2 = 0 then (p.1+1,p.2/2) else p

  have peel_prim : Primrec peel := by
    exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)) ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))) Primrec.id

  have peel_code (e x a k : ℕ) (hk : e ≤ k) :
      peel^[k] (a,2^e*(2*x+1)) = (a+e,2*x+1) := by
    induction e generalizing k a with
    | zero =>
      simp only [pow_zero, one_mul, Nat.add_zero]
      apply Function.iterate_fixed
      simp [peel]
    | succ e ih =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
        have h (b : ℕ) : peel (a,2*b) = (a+1,b) := by simp [peel]
        rw [h, ih (a+1) k (by omega), show a+1+e=a+(e+1) by omega]

  let unpack (p : ℕ) := peel^[p] (0,p)

  have unpack_prim : Primrec unpack :=
    Primrec.nat_iterate (h := fun _ => peel) Primrec.id
      ((Primrec.const 0).pair Primrec.id) (Primrec₂.mk (peel_prim.comp Primrec.snd))

  let universal (p : ℕ) : Part ℕ :=
    ((decode (α := Code) (unpack p).1).getD Code.zero).eval ((unpack p).2/2)

  have universal_partial : Partrec universal := by
    exact Code.eval_part.comp
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp unpack_prim))
        (Primrec.const Code.zero)).to_comp
      (Primrec.nat_div.comp (Primrec.snd.comp unpack_prim) (Primrec.const 2)).to_comp

  have universal_opt (v : ℕ →. ℕ) (hv : Partrec v) :
      ∃ c : ℕ, ∀ x : ℕ, ∃ y < 2^c * (x+1), universal y = v x := by
    obtain ⟨p,rfl⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hv)
    refine ⟨encode p + 1, fun x => ⟨2^(encode p)*(2*x+1),?_,?_⟩⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    · have hb : encode p ≤ 2^(encode p)*(2*x+1) :=
        le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ (by omega))
      unfold universal unpack
      rw [peel_code _ _ _ _ hb]
      simp [show (2*x+1)/2=x by omega]
  exact ⟨universal,universal_partial,universal_opt⟩

-- L records the shortest description lengths for one optimal decoder.
lemma has_profile (U : ℕ →. ℕ)
    (hu : ∀ v : ℕ →. ℕ, Partrec v → ∃ c : ℕ, ∀ x : ℕ, ∃ y < 2^c * (x+1), U y = v x) :
    ∃ L : ℕ → ℕ, ∀ n k : ℕ, L n ≤ k ↔ ∃ i < 2^k, BB n ∈ U i := by
  classical
  have h : ∀ n : ℕ, ∃ k : ℕ, ∃ i < 2^k, BB n ∈ U i := by
    intro n
    obtain ⟨c,hc⟩ := hu (fun x => Part.some x) (show Computable (@id ℕ) from Computable.id)
    obtain ⟨i,_,hi⟩ := hc (BB n)
    exact ⟨i,i,Nat.lt_two_pow_self, by rw [hi]; exact Part.mem_some _⟩
  refine ⟨fun n => Nat.find (h n),fun n k => ?_⟩
  constructor
  · intro hk
    obtain ⟨i,hi,hm⟩ := Nat.find_spec (h n)
    exact ⟨i,lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hk),hm⟩
  · exact fun hm => Nat.find_min' (h n) hm

-- Translate a code for any one decoder to the chosen optimal one.
lemma translate {U : ℕ →. ℕ} {L : ℕ → ℕ}
    (hu : ∀ v : ℕ →. ℕ, Partrec v → ∃ c : ℕ, ∀ x : ℕ, ∃ y < 2^c * (x+1), U y = v x)
    (hl : ∀ n k : ℕ, L n ≤ k ↔ ∃ i < 2^k, BB n ∈ U i)
    (W : ℕ →. ℕ) (hw : Partrec W) :
    ∃ c : ℕ, ∀ n m : ℕ, (∃ j < 2^m, BB n ∈ W j) → L n ≤ m+c := by
  obtain ⟨c,hc⟩ := hu W hw
  refine ⟨c, ?_⟩
  rintro n m ⟨j,hj,he⟩
  obtain ⟨y,hy,hy'⟩ := hc j
  refine (hl _ _).mpr ⟨y,?_,by rw [hy']; exact he⟩
  rw [add_comm,pow_add]
  exact lt_of_lt_of_le hy (Nat.mul_le_mul_left _ hj)

-- Composing a decoder with a fixed predictor costs only a constant.
lemma profile_transfer {U : ℕ →. ℕ} {L : ℕ → ℕ} (hp : Partrec U)
    (hu : ∀ v : ℕ →. ℕ, Partrec v → ∃ c : ℕ, ∀ x : ℕ, ∃ y < 2^c * (x+1), U y = v x)
    (hl : ∀ n k : ℕ, L n ≤ k ↔ ∃ i < 2^k, BB n ∈ U i)
    (g : ℕ → ℕ) (hg : Computable g) :
    ∃ c : ℕ, ∀ n, g (BB n) = BB (n+1) → L (n+1) ≤ L n + c := by
  have hv : Partrec (fun i => (U i).map g) :=
    hp.map (g := fun _ => g) (Computable₂.mk (hg.comp Computable.snd))
  obtain ⟨c,hc⟩ := translate hu hl _ hv
  refine ⟨c, fun n hn => hc (n+1) (L n) ?_⟩
  obtain ⟨i,hi,hm⟩ := (hl n (L n)).mp le_rfl
  exact ⟨i,hi,(Part.mem_map_iff _).mpr ⟨_,hm,hn⟩⟩

-- The two inequalities start at the same n. Subtracting them gives
-- a diverging lower bound at the single step from n+2 to n+3.
lemma separation {L : ℕ → ℕ} (a b : ℕ)
    (ha : ∀ n, 3 * L (n+2) ≤ 3 * L n + 7 * Nat.log 2 (n+1) + a)
    (hb : ∀ n, 3 * L n + 8 * Nat.log 2 (n+1) ≤ 3 * L (n+3) + b)
    (c : ℕ) : ∃ N : ℕ, ∀ n ≥ N, L n + c < L (n+1) := by
  refine ⟨2^(a+b+3*c+1)+2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2,(Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) hn)).symm⟩
  have hl : a+b+3*c+1 ≤ Nat.log 2 (m+1) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  change L (m+2) + c < L (m+3)
  have h2 := ha m
  have h3 := hb m
  omega

theorem main : H1 → H2 → type_of% @OMA.S_does_one_more_state_make_the_busy_beaver_function_outgrow_ev_p_0072.main := by
  intro hShort hLong
  obtain ⟨U,hp,hu⟩ := optimal_exists
  obtain ⟨L,hl⟩ := has_profile U hu
  obtain ⟨V,hv,a,ha⟩ := hShort U hp
  obtain ⟨W,hw,b,hb⟩ := hLong U hp
  obtain ⟨r,hr⟩ := translate hu hl V hv
  obtain ⟨s,hs⟩ := translate hu hl W hw
  have upper (n : ℕ) :
      3 * L (n+2) ≤ 3 * L n + 7 * Nat.log 2 (n+1) + (a+3*r) := by
    obtain ⟨m,hm,he⟩ := ha n (L n) ((hl _ _).mp le_rfl)
    have := hr (n+2) m he
    omega
  have lower (n : ℕ) :
      3 * L n + 8 * Nat.log 2 (n+1) ≤ 3 * L (n+3) + (b+3*s) := by
    obtain ⟨m,hm,he⟩ := hb n (L (n+3)) ((hl _ _).mp le_rfl)
    have := hs n m he
    omega
  apply equivalence.mpr
  intro g hg
  obtain ⟨c,hc⟩ := profile_transfer hp hu hl g hg
  obtain ⟨N,hN⟩ := separation _ _ upper lower c
  exact ⟨N,fun n hn h => (hN n hn).not_ge (hc n h)⟩

end OMA.R_does_one_more_state_make_the_busy_beaver_function_outgrow_ev_p_0072_R1
