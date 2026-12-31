import OMAStatements.S_bb25_random_walk
import Mathlib

-- Credit: @Pampasgras
-- Machine and statement: @thatoneguy006. Audits of the table: @isaiahadams7, @adavidzh.
namespace OMA.R_bb25_random_walk_R1
open OMA.S_bb25_random_walk State Symbol Relation

theorem rep_cons {α : Type} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih]; rfl

-- Right sweep over an even number of fours.
theorem ones (i : ℕ) (l w : List Symbol) :
    ReflTransGen (step · = some ·)
      ⟨B, l, (List.replicate (2*i) s4 ++ w).headD s0, (List.replicate (2*i) s4 ++ w).tail⟩
      ⟨B, List.replicate (2*i) s1 ++ l, w.headD s0, w.tail⟩ := by
  induction i generalizing l with
  | zero => exact .refl
  | succ i ih =>
    have h := ih (s1 :: s1 :: l)
    rw [rep_cons, rep_cons] at h
    exact .head (b := ⟨A, s1 :: l, s4, List.replicate (2*i) s4 ++ w⟩) rfl (.head rfl h)

-- A three met after an odd number of ones: the head bounces to the three on the left.
theorem back (i : ℕ) (l w : List Symbol) :
    ReflTransGen (step · = some ·)
      ⟨A, List.replicate (2*i) s1 ++ s3 :: l, s1, w⟩
      ⟨B, s3 :: l, ((fun u => s3 :: s4 :: u)^[i] (s3 :: w)).headD s0,
        ((fun u => s3 :: s4 :: u)^[i] (s3 :: w)).tail⟩ := by
  induction i generalizing w with
  | zero => exact .head (b := ⟨B, l, s3, s3 :: w⟩) rfl (.single rfl)
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact .head (b := ⟨B, s1 :: (List.replicate (2*i) s1 ++ s3 :: l), s1, s3 :: w⟩) rfl
      (.head rfl (ih (s4 :: s3 :: w)))

-- The word 3434 is rewritten to 3311 while the head passes.
theorem four (l w : List Symbol) :
    ReflTransGen (step · = some ·) ⟨B, l, s3, s4 :: s3 :: s4 :: w⟩
      ⟨B, s1 :: s1 :: s3 :: s3 :: l, w.headD s0, w.tail⟩ :=
  .head (b := ⟨B, s3 :: l, s4, s3 :: s4 :: w⟩) rfl <|
  .head (b := ⟨A, s1 :: s3 :: l, s3, s4 :: w⟩) rfl <|
  .head (b := ⟨A, s3 :: l, s1, s4 :: s4 :: w⟩) rfl <|
  .head (b := ⟨B, l, s3, s3 :: s4 :: s4 :: w⟩) rfl <|
  .head (b := ⟨B, s3 :: l, s3, s4 :: s4 :: w⟩) rfl <|
  .head (b := ⟨B, s3 :: s3 :: l, s4, s4 :: w⟩) rfl <|
  .head (b := ⟨A, s1 :: s3 :: s3 :: l, s4, w⟩) rfl <| .single rfl

theorem fours (j : ℕ) (l w : List Symbol) :
    ReflTransGen (step · = some ·)
      ⟨B, l, ((fun u => s3 :: s4 :: u)^[2*j] w).headD s0,
        ((fun u => s3 :: s4 :: u)^[2*j] w).tail⟩
      ⟨B, (fun u => s1 :: s1 :: s3 :: s3 :: u)^[j] l, w.headD s0, w.tail⟩ := by
  induction j generalizing l with
  | zero => exact .refl
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 from rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact (four l _).trans (ih _)

-- Left sweep over threes.
theorem threes (n : ℕ) (l w : List Symbol) :
    ReflTransGen (step · = some ·)
      ⟨A, (List.replicate n s3 ++ l).tail, (List.replicate n s3 ++ l).headD s0, w⟩
      ⟨A, l.tail, l.headD s0, List.replicate n s4 ++ w⟩ := by
  induction n generalizing w with
  | zero => exact .refl
  | succ n ih =>
    have h := ih (s4 :: w)
    rw [rep_cons] at h
    exact .head rfl h

-- One whole left sweep. The stack holds, for a block b, first two ones and then b-1 threes.
theorem leftSweep (o : List ℕ) (ho : ∀ b ∈ o, 1 ≤ b) (w : List Symbol) :
    let stk := o.foldl (fun l b => s1 :: s1 :: (List.replicate (b-1) s3 ++ l)) [s1]
    ReflTransGen (step · = some ·) ⟨A, stk.tail, stk.headD s0, w⟩
      ⟨B, [], s0, s3 :: (o.flatMap (fun b => List.replicate b s4 ++ [s3]) ++ w)⟩ := by
  induction o using List.reverseRecOn generalizing w with
  | nil => exact .single rfl
  | append_singleton o b ih =>
    have hb : b - 1 + 1 = b := Nat.sub_add_cancel (ho b (by simp))
    have h := ih (fun x hx => ho x (by simp [hx]))
      (List.replicate (b-1) s4 ++ s4 :: s3 :: w)
    have e : List.replicate (b-1) s4 ++ s4 :: s3 :: w = List.replicate b s4 ++ s3 :: w := by
      rw [rep_cons, ← List.cons_append, ← List.replicate_succ, hb]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine .head (b := ⟨B, List.replicate (b-1) s3 ++ _, s1, s3 :: w⟩) rfl (.head rfl
      ((threes (b-1) _ _).trans ?_))
    rw [e] at h ⊢
    simpa using h
theorem run4 (e a : ℕ) (L t : List Symbol) :
    ((2*e+a) % 2 = 0 → ReflTransGen (step · = some ·)
      ⟨B, List.replicate (2*e) s1 ++ L, (List.replicate a s4 ++ s3 :: t).headD s0,
        (List.replicate a s4 ++ s3 :: t).tail⟩
      ⟨B, List.replicate (2*e+a) s1 ++ L, s3, t⟩) ∧
    ((2*e+a) % 2 = 1 → ReflTransGen (step · = some ·)
      ⟨B, List.replicate (2*e) s1 ++ L, (List.replicate a s4 ++ s3 :: t).headD s0,
        (List.replicate a s4 ++ s3 :: t).tail⟩
      ⟨A, List.replicate (2*e+a) s1 ++ L, s3, t⟩) := by
  have app (n : ℕ) : List.replicate n s1 ++ (List.replicate (2*e) s1 ++ L) =
      List.replicate (2*e+n) s1 ++ L := by
    rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ : ∃ i, a = 2*i := ⟨a/2, by omega⟩
    have := ones i (List.replicate (2*e) s1 ++ L) (s3 :: t)
    rwa [app] at this
  · intro h
    obtain ⟨i, rfl⟩ : ∃ i, a = 2*i+1 := ⟨a/2, by omega⟩
    have := ones i (List.replicate (2*e) s1 ++ L) (s4 :: s3 :: t)
    rw [app] at this
    have e1 : List.replicate (2*i+1) s4 ++ s3 :: t = List.replicate (2*i) s4 ++ s4 :: s3 :: t := by
      rw [rep_cons]; rfl
    rw [e1]
    exact this.trans (.single rfl)

theorem odd1 (j : ℕ) (L t : List Symbol) :
    ReflTransGen (step · = some ·)
      ⟨A, List.replicate (2*(2*j)+1) s1 ++ s3 :: L, s3, t⟩
      ⟨B, s3 :: (fun u => s1 :: s1 :: s3 :: s3 :: u)^[j] (s3 :: L), s4, t⟩ :=
  .head (b := ⟨A, List.replicate (2*(2*j)) s1 ++ s3 :: L, s1, s4 :: t⟩) rfl <|
    (back (2*j) L (s4 :: t)).trans <| (fours j (s3 :: L) (s3 :: s4 :: t)).trans (.single rfl)

theorem odd3 (j : ℕ) (L t : List Symbol) :
    ReflTransGen (step · = some ·)
      ⟨A, List.replicate (2*(2*j+1)+1) s1 ++ s3 :: L, s3, t⟩
      ⟨B, s1 :: s1 :: s3 :: s3 :: (fun u => s1 :: s1 :: s3 :: s3 :: u)^[j] (s3 :: L),
        t.headD s0, t.tail⟩ := by
  refine .head (b := ⟨A, List.replicate (2*(2*j+1)) s1 ++ s3 :: L, s1, s4 :: t⟩) rfl
    ((back (2*j+1) L (s4 :: t)).trans ?_)
  rw [Function.iterate_succ_apply]
  exact (fours j (s3 :: L) (s3 :: s4 :: s3 :: s4 :: t)).trans (four _ t)

-- One block of the right sweep, for a run of r = 2e+a fours or ones after m threes.
theorem block (o : List ℕ) (ho : ∀ b ∈ o, 1 ≤ b) (m e a r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hre : 2*e+a = r) (t : List Symbol) :
    let stk := fun o : List ℕ =>
      o.foldl (fun l b => s1 :: s1 :: (List.replicate (b-1) s3 ++ l)) [s1]
    let cfg := fun (z : List ℕ × ℕ × ℕ) (t : List Symbol) =>
      if z.2.1 = 0 then Cfg.mk B (stk z.1) s3 t
      else if z.2.1 = 1 then Cfg.mk B (List.replicate z.2.2 s3 ++ stk z.1) s4 t
      else Cfg.mk B (s1 :: s1 :: (List.replicate z.2.2 s3 ++ stk z.1)) (t.headD s0) t.tail
    let good := fun z : List ℕ × ℕ × ℕ => (∀ b ∈ z.1, 1 ≤ b) ∧
      (z.2.1 = 0 ∧ z.2.2 = 0 ∨ z.2.1 = 1 ∧ 1 ≤ z.2.2 ∨ z.2.1 = 2 ∧ 1 ≤ z.2.2)
    let d := if r % 4 = 1 then 1 else 2
    let z := if r % 2 = 0 then (o ++ (m+1) :: List.replicate (r/2-1) 1, 0, 0)
      else if r/4 = 0 then (o, d, m+d)
      else (o ++ (m+3) :: List.replicate (r/4-1) 3, d, d)
    good z ∧ ReflTransGen (step · = some ·)
      ⟨B, List.replicate (2*e) s1 ++ (List.replicate m s3 ++ stk o),
        (List.replicate a s4 ++ s3 :: t).headD s0, (List.replicate a s4 ++ s3 :: t).tail⟩
      (cfg z t) := by
  intro stk cfg good d z
  obtain ⟨hev, hod⟩ := run4 e a (List.replicate m s3 ++ stk o) t
  rw [hre] at hev hod
  have s1s (n : ℕ) (l : List Symbol) : (List.replicate n 1).foldl
      (fun l b => s1 :: s1 :: (List.replicate (b-1) s3 ++ l)) l = List.replicate (2*n) s1 ++ l := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      change List.replicate (2*n) s1 ++ s1 :: s1 :: l = _
      rw [rep_cons, rep_cons]; rfl
  have s3s (n : ℕ) (l : List Symbol) : (List.replicate n 3).foldl
      (fun l b => s1 :: s1 :: (List.replicate (b-1) s3 ++ l)) l =
      (fun u => s1 :: s1 :: s3 :: s3 :: u)^[n] l := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]; rfl
  obtain ⟨m, rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
  by_cases h2 : r % 2 = 0
  · obtain ⟨i, hi⟩ : ∃ i, r = 2*(i+1) := ⟨r/2-1, by omega⟩
    have hz : z = (o ++ (m+1+1) :: List.replicate i 1, 0, 0) := by
      simp only [z, if_pos h2]
      rw [show r/2-1 = i by omega]
    refine ⟨?_, ?_⟩
    · rw [hz]
      refine ⟨fun b hb => ?_, Or.inl ⟨rfl, rfl⟩⟩
      rcases List.mem_append.mp hb with h | h
      · exact ho b h
      · rcases List.mem_cons.mp h with h | h
        · omega
        · rw [List.eq_of_mem_replicate h]
    · have e1 : stk (o ++ (m+1+1) :: List.replicate i 1) =
          List.replicate r s1 ++ (List.replicate (m+1) s3 ++ stk o) := by
        simp only [stk, List.foldl_append, List.foldl_cons, s1s]
        rw [hi, rep_cons, rep_cons]; rfl
      rw [hz]
      change ReflTransGen _ _ (Cfg.mk B (stk (o ++ (m+1+1) :: List.replicate i 1)) s3 t)
      rw [e1]
      exact hev h2
  · have h1 : r % 2 = 1 := by omega
    have go := hod h1
    by_cases h4 : r % 4 = 1
    · obtain ⟨j, hj⟩ : ∃ j, r = 2*(2*j)+1 := ⟨r/4, by omega⟩
      have hd : d = 1 := if_pos h4
      rw [hj] at go
      have go := go.trans (odd1 j (List.replicate m s3 ++ stk o) t)
      rcases j with _ | j
      · have hz : z = (o, 1, m+1+1) := by
          simp only [z, if_neg h2, hd]; rw [if_pos (by omega)]
        rw [hz]
        exact ⟨⟨ho, Or.inr (Or.inl ⟨rfl, by simp⟩)⟩, go⟩
      · have hz : z = (o ++ (m+1+3) :: List.replicate j 3, 1, 1) := by
          simp only [z, if_neg h2, hd]; rw [if_neg (by omega), show r/4-1 = j by omega]
        rw [hz]
        refine ⟨⟨fun b hb => ?_, Or.inr (Or.inl ⟨rfl, le_refl _⟩)⟩, ?_⟩
        · rcases List.mem_append.mp hb with h | h
          · exact ho b h
          · rcases List.mem_cons.mp h with h | h
            · omega
            · rw [List.eq_of_mem_replicate h]; omega
        · change ReflTransGen _ _ (Cfg.mk B
            (s3 :: stk (o ++ (m+1+3) :: List.replicate j 3)) s4 t)
          simp only [stk, List.foldl_append, List.foldl_cons, s3s]
          exact go
    · obtain ⟨j, hj⟩ : ∃ j, r = 2*(2*j+1)+1 := ⟨r/4, by omega⟩
      have hd : d = 2 := if_neg h4
      rw [hj] at go
      have go := go.trans (odd3 j (List.replicate m s3 ++ stk o) t)
      rcases j with _ | j
      · have hz : z = (o, 2, m+1+2) := by
          simp only [z, if_neg h2, hd]; rw [if_pos (by omega)]
        rw [hz]
        exact ⟨⟨ho, Or.inr (Or.inr ⟨rfl, by simp⟩)⟩, go⟩
      · have hz : z = (o ++ (m+1+3) :: List.replicate j 3, 2, 2) := by
          simp only [z, if_neg h2, hd]; rw [if_neg (by omega), show r/4-1 = j by omega]
        rw [hz]
        refine ⟨⟨fun b hb => ?_, Or.inr (Or.inr ⟨rfl, by simp⟩)⟩, ?_⟩
        · rcases List.mem_append.mp hb with h | h
          · exact ho b h
          · rcases List.mem_cons.mp h with h | h
            · omega
            · rw [List.eq_of_mem_replicate h]; omega
        · change ReflTransGen _ _ (Cfg.mk B
            (s1 :: s1 :: s3 :: s3 :: stk (o ++ (m+1+3) :: List.replicate j 3)) (t.headD s0) t.tail)
          simp only [stk, List.foldl_append, List.foldl_cons, s3s]
          exact go
-- One round of the machine is one pass over the list of block lengths.
theorem round (L : List ℕ) (hA : ∀ a ∈ L, 1 ≤ a) :
    let push := fun (z : List ℕ × ℕ × ℕ) (a : ℕ) =>
      let r := a + z.2.1
      let m := if z.2.1 = 0 then z.2.2 + 1 else z.2.2
      let d := if r % 4 = 1 then 1 else 2
      if r % 2 = 0 then (z.1 ++ (m+1) :: List.replicate (r/2-1) 1, 0, 0)
      else if r/4 = 0 then (z.1, d, m+d)
      else (z.1 ++ (m+3) :: List.replicate (r/4-1) 3, d, d)
    let enc := fun L : List ℕ => L.flatMap (fun a => s3 :: List.replicate a s4) ++ [s3, s2]
    let z := L.foldl push ([1], 0, 0)
    z.2.1 ≠ 1 → (∀ b ∈ z.1 ++ [z.2.2+2], 1 ≤ b) ∧
      TransGen (step · = some ·) ⟨B, [], s0, enc L⟩ ⟨B, [], s0, enc (z.1 ++ [z.2.2+2])⟩ := by
  intro push enc z hz
  let stk := fun o : List ℕ =>
    o.foldl (fun l b => s1 :: s1 :: (List.replicate (b-1) s3 ++ l)) [s1]
  let cfg := fun (z : List ℕ × ℕ × ℕ) (t : List Symbol) =>
    if z.2.1 = 0 then Cfg.mk B (stk z.1) s3 t
    else if z.2.1 = 1 then Cfg.mk B (List.replicate z.2.2 s3 ++ stk z.1) s4 t
    else Cfg.mk B (s1 :: s1 :: (List.replicate z.2.2 s3 ++ stk z.1)) (t.headD s0) t.tail
  let good := fun z : List ℕ × ℕ × ℕ => (∀ b ∈ z.1, 1 ≤ b) ∧
    (z.2.1 = 0 ∧ z.2.2 = 0 ∨ z.2.1 = 1 ∧ 1 ≤ z.2.2 ∨ z.2.1 = 2 ∧ 1 ≤ z.2.2)
  have one (z : List ℕ × ℕ × ℕ) (a : ℕ) (t : List Symbol) (hg : good z) (ha : 1 ≤ a) :
      good (push z a) ∧ ReflTransGen (step · = some ·)
        (cfg z (List.replicate a s4 ++ s3 :: t)) (cfg (push z a) t) := by
    obtain ⟨o, c, k⟩ := z
    obtain ⟨ho, h⟩ := hg
    dsimp only at ho h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · have h := block o ho 1 0 a (a+0) (le_refl _) (by omega) (by omega) t
      exact ⟨h.1, .head rfl h.2⟩
    · exact block o ho k 0 (a+1) (a+1) hk (by omega) (by omega) t
    · exact block o ho k 1 a (a+2) hk (by omega) (by omega) t
  have front (L : List ℕ) : enc L = s3 :: (enc L).tail := by cases L <;> rfl
  have walk (L : List ℕ) (z : List ℕ × ℕ × ℕ) (hA : ∀ a ∈ L, 1 ≤ a) (hg : good z) :
      good (L.foldl push z) ∧ ReflTransGen (step · = some ·)
        (cfg z (enc L).tail) (cfg (L.foldl push z) [s2]) := by
    induction L generalizing z with
    | nil => exact ⟨hg, .refl⟩
    | cons a L ih =>
      obtain ⟨h1, h2⟩ := one z a (enc L).tail hg (hA a (by simp))
      obtain ⟨h3, h4⟩ := ih (push z a) (fun b hb => hA b (by simp [hb])) h1
      have e : (enc (a :: L)).tail = List.replicate a s4 ++ s3 :: (enc L).tail := by
        rw [← front L]
        simp [enc]
      rw [e]
      exact ⟨h3, h2.trans h4⟩
  have start (t : List Symbol) : TransGen (step · = some ·)
      ⟨B, [], s0, s3 :: t⟩ (cfg ([1], 0, 0) t) :=
    .head' (b := ⟨A, [], s0, s2 :: s3 :: t⟩) rfl <|
    .head (b := ⟨B, [s1], s2, s3 :: t⟩) rfl <|
    .head (b := ⟨B, [], s1, s4 :: s3 :: t⟩) rfl <|
    .head (b := ⟨A, [], s0, s4 :: s4 :: s3 :: t⟩) rfl <|
    .head (b := ⟨B, [s1], s4, s4 :: s3 :: t⟩) rfl <|
    .head (b := ⟨A, [s1, s1], s4, s3 :: t⟩) rfl <| .single rfl
  have shift (o : List ℕ) (w : List Symbol) :
      s3 :: (o.flatMap (fun b => List.replicate b s4 ++ [s3]) ++ w) =
        o.flatMap (fun a => s3 :: List.replicate a s4) ++ s3 :: w := by
    induction o with
    | nil => rfl
    | cons b o ih => simpa using ih
  obtain ⟨hg, hw⟩ := walk L ([1], 0, 0) hA ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
  change good z at hg
  change ReflTransGen _ _ (cfg z [s2]) at hw
  clear_value z
  obtain ⟨o, c, k⟩ := z
  obtain ⟨ho, h⟩ := hg
  dsimp only at ho h hz ⊢
  have pos : ∀ b ∈ o ++ [k+2], 1 ≤ b := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact ho b h
    · rw [List.mem_singleton.mp h]; omega
  refine ⟨pos, ?_⟩
  have left := leftSweep (o ++ [k+2]) pos [s2]
  rw [shift] at left
  have es : (o ++ [k+2]).foldl (fun l b => s1 :: s1 :: (List.replicate (b-1) s3 ++ l)) [s1] =
      s1 :: s1 :: s3 :: (List.replicate k s3 ++ stk o) := by
    rw [List.foldl_append]; rfl
  rw [es] at left
  have st := start (enc L).tail
  rw [← front L] at st
  refine (st.trans_left hw).trans_left (.trans ?_ left)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, hk⟩
  · exact .head (b := ⟨B, s3 :: stk o, s2, []⟩) rfl <|
      .head (b := ⟨B, stk o, s3, [s4]⟩) rfl <|
      .head (b := ⟨B, s3 :: stk o, s4, []⟩) rfl <|
      .head (b := ⟨A, s1 :: s3 :: stk o, s0, []⟩) rfl <|
      .head (b := ⟨B, s1 :: s1 :: s3 :: stk o, s0, []⟩) rfl <| .single rfl
  · exact absurd rfl hz
  · obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    exact .head (b := ⟨B, s1 :: s3 :: (List.replicate k s3 ++ stk o), s1, [s4]⟩) rfl <|
      .head (b := ⟨A, s3 :: (List.replicate k s3 ++ stk o), s1, [s4, s4]⟩) rfl <|
      .head (b := ⟨B, List.replicate k s3 ++ stk o, s3, [s3, s4, s4]⟩) rfl <|
      .head (b := ⟨B, s3 :: (List.replicate k s3 ++ stk o), s3, [s4, s4]⟩) rfl <|
      .head (b := ⟨B, s3 :: s3 :: (List.replicate k s3 ++ stk o), s4, [s4]⟩) rfl <|
      .head (b := ⟨A, s1 :: s3 :: s3 :: (List.replicate k s3 ++ stk o), s4, []⟩) rfl <|
      .head (b := ⟨B, s1 :: s1 :: s3 :: s3 :: (List.replicate k s3 ++ stk o), s0, []⟩) rfl <|
      .single rfl

-- The end of the list has one of four shapes, and only two of its shapes can lead to the halt.
theorem tails (A : List ℕ) (hA : ∀ a ∈ A, 1 ≤ a) :
    let push := fun (z : List ℕ × ℕ × ℕ) (a : ℕ) =>
      let r := a + z.2.1
      let m := if z.2.1 = 0 then z.2.2 + 1 else z.2.2
      let d := if r % 4 = 1 then 1 else 2
      if r % 2 = 0 then (z.1 ++ (m+1) :: List.replicate (r/2-1) 1, 0, 0)
      else if r/4 = 0 then (z.1, d, m+d)
      else (z.1 ++ (m+3) :: List.replicate (r/4-1) 3, d, d)
    let shape := fun A : List ℕ => A = [] ∨
      (∃ (P : List ℕ) (x b : ℕ), A = P ++ [x] ++ List.replicate (b+1) 2 ∧ (x = 1 ∨ 3 ≤ x ∧ 1 ≤ b)) ∨
      (∃ P : List ℕ, A = P ++ [6]) ∨ (∃ P : List ℕ, A = P ++ [5, 4]) ∨ (∃ P : List ℕ, A = P ++ [4, 4])
    let z := A.foldl push ([1], 0, 0)
    shape A → (∀ P, A = P ++ [5, 4] → (P.foldl push ([1], 0, 0)).2.1 ≠ 0) →
      (∀ P, A = P ++ [4, 4] → (P.foldl push ([1], 0, 0)).2.1 ≠ 1) →
      z.2.1 ≠ 1 ∧ shape (z.1 ++ [z.2.2+2]) := by
  intro push shape z hs h5 h4
  have p20 (o : List ℕ) : push (o, 0, 0) 2 = (o ++ [2], 0, 0) := by simp [push]
  have p10 (o : List ℕ) : push (o, 0, 0) 1 = (o, 1, 2) := by simp [push]
  have p11 (o : List ℕ) (k : ℕ) : push (o, 1, k) 1 = (o ++ [k+1], 0, 0) := by simp [push]
  have p12 (o : List ℕ) (k : ℕ) : push (o, 2, k) 1 = (o, 2, k+2) := by simp [push]
  have p21 (o : List ℕ) (k : ℕ) : push (o, 1, k) 2 = (o, 2, k+2) := by simp [push]
  have p22 (o : List ℕ) (k : ℕ) : push (o, 2, k) 2 = (o ++ [k+1, 1], 0, 0) := by simp [push]
  have p61 (o : List ℕ) (k : ℕ) : push (o, 1, k) 6 = (o ++ [k+3], 2, 2) := by simp [push]
  have twos (b : ℕ) (o : List ℕ) :
      (List.replicate b 2).foldl push (o, 0, 0) = (o ++ List.replicate b 2, 0, 0) := by
    induction b generalizing o with
    | zero => simp
    | succ b ih =>
      rw [List.replicate_succ, List.foldl_cons, p20, ih]; simp
  -- The possible states after any part of the list.
  have val (P : List ℕ) (hP : ∀ a ∈ P, 1 ≤ a) : ∃ o c k,
      P.foldl push ([1], 0, 0) = (o, c, k) ∧ (c = 0 ∧ k = 0 ∨ c = 1 ∧ k = 2 ∨
        (c = 1 ∧ k = 1 ∧ ∃ Q y, o = Q ++ [y] ∧ 3 ≤ y) ∨ c = 2 ∧ 2 ≤ k) := by
    induction P using List.reverseRecOn with
    | nil => exact ⟨_, _, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | append_singleton P a ih =>
      obtain ⟨o, c, k, e, h⟩ := ih (fun a ha => hP a (by simp [ha]))
      have ha : 1 ≤ a := hP a (by simp)
      rw [List.foldl_append, e]
      change ∃ o' c' k', push (o, c, k) a = (o', c', k') ∧ _
      by_cases h2 : (a+c) % 2 = 0
      · exact ⟨_, _, _, if_pos h2, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases h0 : (a+c)/4 = 0
        · refine ⟨_, _, _, (if_neg h2).trans (if_pos h0), ?_⟩
          dsimp only
          by_cases h1 : (a+c) % 4 = 1
          · rw [if_pos h1]
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            all_goals omega
          · rw [if_neg h1]
            refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
            split_ifs <;> omega
        · refine ⟨_, _, _, (if_neg h2).trans (if_neg h0), ?_⟩
          dsimp only
          by_cases h1 : (a+c) % 4 = 1
          · rw [if_pos h1]
            refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
            rcases hj : (a+c)/4 - 1 with _ | j
            · exact ⟨o, _, rfl, by omega⟩
            · rw [List.replicate_succ']
              exact ⟨o ++ ((if c = 0 then k + 1 else k) + 3) :: List.replicate j 3, 3, by simp, le_refl _⟩
          · rw [if_neg h1]
            exact Or.inr (Or.inr (Or.inr ⟨rfl, le_refl _⟩))
  have ok (o : List ℕ) (k n : ℕ) (hz : z = (o ++ [k, 1] ++ List.replicate n 2, 0, 0)) :
      z.2.1 ≠ 1 ∧ shape (z.1 ++ [z.2.2+2]) := by
    rw [hz]
    refine ⟨by simp, Or.inr (Or.inl ⟨o ++ [k], 1, n, ?_, Or.inl rfl⟩)⟩
    rw [List.replicate_succ']; simp
  rcases hs with rfl | ⟨P, x, b, rfl, hx⟩ | ⟨P, rfl⟩ | ⟨P, rfl⟩ | ⟨P, rfl⟩
  · exact ⟨by simp [z], Or.inr (Or.inl ⟨[], 1, 0, rfl, Or.inl rfl⟩)⟩
  · obtain ⟨o, c, k, e, h⟩ := val P (fun a ha => hA a (by simp [ha]))
    have hz : z = (List.replicate (b+1) 2).foldl push (push (o, c, k) x) := by
      simp only [z, List.foldl_append, e]; rfl
    rcases hx with rfl | ⟨hx, hb⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, Q, y, rfl, hy⟩ | ⟨rfl, hk⟩
      · rcases b with _ | b
        · rw [p10, List.replicate_succ, List.foldl_cons, p21] at hz
          have : z = (o, 2, 4) := hz
          rw [this]
          exact ⟨by simp, Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))⟩
        · rw [p10, List.replicate_succ, List.foldl_cons, p21, List.replicate_succ, List.foldl_cons,
            p22, twos] at hz
          exact ok o 5 b hz
      · have : z = (o ++ [3] ++ List.replicate (b+1) 2, 0, 0) := by
          rw [p11, twos] at hz
          exact hz
        rw [this]
        refine ⟨by simp, Or.inr (Or.inl ⟨o, 3, b+1, ?_, Or.inr ⟨le_refl _, by omega⟩⟩)⟩
        rw [List.replicate_succ' (n := b+1)]; simp
      · have : z = (Q ++ [y] ++ [2] ++ List.replicate (b+1) 2, 0, 0) := by
          rw [p11, twos] at hz
          exact hz
        rw [this]
        refine ⟨by simp, Or.inr (Or.inl ⟨Q, y, b+2, ?_, Or.inr ⟨hy, by omega⟩⟩)⟩
        rw [List.replicate_succ (n := b+2), List.replicate_succ' (n := b+1)]; simp
      · rw [p12, List.replicate_succ, List.foldl_cons, p22, twos] at hz
        exact ok o (k+2+1) b hz
    · obtain ⟨b, rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
      by_cases h2 : (x+c) % 2 = 0
      · obtain ⟨i, hi⟩ : ∃ i, (x+c)/2-1 = i+1 := ⟨(x+c)/2-2, by omega⟩
        have e1 : ∃ m, push (o, c, k) x = (o ++ m :: List.replicate (i+1) 1, 0, 0) :=
          ⟨_, (if_pos h2).trans (by rw [← hi])⟩
        obtain ⟨m, e1⟩ := e1
        rw [e1, twos] at hz
        rw [hz]
        refine ⟨by simp, Or.inr (Or.inl ⟨o ++ m :: List.replicate i 1, 1, b+2, ?_, Or.inl rfl⟩)⟩
        rw [List.replicate_succ' (n := i), List.replicate_succ' (n := b+2)]; simp
      · by_cases h1 : (x+c) % 4 = 1
        · have h0 : ¬ (x+c)/4 = 0 := by omega
          have e1 : ∃ o', push (o, c, k) x = (o', 1, 1) :=
            ⟨o ++ ((if c = 0 then k+1 else k) + 3) :: List.replicate ((x+c)/4-1) 3, by
              simp only [push, if_neg h2, if_neg h0, if_pos h1]⟩
          obtain ⟨o', e1⟩ := e1
          rw [e1, List.replicate_succ, List.foldl_cons, p21, List.replicate_succ, List.foldl_cons,
            p22, twos] at hz
          exact ok o' 4 b hz
        · have e1 : ∃ o' k', push (o, c, k) x = (o', 2, k') := by
            by_cases h0 : (x+c)/4 = 0
            · exact ⟨o, (if c = 0 then k+1 else k) + 2, by
                simp only [push, if_neg h2, if_pos h0, if_neg h1]⟩
            · exact ⟨o ++ ((if c = 0 then k+1 else k) + 3) :: List.replicate ((x+c)/4-1) 3, 2, by
                simp only [push, if_neg h2, if_neg h0, if_neg h1]⟩
          obtain ⟨o', k', e1⟩ := e1
          rw [e1, List.replicate_succ, List.foldl_cons, p22, twos] at hz
          exact ok o' (k'+1) (b+1) hz
  · obtain ⟨o, c, k, e, h⟩ := val P (fun a ha => hA a (by simp [ha]))
    have hz : z = push (o, c, k) 6 := by
      simp only [z, List.foldl_append, e]; rfl
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, hk⟩
    · exact ok (o ++ [2]) 1 0 (hz.trans (by simp [push]))
    · have : z = (o ++ [5], 2, 2) := hz.trans (p61 o 2)
      rw [this]
      exact ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inl ⟨o, by simp⟩)))⟩
    · have : z = (o ++ [4], 2, 2) := hz.trans (p61 o 1)
      rw [this]
      exact ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr ⟨o, by simp⟩)))⟩
    · exact ok (o ++ [k+1, 1]) 1 0 (hz.trans (by simp [push, List.replicate]))
  · obtain ⟨o, c, k, e, h⟩ := val P (fun a ha => hA a (by simp [ha]))
    have hne := h5 P rfl
    have hz : z = push (push (o, c, k) 5) 4 := by
      simp only [z, List.foldl_append, e]; rfl
    rw [e] at hne
    have c1 (k : ℕ) (hz : z = push (push (o, 1, k) 5) 4) :
        z.2.1 ≠ 1 ∧ shape (z.1 ++ [z.2.2+2]) :=
      ok (o ++ [k+1, 1, 1]) 2 0 (hz.trans (by simp [push, List.replicate]))
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, hk⟩
    · exact absurd rfl hne
    · exact c1 _ hz
    · exact c1 _ hz
    · exact ok (o ++ [k+3, 3]) 1 0 (hz.trans (by simp [push, List.replicate]))
  · obtain ⟨o, c, k, e, h⟩ := val P (fun a ha => hA a (by simp [ha]))
    have hne := h4 P rfl
    have hz : z = push (push (o, c, k) 4) 4 := by
      simp only [z, List.foldl_append, e]; rfl
    rw [e] at hne
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, hk⟩
    · exact ok (o ++ [2, 1]) 2 0 (hz.trans (by simp [push, List.replicate]))
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact ok (o ++ [k+1, 1, 1]) 2 0 (hz.trans (by simp [push, List.replicate]))

-- After n rounds (visits to the left end) the tape is 3 4^a1 3 4^a2 ... 3 4^am 3 2, with the empty list at n = 0,
-- and one round is one pass over the list [a1,...,am] (theorem round). The state of the pass is (finished blocks,
-- carry, open threes). The machine survives a round whose pass does not end with carry 1, and halts otherwise.
-- Theorem tails: from round 1 on the list ends in 1 2..2, in x 2..2 with x at least 3 and two or more 2s, in 6,
-- in 5 4 or in 4 4. So there are two separate ways to halt, one per hypothesis.
-- H1: the pass never reaches a final 5 4 with carry 0.
-- Tested (computed, not proved): no event in the first 60000 rounds (over 1.7 * 10^10 machine steps); there
-- the list ends in at least six 2s from round 30 on. Some other starting lists do reach each event, so a proof
-- has to use the orbit of the empty list.
def H1 : Prop :=
  let push := fun (z : List ℕ × ℕ × ℕ) (a : ℕ) =>
    let r := a + z.2.1
    let m := if z.2.1 = 0 then z.2.2 + 1 else z.2.2
    let d := if r % 4 = 1 then 1 else 2
    if r % 2 = 0 then (z.1 ++ (m+1) :: List.replicate (r/2-1) 1, 0, 0)
    else if r/4 = 0 then (z.1, d, m+d)
    else (z.1 ++ (m+3) :: List.replicate (r/4-1) 3, d, d)
  let pass := fun A : List ℕ => A.foldl push ([1], 0, 0)
  let next := fun A : List ℕ => (pass A).1 ++ [(pass A).2.2 + 2]
  ∀ (n : ℕ) (P : List ℕ), next^[n] [] = P ++ [5, 4] → (pass P).2.1 ≠ 0

-- H2: the pass never reaches a final 4 4 with carry 1. Same tests as H1. In one round H1 and H2 cannot both fail.
def H2 : Prop :=
  let push := fun (z : List ℕ × ℕ × ℕ) (a : ℕ) =>
    let r := a + z.2.1
    let m := if z.2.1 = 0 then z.2.2 + 1 else z.2.2
    let d := if r % 4 = 1 then 1 else 2
    if r % 2 = 0 then (z.1 ++ (m+1) :: List.replicate (r/2-1) 1, 0, 0)
    else if r/4 = 0 then (z.1, d, m+d)
    else (z.1 ++ (m+3) :: List.replicate (r/4-1) 3, d, d)
  let pass := fun A : List ℕ => A.foldl push ([1], 0, 0)
  let next := fun A : List ℕ => (pass A).1 ++ [(pass A).2.2 + 2]
  ∀ (n : ℕ) (P : List ℕ), next^[n] [] = P ++ [4, 4] → (pass P).2.1 ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_bb25_random_walk.main := by
  intro h1 h2
  let push := fun (z : List ℕ × ℕ × ℕ) (a : ℕ) =>
    let r := a + z.2.1
    let m := if z.2.1 = 0 then z.2.2 + 1 else z.2.2
    let d := if r % 4 = 1 then 1 else 2
    if r % 2 = 0 then (z.1 ++ (m+1) :: List.replicate (r/2-1) 1, 0, 0)
    else if r/4 = 0 then (z.1, d, m+d)
    else (z.1 ++ (m+3) :: List.replicate (r/4-1) 3, d, d)
  let pass := fun A : List ℕ => A.foldl push ([1], 0, 0)
  let next := fun A : List ℕ => (pass A).1 ++ [(pass A).2.2 + 2]
  let enc := fun A : List ℕ => A.flatMap (fun a => s3 :: List.replicate a s4) ++ [s3, s2]
  let shape := fun A : List ℕ => A = [] ∨
    (∃ (P : List ℕ) (x b : ℕ), A = P ++ [x] ++ List.replicate (b+1) 2 ∧ (x = 1 ∨ 3 ≤ x ∧ 1 ≤ b)) ∨
    (∃ P : List ℕ, A = P ++ [6]) ∨ (∃ P : List ℕ, A = P ++ [5, 4]) ∨ (∃ P : List ℕ, A = P ++ [4, 4])
  have follow (a b : Cfg) (h : ReflTransGen (step · = some ·) a b) (t : ℕ) (ht : run t = some a) :
      ∃ u, t ≤ u ∧ run u = some b := by
    induction h with
    | refl => exact ⟨t, le_refl _, ht⟩
    | tail _ hs ih =>
      obtain ⟨u, hu, e⟩ := ih
      exact ⟨u+1, by omega, by rw [run, e]; exact hs⟩
  have live (n : ℕ) : (∀ a ∈ next^[n] [], 1 ≤ a) ∧ shape (next^[n] []) ∧
      ∃ t, n ≤ t ∧ run t = some ⟨B, [], s0, enc (next^[n] [])⟩ := by
    induction n with
    | zero => exact ⟨by simp, Or.inl rfl, 3, by omega, rfl⟩
    | succ n ih =>
      obtain ⟨pos, sh, t, ht, e⟩ := ih
      obtain ⟨hc, sh'⟩ := tails (next^[n] []) pos sh (h1 n) (h2 n)
      obtain ⟨pos', go⟩ := round (next^[n] []) pos hc
      rw [Function.iterate_succ_apply']
      obtain ⟨c, hs, go⟩ := TransGen.head'_iff.mp go
      obtain ⟨u, hu, e'⟩ := follow c _ go (t+1) (by rw [run, e]; exact hs)
      exact ⟨pos', sh', u, by omega, e'⟩
  intro n halt
  obtain ⟨_, _, t, ht, e⟩ := live n
  have stuck (k : ℕ) : run (n+k) = none := by
    induction k with
    | zero => exact halt
    | succ k ih => rw [← Nat.add_assoc, run, ih]; rfl
  have := stuck (t-n)
  rw [Nat.add_sub_of_le ht, e] at this
  contradiction

end OMA.R_bb25_random_walk_R1
