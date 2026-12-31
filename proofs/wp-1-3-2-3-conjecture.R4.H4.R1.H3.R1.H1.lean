import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H4_R1_H3_R1
import Mathlib
/- 依据 Andres Aguilera 的 Lean 形式化修改、合并，
   A gap above one third in the balance constants of finite posets
   https://doi.org/10.5281/zenodo.25307968 (2026-12-16).
   Original contributions by Andres Aguilera. All rights reserved.
   下列局部修改适配 Lean 4.33.1。 -/
theorem idxOf_cons_eq {α : Type} [DecidableEq α] (y x : α) (w : List α) :
    (y::w).idxOf x = if y = x then 0 else w.idxOf x + 1 := by
  rw [List.idxOf_cons]
  by_cases e : y = x
  · simp [e]
  · simp [e, beq_eq_false_iff_ne.mpr e]

section
namespace Cover
def PrefixClosed (d : List Nat) (u : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < d.length), u.testBit i = true →
    ∀ j, (d[i]).testBit j = true → j < i ∧ u.testBit j = true
def Legal (d : List Nat) (u : Nat) : Prop := u < 2 ^ d.length ∧ PrefixClosed d u
inductive Valid : List Nat → List Nat → Prop where
  | nil (d) : Valid d []
  | cons {d u us} (h : Legal d u) (t : Valid (d ++ [u]) us) : Valid d (u :: us)
def grow (acc : Nat × List Nat) (code : Nat) : Nat × List Nat :=
  (acc.1+1, acc.2 ++ ((acc.2.filter (fun v => code &&& v == code)).map
    (fun v => v ||| 2 ^ acc.1)))
def ideals (d : List Nat) : List Nat := (d.foldl grow (0,[0])).2
theorem rev_ind {P : List Nat → Prop} (d : List Nat) (z : P [])
    (s : ∀ a x, P a → P (a ++ [x])) : P d := by
  rw [← List.reverse_reverse d]
  generalize d.reverse = r
  induction r with
  | nil => exact z
  | cons x r ih => rw [List.reverse_cons]; exact s _ _ ih
theorem index (d : List Nat) : (d.foldl grow (0,[0])).1 = d.length := by
  induction d using rev_ind with
  | z => rfl
  | s a x ih => simp [List.foldl_append, grow, ih]
theorem grow_ideals (d : List Nat) (k : Nat) :
    ideals (d ++ [k]) = ideals d ++
      ((ideals d).filter (fun v => k &&& v == k)).map (fun v => v ||| 2 ^ d.length) := by
  simp only [ideals, List.foldl_append, List.foldl_cons, List.foldl_nil, grow, index]
theorem mod_keep (u n : Nat) (h : u.testBit n = false) :
    u % (2 ^ (n+1)) = u % (2 ^ n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases e : n = i
  · subst i; simp [h]
  · have eq : (i < n+1) = (i < n) := propext (by omega)
    simp [eq]
theorem mod_take (u n : Nat) (h : u.testBit n = true) :
    u % (2 ^ (n+1)) = u % (2 ^ n) ||| 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases e : n = i
  · subst i; simp [h]
  · have eq : (i < n+1) = (i < n) := propext (by omega)
    simp [eq,e]
theorem low_bits (d : List Nat) (u : Nat) (h : PrefixClosed d u) :
    u % 2 ^ d.length ∈ ideals d := by
  induction d using rev_ind with
  | z => simp [ideals, Nat.mod_one]
  | s a x ih =>
    have prev : PrefixClosed a u := by
      intro i hi hu j hj
      exact h i (by simp; omega) hu j (by rw [List.getElem_append_left hi]; exact hj)
    have old := ih prev
    rw [grow_ideals, List.mem_append]
    simp only [List.length_append, List.length_cons, List.length_nil]
    cases e : u.testBit a.length with
    | false => exact .inl (mod_keep u a.length e ▸ old)
    | true =>
      have test : x &&& (u % 2 ^ a.length) = x := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
        cases w : x.testBit j with
        | false => rfl
        | true =>
          have k := h a.length (by simp) e j (by
            rw [List.getElem_append_right (Nat.le_refl _)]
            simpa using w)
          simp [k.1,k.2]
      exact .inr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨old, beq_iff_eq.mpr test⟩,
          (mod_take u a.length e).symm⟩)
theorem legal_mem {d : List Nat} {u : Nat} (h : Legal d u) : u ∈ ideals d := by
  have a := low_bits d u h.2
  rw [Nat.mod_eq_of_lt h.1] at a
  exact a
end Cover
end

section
namespace Cover
inductive Kind where | minima | one | many
  deriving DecidableEq, Repr
structure Node where
  d : List Nat
  flag : Bool
  deriving DecidableEq, Repr
def root : Kind → Node
  | .minima => ⟨[0],true⟩
  | _ => ⟨[0,0,1],false⟩
def Many (r : List Nat) (b : Bool) (us : List Nat) : Prop :=
  match r with
  | [] => b = false ∧ 1 ∈ us
  | i::is =>
    if i = 1 then (b = true ↔ 1 ∈ is ++ us)
    else b = false ∧ 1 ∈ is ++ us
def Meaning (t : Kind) (n : Node) (us : List Nat) : Prop :=
  match t with
  | .minima => (n.flag = true ↔ 0 ∈ us)
  | .one => n.flag = false ∧ 0 ∉ us ∧ 1 ∉ us ∧ 2 ∉ us ∧
      3 ∈ n.d ++ us ∧ 5 ∈ n.d ++ us
  | .many => 3 ≤ n.d.length ∧ 0 ∉ us ∧ Many (n.d.drop 3) n.flag us
def choicesMany (r : List Nat) (b : Bool) (u : Nat) : List Bool :=
  if u = 0 then [] else
  match r with
  | [] => if u = 1 then [false,true] else [false]
  | i::_ => if i = 1 ∧ b = false ∧ u = 1 then [] else [b]
def choices (t : Kind) (n : Node) (u : Nat) : List Bool :=
  match t with
  | .minima => if u = 0 then (if n.flag then [true,false] else []) else [n.flag]
  | .one => if u = 0 ∨ u = 1 ∨ u = 2 then [] else [false]
  | .many => choicesMany (n.d.drop 3) n.flag u
def following (t : Kind) (n : Node) : List Node :=
  (ideals n.d).flatMap (fun u =>
    (choices t n u).map (fun b => ⟨n.d ++ [u], b⟩))
theorem many_step (r : List Nat) (b : Bool) (u : Nat) (us : List Nat)
    (hu : u ≠ 0) (h : Many r b (u::us)) :
    ∃ c ∈ choicesMany r b u, Many (r ++ [u]) c us := by
  cases r with
  | nil =>
    simp [Many] at h
    by_cases w : u = 1
    · subst u
      by_cases a : 1 ∈ us
      · exact ⟨true, by simp [choicesMany], by simp [Many,a]⟩
      · exact ⟨false, by simp [choicesMany], by simp [Many,a]⟩
    · have a : 1 ∈ us := h.2.resolve_left (Ne.symm w)
      exact ⟨false, by simp [choicesMany,hu,w], by simp [Many,w,a]⟩
  | cons i is =>
    have a : ¬(i = 1 ∧ b = false ∧ u = 1) := by
      intro hx
      obtain ⟨rfl,rfl,rfl⟩ := hx
      simp [Many] at h
    exact ⟨b,by simp [choicesMany,hu,a], by simpa [Many] using h⟩
theorem flag_step (t : Kind) (n : Node) (u : Nat) (us : List Nat)
    (h : Meaning t n (u::us)) :
    ∃ c ∈ choices t n u, Meaning t ⟨n.d ++ [u], c⟩ us := by
  cases t with
  | minima =>
    by_cases e : u = 0
    · subst u
      have b : n.flag = true := h.mpr (by simp)
      by_cases v : 0 ∈ us
      · exact ⟨true, by simp [choices,b], by simp [Meaning,v]⟩
      · exact ⟨false, by simp [choices,b], by simp [Meaning,v]⟩
    · exact ⟨n.flag, by simp [choices,e], by simpa [Meaning,Ne.symm e] using h⟩
  | one =>
    simp only [Meaning,List.mem_cons,not_or] at h
    obtain ⟨_,⟨a,aa⟩,⟨b,bb⟩,⟨c,cc⟩,d,e⟩ := h
    exact ⟨false,by simp [choices,Ne.symm a,Ne.symm b,Ne.symm c],rfl,aa,bb,cc,
      by simpa using d,by simpa using e⟩
  | many =>
    obtain ⟨a,b,c⟩ := h
    have hu : u ≠ 0 := by intro e; subst u; exact b (by simp)
    obtain ⟨v,hv,w⟩ := many_step _ _ _ _ hu c
    refine ⟨v,hv,by simp; omega,fun m => b (List.mem_cons.mpr (.inr m)),?_⟩
    rw [List.drop_append_of_le_length a]
    exact w
theorem follow {t : Kind} {n : Node} {u : Nat} {us : List Nat}
    (h : Meaning t n (u::us)) (hu : Legal n.d u) :
    ∃ c, (⟨n.d ++ [u],c⟩ : Node) ∈ following t n ∧ Meaning t ⟨n.d ++ [u],c⟩ us := by
  obtain ⟨b,hb,m⟩ := flag_step t n u us h
  exact ⟨b, List.mem_flatMap.mpr ⟨u,legal_mem hu,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,m⟩
end Cover
end

section
namespace Cover
structure Request where
  ban : List Nat
  need : List Nat
  deriving DecidableEq, Repr
def Absent (ban us : List Nat) : Prop := ∀ j ∈ ban, j ∉ us
def Present (need us : List Nat) : Prop := ∀ j ∈ need, j ∈ us
def Fits (r : Request) (us : List Nat) : Prop :=
  Absent r.ban us ∧ Present r.need us
def missing (l d : List Nat) : List Nat := l.filter (fun i => !(d.contains i))
theorem missing_mem {i : Nat} {l d : List Nat} :
    i ∈ missing l d ↔ i ∈ l ∧ i ∉ d := by
  simp [missing]
def baseMany (r : List Nat) (b : Bool) : Request :=
  match r with
  | [] => ⟨[0],[1]⟩
  | i::is =>
    if i = 1 ∧ b = false then ⟨[0,1],[]⟩ else ⟨[0],missing [1] is⟩
def base (t : Kind) (n : Node) : Request :=
  match t with
  | .minima => if n.flag then ⟨[],[0]⟩ else ⟨[0],[]⟩
  | .one => ⟨[0,1,2],missing [3,5] n.d⟩
  | .many => baseMany (n.d.drop 3) n.flag
theorem many_fits {r us : List Nat} {b : Bool} (h : Many r b us) (u : 0 ∉ us) :
    Fits (baseMany r b) us := by
  cases r with
  | nil => simp [Fits,baseMany,Absent,Present,u,h.2]
  | cons i is =>
    by_cases v : i = 1
    · subst i
      cases b
      · simp [Many] at h
        simp [Fits,baseMany,Absent,Present,u,h]
      · simp [Many] at h
        simp [Fits,baseMany,Absent,Present,u,missing_mem]
        grind
    · simp [Many,v] at h
      simp [Fits,baseMany,Absent,Present,u,v,missing_mem]
      grind
theorem base_fits {t : Kind} {n : Node} {us : List Nat} (h : Meaning t n us) :
    Fits (base t n) us := by
  cases t with
  | minima =>
    cases b : n.flag <;> simp [Meaning, b] at h <;> simp [base,b,Fits,Absent,Present,h]
  | one =>
    simp [Meaning] at h
    simp [base,Fits,Absent,Present,missing_mem]
    grind
  | many => exact many_fits h.2.2 h.2.1
def routine (ban need : List Nat) : List Request → Bool
  | [] => false
  | r::rs =>
    r.ban.all (fun i => ban.contains i) &&
    match missing r.need need with
    | [] => true
    | [a] => routine (a::ban) need rs
    | _ => false
theorem routine_hit {ban need us : List Nat} {rs : List Request}
    (b : Absent ban us) (e : Present need us)
    (ok : routine ban need rs = true) : ∃ r ∈ rs, Fits r us := by
  induction rs generalizing ban with
  | nil => contradiction
  | cons r rs ih =>
    rw [routine, Bool.and_eq_true] at ok
    have ban_ok : Absent r.ban us := by
      intro i v
      exact b i (List.contains_iff_mem.mp (List.all_eq_true.mp ok.1 _ v))
    by_cases good : Present r.need us
    · exact ⟨r,by simp,ban_ok,good⟩
    · have bad : ∃ i ∈ r.need, i ∉ us := by
        unfold Present at good
        exact Classical.byContradiction fun c =>
          good (fun i a => Classical.byContradiction fun h => c ⟨i,a,h⟩)
      obtain ⟨i,hi,hu⟩ := bad
      have mi : i ∈ missing r.need need := missing_mem.mpr ⟨hi,fun p => hu (e i p)⟩
      have right := ok.2
      cases w : missing r.need need with
      | nil => simp [w] at mi
      | cons a l =>
        cases l with
        | cons j l => simp [w] at right
        | nil =>
          simp [w] at mi right
          subst i
          have b' : Absent (a::ban) us := by
            intro j y
            rcases List.mem_cons.mp y with hj|hj
            · subst j; exact hu
            · exact b j hj
          obtain ⟨q,y,z⟩ := ih b' right
          exact ⟨q,List.mem_cons.mpr (.inr y),z⟩
end Cover
end

section
namespace Cover
inductive Plan where
  | reserve
  | leaf (n : Node) (rows : List Request)
  | split (children : List Plan)
inductive Found (n : Node) (r : Request) : Plan → Prop where
  | here {rs} (h : r ∈ rs) : Found n r (.leaf n rs)
  | child {cs c} (h : c ∈ cs) (s : Found n r c) : Found n r (.split cs)
def Reserved (t : Kind) (full : List Nat) : Prop :=
  t = .minima ∧ ∃ us, full = [0,0,1] ++ us ∧ 0 ∉ us
def Hit (t : Kind) (p : Plan) (full : List Nat) : Prop :=
  Reserved t full ∨ ∃ n r us, Found n r p ∧ full = n.d ++ us ∧ us ≠ [] ∧
    Meaning t n us ∧ Fits r us
def ready (t : Kind) (n : Node) (rows : List Request) : Bool :=
  let r := base t n
  routine r.ban r.need rows
def verify : Nat → Kind → Node → Plan → Bool
  | 0, _, _, _ => false
  | _+1, t, n, .reserve => decide (t = .minima ∧ n = ⟨[0,0,1],false⟩)
  | _+1, t, n, .leaf v rs => decide (n = v) && ready t n rs
  | h+1, t, n, .split cs =>
    let ns := following t n
    (ns.length == cs.length) &&
      (ns.zip cs).all (fun (v,c) => verify h t v c)
theorem zip_left {X Y : Type} {xs : List X} {ys : List Y} {x : X}
    (h : xs.length = ys.length) (hx : x ∈ xs) :
    ∃ y ∈ ys, (x,y) ∈ xs.zip ys := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
  have j : i < ys.length := by omega
  have k : i < (xs.zip ys).length := by rw [List.length_zip]; omega
  exact ⟨ys[i], List.getElem_mem j, List.mem_iff_getElem.mpr
    ⟨i,k,by rw [List.getElem_zip,e]⟩⟩
theorem descend {h : Nat} {t : Kind} {n a : Node} {cs : List Plan}
    (ok : verify (h+1) t n (.split cs) = true) (next : a ∈ following t n) :
    ∃ c ∈ cs, verify h t a c = true := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨p,hp,k⟩ := zip_left ok.1 next
  exact ⟨p,hp,ok.2 _ k⟩
theorem verify_sound {h : Nat} {t : Kind} {n : Node} {p : Plan} {us : List Nat}
    (ok : verify h t n p = true)
    (v : Valid n.d us) (m : Meaning t n us) (l : h ≤ us.length) :
    Hit t p (n.d ++ us) := by
  induction h generalizing n p us with
  | zero => contradiction
  | succ h ih =>
    cases p with
    | reserve =>
      simp only [verify,decide_eq_true_eq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact .inl ⟨rfl,us,rfl,by simpa [Meaning] using m⟩
    | leaf a rows =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,accept⟩ := ok
      have f := base_fits m
      obtain ⟨r,hp,b⟩ := routine_hit f.1 f.2 accept
      have nonempty : us ≠ [] := by intro e; simp [e] at l
      exact .inr ⟨n,r,us,.here hp,rfl,nonempty,m,b⟩
    | split cs =>
      cases us with
      | nil => simp at l
      | cons u us =>
        cases v with
        | cons step rest =>
          obtain ⟨b,hb,mb⟩ := follow m step
          obtain ⟨c,hc,vc⟩ := descend ok hb
          have r := ih vc rest mb (by simpa using l)
          change Hit t c ((n.d ++ [u]) ++ us) at r
          rw [List.append_assoc,List.singleton_append] at r
          rcases r with a|⟨w,z,ts,hz,e,nz,pz,fz⟩
          · exact .inl a
          · exact .inr ⟨w,z,ts,.child hc hz,e,nz,pz,fz⟩
def Covers (h : Nat) (t : Kind) (p : Plan) : Prop :=
  ∀ us, Valid (root t).d us → Meaning t (root t) us → h ≤ us.length →
    Hit t p ((root t).d ++ us)
theorem root_sound {h : Nat} {t : Kind} {p : Plan} (ok : verify h t (root t) p = true) :
    Covers h t p := fun _ v m l => verify_sound ok v m l
end Cover
end

section
namespace Cover
def Applies (t : Kind) (p : Plan) (full : List Nat) : Prop :=
  ∃ n r us, Found n r p ∧ full = n.d ++ us ∧ us ≠ [] ∧ Meaning t n us ∧ Fits r us
def Branches (m o v : Plan) (d : List Nat) : Prop :=
  Applies .minima m d ∨ Applies .one o d ∨ Applies .many v d
def UniqueChild (d : List Nat) : Prop :=
  ∀ tail, d = [0,0,1] ++ tail → 0 ∉ tail → 1 ∉ tail →
    2 ∉ tail ∧ 3 ∈ tail ∧ 5 ∈ tail
theorem suffix_valid {tail : List Nat} (v : Valid [0] (0::1::tail)) :
    Valid [0,0,1] tail := by
  cases v with
  | cons _ rest =>
    cases rest with
    | cons _ w => exact w
theorem unite {m o v : Plan} (cm : Covers 12 .minima m) (co : Covers 10 .one o)
    (cv : Covers 10 .many v) (us : List Nat) (legal : Valid [0] us)
    (other : 0 ∈ us) (long : 12 ≤ us.length) (special : UniqueChild (0::us)) :
    Branches m o v (0::us) := by
  have start : Meaning .minima (root .minima) us := by simp [Meaning,root,other]
  have first : Hit .minima m (0::us) := cm us legal start long
  rcases first with ⟨_,tail,e,h0⟩|r
  · have eq : us = 0::1::tail := (List.cons.inj e).2
    subst us
    have vp := suffix_valid legal
    have len : 10 ≤ tail.length := by simpa using long
    by_cases h : 1 ∈ tail
    · have b : Meaning .many (root .many) tail := by
        simp [Meaning,root,Many,h,h0]
      rcases cv tail vp b len with ⟨bad,_⟩|z
      · contradiction
      exact .inr (.inr z)
    · obtain ⟨h2,h3,h5⟩ := special tail rfl h0 h
      have b : Meaning .one (root .one) tail := by
        simp [Meaning,root,h,h0,h2,h3,h5]
      rcases co tail vp b len with ⟨bad,_⟩|z
      · contradiction
      exact .inr (.inl z)
  · exact .inl r
theorem starts (n a b c e : Nat) (sum : a + b + c = n) (ab : b ≤ a)
    (one : 3*a ≤ n) (two : 3*c ≤ n) (eab : e + b = a) :
    3*a = n ∧ 3*b = n ∧ 3*c = n ∧ e = 0 := by omega
theorem two_codes (a b k e f : Nat) (h : 3*a = 3*b)
    (left : k+e = a) (right : k+f = b) (connected : e+f ≠ 0) :
    e ≠ 0 ∧ f ≠ 0 := by omega
end Cover
end

section
namespace Cover
structure Topological (d : List Nat) : Prop where
  earlier : ∀ i (h : i < d.length), d[i] < 2 ^ i
  transitive : ∀ i (hi : i < d.length) j (hj : j < d.length), d[j].testBit i = true →
    ∀ k, d[i].testBit k = true → d[j].testBit k = true
theorem Topological.valid {xs ys : List Nat} (good : Topological (xs ++ ys)) :
    Valid xs ys := by
  induction ys generalizing xs with
  | nil => exact .nil _
  | cons u us ih =>
    have h : xs.length < (xs ++ u::us).length := by simp
    have e : (xs ++ u::us)[xs.length] = u := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    refine Valid.cons ⟨?_,?_⟩ (ih (xs := xs ++ [u]) (by simpa using good))
    · rw [← e]
      exact good.earlier _ h
    · intro i hi hu j hj
      have m : i < (xs ++ u::us).length := Nat.lt_trans hi h
      rw [← e] at hu ⊢
      have jtrue : (xs ++ u::us)[i].testBit j = true := by
        rw [List.getElem_append_left hi]
        exact hj
      refine ⟨?_, good.transitive i m _ h hu j jtrue⟩
      by_cases w : j < i
      · exact w
      · have ht := Nat.lt_of_lt_of_le (good.earlier i m)
          (Nat.pow_le_pow_right (by decide : 2 > 0) (show i ≤ j by omega))
        rw [Nat.testBit_lt_two_pow ht] at jtrue
        contradiction
structure Starts (tail : List Nat) where
  n : Nat
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  k : Nat
  i : Nat
  j : Nat
  all_words : a + b + c = n
  first_swap : e + b = a
  minority12 : 3*a ≤ n
  minority23 : 3*c ≤ n
  left : k+i = b
  right : k+j = c
  second : 2 ∈ tail → e ≠ 0
  after12 : i ≠ 0 → 3 ∈ tail
  after13 : j ≠ 0 → 5 ∈ tail
  joined : e+i+j ≠ 0
def CountInput (d : List Nat) : Prop :=
  ∀ tail, d = [0,0,1] ++ tail → 0 ∉ tail → 1 ∉ tail → Nonempty (Starts tail)
theorem toUnique {d} (counts : CountInput d) : UniqueChild d := by
  intro tail e m h
  obtain ⟨s⟩ := counts tail e m h
  have ab := s.first_swap
  have eq := starts _ _ _ _ _ s.all_words (by omega) s.minority12 s.minority23 ab
  have zero := eq.2.2.2
  have join := s.joined
  obtain ⟨i,j⟩ := two_codes _ _ _ _ _ (eq.2.1.trans eq.2.2.1.symm)
    s.left s.right (by omega)
  exact ⟨fun z => s.second z zero,s.after12 i,s.after13 j⟩
theorem combine {m o v : Plan} (cm : Covers 12 .minima m) (co : Covers 10 .one o)
    (cv : Covers 10 .many v) (d : List Nat) (legal : Topological d)
    (other : 0 ∈ d.drop 1) (long : 13 ≤ d.length) (special : UniqueChild d) :
    Branches m o v d := by
  cases d with
  | nil => simp at long
  | cons i l =>
    have w := legal.earlier 0 (by simp)
    simp at w
    have a : i = 0 := by omega
    subst i
    exact unite cm co cv l (Topological.valid (xs := [0]) legal) other (by simpa using long) special
end Cover
end

section
namespace Cover
def put (p i : Nat) : Nat := p ||| (2 ^ i)
theorem put_bit (p i j : Nat) : (put p i).testBit j =
    (p.testBit j || decide (i = j)) := by
  simp [put,Nat.testBit_or,Nat.testBit_two_pow]
def step (p : Nat) (g : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, c::cs =>
    (if p.testBit i = false ∧ c &&& p = c then g (put p i) else 0)
      + step p g (i+1) cs
def count (d : List Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, p => step p (count d k) 0 d
def invCount (d : List Nat) (i j : Nat) : Nat → Nat → Nat
  | 0, p => if p.testBit i then 0 else if p.testBit j then 1 else 0
  | k+1, p => if p.testBit i then 0 else
      if p.testBit j then count d (k+1) p
      else step p (invCount d i j k) 0 d
def Minority (d : List Nat) : Prop :=
  ∀ i j, i < j → j < d.length →
    3 * invCount d i j d.length 0 ≤ count d d.length 0
def pop (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pop p n + (if p.testBit n then 1 else 0)
theorem pop_same (p q n : Nat) (h : ∀ i, i < n → p.testBit i = q.testBit i) :
    pop p n = pop q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pop, pop, ih (fun i a => h i (by omega)), h n (by omega)]
theorem pop_put (p i n : Nat) : pop (put p i) n ≤ pop p n + 1 := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    rw [pop, pop, put_bit]
    by_cases h : i = n
    · have a : pop (put p i) n = pop p n := pop_same _ _ _ (by
        intro j b
        simp [put_bit,show i ≠ j by omega])
      rw [a]
      simp [h]
    · simp [h]
      omega
theorem all_pop {p n : Nat} (h : ∀ i, i < n → p.testBit i = true) :
    pop p n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pop, h n (by omega), ih (fun i a => h i (by omega))]
    simp
theorem first_hole {p n : Nat} (h : pop p n < n) :
    ∃ i, i < n ∧ p.testBit i = false ∧ ∀ j, j < i → p.testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : ∀ j, j < n → p.testBit j = true
    · refine ⟨n,by omega,?_,e⟩
      cases b : p.testBit n with
      | false => rfl
      | true => simp [pop,b,all_pop e] at h
    · have small : pop p n < n := by
        suffices a : pop p n ≤ n ∧ (pop p n = n → ∀ j, j < n → p.testBit j = true) by
          have b : pop p n ≠ n := fun c => e (a.2 c)
          omega
        clear e h ih
        induction n with
        | zero => simp [pop]
        | succ k y =>
          rw [pop]
          have t : (if p.testBit k then 1 else 0) ≤ (1 : Nat) := by split <;> omega
          refine ⟨by omega,?_⟩
          intro v j hj
          by_cases q : j = k
          · subst j
            cases b : p.testBit k <;> simp [b] at v ⊢
            omega
          exact y.2 (by omega) j (by omega)
      obtain ⟨i,hi,a,b⟩ := ih small
      exact ⟨i,by omega,a,b⟩
theorem enough (p c i : Nat) (h : c < 2 ^ i)
    (b : ∀ j, j < i → p.testBit j = true) : c &&& p = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases a : j < i
  · simp [b j a]
  · have u := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega : i ≤ j))
    simp [Nat.testBit_lt_two_pow u]
theorem step_ge (p : Nat) (g : Nat → Nat) (d : List Nat) (i j : Nat)
    (h : j < d.length) (a : p.testBit (i+j) = false) (b : d[j] &&& p = d[j]) :
    g (put p (i+j)) ≤ step p g i d := by
  induction d generalizing i j with
  | nil => simp at h
  | cons c cs ih =>
    rw [step]
    cases j with
    | zero =>
      simp only [Nat.add_zero] at a ⊢
      simp only [List.getElem_cons_zero] at b
      simp only [a,b,and_self,ite_true]
      omega
    | succ j =>
      have e : i + (j+1) = i+1+j := by omega
      rw [e] at a ⊢
      exact Nat.le_trans (ih (i+1) j (by simpa using h) a b) (Nat.le_add_left _ _)
theorem count_pos {d : List Nat} (t : Topological d) {p k : Nat}
    (h : k + pop p d.length ≤ d.length) : 0 < count d k p := by
  induction k generalizing p with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    obtain ⟨i,hi,off,on⟩ := first_hole (p := p) (n:=d.length) (by omega)
    have lower := step_ge p (count d k) d 0 i hi (by simpa) (enough _ _ i (t.earlier i hi) on)
    rw [Nat.zero_add] at lower
    have a := pop_put p i d.length
    exact Nat.lt_of_lt_of_le (ih (by omega)) lower
end Cover
end

section
namespace Cover
def scan (p : Nat) (g : Nat → List (List Nat)) : Nat → List Nat → List (List Nat)
  | _, [] => []
  | i, c::cs =>
    (if p.testBit i = false ∧ c &&& p = c then (g (put p i)).map (i :: ·) else [])
      ++ scan p g (i+1) cs
def words (d : List Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, p => scan p (words d k) 0 d
def orders (d : List Nat) : List (List Nat) := words d d.length 0
theorem mem_scan {p : Nat} {g : Nat → List (List Nat)} {l : List Nat} {i : Nat}
    {v : List Nat} : v ∈ scan p g i l ↔
      ∃ (j : Nat) (h : j < l.length) (w : List Nat),
        p.testBit (i+j) = false ∧ l[j] &&& p = l[j] ∧
        w ∈ g (put p (i+j)) ∧ v = (i+j)::w := by
  induction l generalizing i with
  | nil => simp [scan]
  | cons c cs ih =>
    rw [scan, List.mem_append, ih]
    constructor
    · rintro (a|⟨j,h,w,b,e,m,f⟩)
      · split at a
        · rename_i h
          obtain ⟨w,m,rfl⟩ := List.mem_map.mp a
          exact ⟨0,by simp,w,h.1,h.2,m,rfl⟩
        · simp at a
      · refine ⟨j+1,by simpa using h,w,?_⟩
        rw [show i+(j+1)=i+1+j by omega]
        exact ⟨b,e,m,f⟩
    · rintro ⟨j,h,w,b,e,m,f⟩
      cases j with
      | zero =>
        left
        change c &&& p = c at e
        rw [Nat.add_zero] at b f m
        rw [if_pos ⟨b,e⟩]
        exact List.mem_map.mpr ⟨w,m,f.symm⟩
      | succ j =>
        right
        rw [show i+(j+1)=i+1+j by omega] at b f m
        exact ⟨j,by simpa using h,w,b,e,m,f⟩
theorem scan_disjoint (p i : Nat) (g : Nat → List (List Nat)) (cs : List Nat)
    (u : List Nat) (a : u ∈ (g (put p i)).map (i :: ·)) (v : List Nat)
    (b : v ∈ scan p g (i+1) cs) : u ≠ v := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨j,_,r,_,_,_,rfl⟩ := mem_scan.mp b
  intro e
  have := (List.cons.inj e).1
  omega
theorem nodup_map_cons (i : Nat) {l : List (List Nat)} (h : l.Nodup) :
    (l.map (i :: ·)).Nodup := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons]
    have w := List.nodup_cons.mp h
    refine ⟨?_,ih w.2⟩
    intro m
    obtain ⟨v,hv,f⟩ := List.mem_map.mp m
    exact w.1 ((List.cons.inj f).2 ▸ hv)
theorem nodup_scan (p i : Nat) (g : Nat → List (List Nat)) (l : List Nat)
    (h : ∀ q, (g q).Nodup) : (scan p g i l).Nodup := by
  induction l generalizing i with
  | nil => simp [scan]
  | cons c cs ih =>
    rw [scan]
    split
    · exact List.nodup_append.mpr ⟨nodup_map_cons _ (h _),ih _,scan_disjoint _ _ _ _⟩
    · exact ih _
theorem nodup_words (d : List Nat) (k p : Nat) : (words d k p).Nodup := by
  induction k generalizing p with
  | zero => simp [words]
  | succ k ih => exact nodup_scan p 0 (words d k) d ih
theorem nodup_orders (d : List Nat) : (orders d).Nodup := nodup_words _ _ _
theorem length_scan (p i : Nat) (g : Nat → List (List Nat)) (l : List Nat) :
    (scan p g i l).length = step p (fun q => (g q).length) i l := by
  induction l generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [scan, List.length_append, step, ih]
    split <;> simp
theorem length_words (d : List Nat) (k p : Nat) :
    (words d k p).length = count d k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [words,length_scan,count]
    simp only [ih]
theorem length_orders (d : List Nat) : (orders d).length = count d d.length 0 :=
  length_words _ _ _
def WordOK (d : List Nat) (p : Nat) (w : List Nat) : Prop :=
  w.Nodup ∧ (∀ i ∈ w, i < d.length ∧ p.testBit i = false) ∧
  ∀ i ∈ w, ∀ h : i < d.length, ∀ j, d[i].testBit j = true →
    p.testBit j = true ∨ w.idxOf j < w.idxOf i
theorem included {c p : Nat} :
    c &&& p = c ↔ ∀ j, c.testBit j = true → p.testBit j = true := by
  constructor
  · intro a j b
    have e := congrArg (fun x : Nat => x.testBit j) a
    simpa [Nat.testBit_and,b] using e
  · intro a
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases h : c.testBit j with
    | false => rfl
    | true => simp [a j h]
theorem legal_cons {d w : List Nat} {p x : Nat} :
    WordOK d p (x::w) ↔
      ∃ h : x < d.length, p.testBit x = false ∧ d[x] &&& p = d[x] ∧ WordOK d (put p x) w := by
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨neq,nd⟩ := List.nodup_cons.mp a
    obtain ⟨h,off⟩ := b x (by simp)
    refine ⟨h,off,included.mpr ?_,nd,?_,?_⟩
    · intro j bj
      simpa using c x (by simp) h j bj
    · intro i hi
      have u := b i (by simp [hi])
      have v : x ≠ i := fun e => neq (e.symm ▸ hi)
      exact ⟨u.1,by simp [put_bit,u.2,v]⟩
    · intro i hi h j bj
      have v : x ≠ i := fun e => neq (e.symm ▸ hi)
      by_cases z : x = j
      · exact .inl (by simp [put_bit,z])
      · simpa [List.idxOf_cons,v,z,put_bit] using c i (by simp [hi]) h j bj
  · rintro ⟨h,off,e,a,b,c⟩
    have neq : x ∉ w := by
      intro hx
      have u := (b x hx).2
      simp [put_bit] at u
    refine ⟨List.nodup_cons.mpr ⟨neq,a⟩,?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|a
      · exact ⟨h,off⟩
      · have u := b i a
        exact ⟨u.1,by have v := u.2; simp [put_bit] at v; exact v.1⟩
    · intro i m hi j bj
      rcases List.mem_cons.mp m with rfl|a
      · exact .inl (included.mp e j bj)
      have v : x ≠ i := fun f => neq (f.symm ▸ a)
      by_cases z : x = j
      · exact .inr (by simp [List.idxOf_cons,z,show j ≠ i by omega])
      simpa [List.idxOf_cons,v,z,put_bit] using c i a hi j bj
theorem mem_words {d v : List Nat} {k p : Nat} :
    v ∈ words d k p ↔ v.length = k ∧ WordOK d p v := by
  induction k generalizing v p with
  | zero =>
    cases v <;> simp [words,WordOK]
  | succ k ih =>
    rw [words,mem_scan]
    simp only [Nat.zero_add]
    constructor
    · rintro ⟨i,h,w,b,e,a,rfl⟩
      have t := ih.mp a
      exact ⟨by simp [t.1],legal_cons.mpr ⟨h,b,e,t.2⟩⟩
    · rintro ⟨l,a⟩
      cases v with
      | nil => simp at l
      | cons i w =>
        obtain ⟨h,b,e,g⟩ := legal_cons.mp a
        exact ⟨i,h,w,b,e,ih.mpr ⟨by simpa using l,g⟩,rfl⟩
theorem perm_of_size {v r : List Nat} (a : v.Nodup) (b : v ⊆ r)
    (c : v.length = r.length) : v.Perm r := by
  induction v generalizing r with
  | nil =>
    have u : r = [] := List.length_eq_zero_iff.mp c.symm
    rw [u]
  | cons i v ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp a
    have m : i ∈ r := b (by simp)
    have s : v ⊆ r.erase i := by
      intro j hj
      have t : j ≠ i := fun e => n (e ▸ hj)
      exact (List.mem_erase_of_ne t).mpr (b (by simp [hj]))
    have l : v.length = (r.erase i).length := by
      rw [List.length_erase_of_mem m,← c]
      simp
    exact (List.Perm.cons i (ih d s l)).trans (List.perm_cons_erase m).symm
def Extension (d w : List Nat) : Prop :=
  w.Perm (List.range d.length) ∧
  ∀ i (h : i < d.length) j, d[i].testBit j = true → w.idxOf j < w.idxOf i
theorem mem_orders {d w : List Nat} : w ∈ orders d ↔ Extension d w := by
  unfold orders
  rw [mem_words]
  constructor
  · rintro ⟨len,nd,ok,pre⟩
    have sub : w ⊆ List.range d.length := fun {i} m => List.mem_range.mpr (ok i m).1
    have perm := perm_of_size nd sub (by simpa using len)
    refine ⟨perm,?_⟩
    intro i hi j h
    have m := perm.symm.subset (List.mem_range.mpr hi)
    simpa using pre i m hi j h
  · rintro ⟨perm,pre⟩
    exact ⟨by simpa using perm.length_eq,perm.symm.nodup List.nodup_range,
      fun i m => ⟨List.mem_range.mp (perm.subset m),Nat.zero_testBit _⟩,
      fun i _ h j b => .inr (pre i h j b)⟩
end Cover
end

section
namespace Insert
open Cover
abbrev Word := List Nat
def carry : Nat → Word → Nat
  | p, [] => p
  | p, i::is => carry (put p i) is
theorem carry_append (p : Nat) (u v : Word) :
    carry p (u ++ v) = carry (carry p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih => exact ih _
theorem bit_carry (p : Nat) (w : Word) (i : Nat) :
    (carry p w).testBit i = true ↔ p.testBit i = true ∨ i ∈ w := by
  induction w generalizing p with
  | nil => simp [carry]
  | cons x w ih =>
    rw [carry, ih, put_bit]
    simp [or_assoc,eq_comm (a:=i) (b:=x)]
theorem word_append (d u v : Word) (p : Nat) :
    WordOK d p (u ++ v) ↔ WordOK d p u ∧ WordOK d (carry p u) v := by
  induction u generalizing p with
  | nil => simp [WordOK,carry]
  | cons x u ih =>
    rw [List.cons_append, legal_cons, legal_cons, carry]
    simp only [ih]
    constructor
    · rintro ⟨h,a,b,c,e⟩
      exact ⟨⟨h,a,b,c⟩,e⟩
    · rintro ⟨⟨h,a,b,c⟩,e⟩
      exact ⟨h,a,b,c,e⟩
theorem word_single (d : Word) (p x : Nat) :
    WordOK d p [x] ↔ ∃ h : x < d.length,
      p.testBit x = false ∧ ∀ j, d[x].testBit j = true → p.testBit j = true := by
  rw [legal_cons]
  simp [included,WordOK]
theorem earlier_bit {d : Word} (t : Topological d) {x : Nat} (h : x < d.length)
    {i : Nat} (b : d[x].testBit i = true) : i < x := by
  by_cases e : i < x
  · exact e
  have a := Nat.lt_of_lt_of_le (t.earlier _ h)
    (Nat.pow_le_pow_right (by decide) (by omega : x ≤ i))
  rw [Nat.testBit_lt_two_pow a] at b
  contradiction
def Named (n : Nat) (w : Word) : Prop := ∀ i ∈ w, i < n
def outside (n : Nat) (w : Word) : Word := w.filter (fun i => decide (n ≤ i))
def inside (n : Nat) (w : Word) : Word := w.filter (fun i => decide (i < n))
def mask (n : Nat) (w : Word) : Nat := carry 0 (inside n w)
@[simp] theorem mem_outside {n i : Nat} {w : Word} :
    i ∈ outside n w ↔ i ∈ w ∧ n ≤ i := by simp [outside]
@[simp] theorem mem_inside {n i : Nat} {w : Word} :
    i ∈ inside n w ↔ i ∈ w ∧ i < n := by simp [inside]
theorem mask_bit {n i : Nat} {w : Word} :
    (mask n w).testBit i = true ↔ i ∈ w ∧ i < n := by
  simp [mask,bit_carry]
theorem mask_small (n : Nat) (w : Word) : mask n w < 2 ^ n := by
  have eq : mask n w % 2 ^ n = mask n w := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases h : i < n
    · simp [h]
    · have off : (mask n w).testBit i ≠ true := fun e => h (mask_bit.mp e).2
      cases b : (mask n w).testBit i <;> simp_all
  rw [← eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem legal_mask {d w : Word} {n : Nat} (t : Topological d) (ok : WordOK d 0 w)
    (hn : n ≤ d.length) : Legal (d.take n) (mask n w) := by
  refine ⟨by simpa [List.length_take,Nat.min_eq_left hn] using mask_small n w,?_⟩
  intro i hi bi j bj
  obtain ⟨m,a⟩ := mask_bit.mp bi
  rw [List.getElem_take] at bj
  have b := earlier_bit t (Nat.lt_of_lt_of_le a hn) bj
  refine ⟨b,mask_bit.mpr ⟨?_,by omega⟩⟩
  have e := ok.2.2 i m _ j bj
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or] at e
  exact List.idxOf_lt_length_iff.mp
    (Nat.lt_of_lt_of_le e List.idxOf_le_length)
@[simp] theorem outside_append (n : Nat) (u v : Word) :
    outside n (u ++ v) = outside n u ++ outside n v := List.filter_append u v
theorem outside_named {n : Nat} {v : Word} (h : Named n v) :
    outside n v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i m
  have b := mem_outside.mp m
  exact Nat.not_lt_of_ge b.2 (h i b.1)
theorem named_of_outside {n : Nat} {v : Word} (h : outside n v = []) :
    Named n v := by
  intro x m
  apply Nat.lt_of_not_ge
  intro a
  have w := (mem_outside (n:=n) (w:=v)).mpr ⟨m,a⟩
  rw [h] at w
  contradiction
theorem inside_named {n : Nat} {v : Word} (h : Named n v) :
    inside n v = v := by
  apply List.filter_eq_self.mpr
  exact fun i hi => decide_eq_true (h i hi)
theorem mask_append {n x : Nat} (u : Word) {v : Word} (e : n ≤ x)
    (nv : Named n v) : mask n (u ++ x::v) = carry (mask n u) v := by
  unfold mask inside
  rw [List.filter_append, carry_append]
  simp [Nat.not_lt.mpr e]
  rw [show v.filter (fun i => decide (i<n)) = v from inside_named nv]
theorem outside_append_named {n x : Nat} (u : Word) {v : Word} (e : n ≤ x)
    (nv : Named n v) : outside n (u ++ x::v) = outside n u ++ [x] := by
  rw [outside_append]
  have z := outside_named nv
  unfold outside at *
  simp [e,z]
end Insert
end

section
namespace Insert
open Cover
theorem outside_big {n i : Nat} {w : Word} (h : n ≤ i) :
    outside n (i::w) = i :: outside n w := by simp [outside,h]
theorem outside_small {n i : Nat} {w : Word} (h : i < n) :
    outside n (i::w) = outside n w := by simp [outside,Nat.not_le.mpr h]
theorem split_last {n x : Nat} {w o : Word} (h : outside n w = o ++ [x]) :
    ∃ u v, w = u ++ x::v ∧ outside n u = o ∧ Named n v := by
  induction w generalizing o with
  | nil => simp [outside] at h
  | cons y w ih =>
    by_cases c : y < n
    · rw [outside_small c] at h
      obtain ⟨u,v,rfl,a,b⟩ := ih h
      exact ⟨y::u,v,rfl,by rw [outside_small c,a],b⟩
    rw [outside_big (Nat.le_of_not_gt c)] at h
    cases o with
    | nil =>
      obtain ⟨rfl,z⟩ := List.cons.inj h
      exact ⟨[],w,rfl,rfl,named_of_outside z⟩
    | cons i o =>
      obtain ⟨rfl,z⟩ := List.cons.inj h
      obtain ⟨u,v,rfl,a,b⟩ := ih z
      exact ⟨y::u,v,rfl,by rw [outside_big (Nat.le_of_not_gt c),a],b⟩
theorem split_inj {n x : Nat} (e : n ≤ x) {u v u' v' : Word}
    (a : Named n v) (b : Named n v') (h : u ++ x::v = u' ++ x::v') :
    u = u' ∧ v = v' := by
  rcases List.append_eq_append_iff.mp h with ⟨z,rfl,w⟩|⟨z,rfl,w⟩
  · cases z with
    | nil => simpa using w
    | cons i z =>
      have c := (List.cons.inj w).2
      have m := a x (by rw [c];simp)
      omega
  · cases z with
    | nil => simpa [eq_comm] using w
    | cons i z =>
      have c := (List.cons.inj w).2
      have m := b x (by rw [c];simp)
      omega
theorem agree_initial {n p q : Nat} {d v : Word} (t : Topological d)
    (b : Named n v) (eq : ∀ i, i < n → p.testBit i = q.testBit i) :
    WordOK d p v ↔ WordOK d q v := by
  simp only [WordOK]
  refine and_congr_right (fun _ => and_congr ?_ ?_)
  · exact forall_congr' (fun i => forall_congr' (fun m => by rw [eq i (b i m)]))
  · exact forall_congr' (fun i => forall_congr' (fun m => forall_congr' (fun hi =>
      forall_congr' (fun j => forall_congr' (fun h => by
        rw [eq j (Nat.lt_trans (earlier_bit t hi h) (b i m))])))))
theorem after_outside {d u v : Word} {n x : Nat} (t : Topological d) (big : n ≤ x)
    (b : Named n v) :
    WordOK d 0 (u ++ x::v) ↔ WordOK d 0 (u ++ [x]) ∧ WordOK d (mask n u) v := by
  rw [show u ++ x::v = (u ++ [x]) ++ v by simp,word_append]
  apply and_congr_right
  intro _
  apply agree_initial t b
  intro i hi
  rw [Bool.eq_iff_iff,bit_carry,mask_bit]
  simp [hi,show i ≠ x by omega]
def Prefix (d : Word) (n : Nat) (o : Word) (q : Nat) (w : Word) : Prop :=
  WordOK d 0 w ∧ outside n w = o ∧ mask n w = q
theorem extend_prefix {d o u v : Word} {n p q x : Nat}
    (t : Topological d) (big : n ≤ x)
    (a : Prefix d n o p u) (b : Named n v) (e : carry p v = q)
    (ok : WordOK d 0 (u ++ [x])) (step : WordOK d p v) :
    Prefix d n (o ++ [x]) q (u ++ x::v) := by
  obtain ⟨_,rfl,rfl⟩ := a
  exact ⟨(after_outside t big b).mpr ⟨ok,step⟩,outside_append_named _ big b,
    (mask_append _ big b).trans e⟩
theorem unextend {d o w : Word} {n q x : Nat} (t : Topological d) (big : n ≤ x)
    (a : Prefix d n (o ++ [x]) q w) :
    ∃ u v, w = u ++ x::v ∧ Prefix d n o (mask n u) u ∧ Named n v ∧
      WordOK d 0 (u ++ [x]) ∧ WordOK d (mask n u) v ∧ carry (mask n u) v = q := by
  obtain ⟨u,v,rfl,f,b⟩ := split_last a.2.1
  obtain ⟨ok,step⟩ := (after_outside t big b).mp a.1
  exact ⟨u,v,rfl,⟨((word_append _ _ _ _).mp ok).1,f,rfl⟩,b,ok,step,
    (mask_append _ big b).symm.trans a.2.2⟩
end Insert
end

section
namespace Insert
open Cover
variable {α β : Type}
theorem flat_eq {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons,h _ (by simp),ih (fun u m => h _ (by simp [m]))]
theorem flat_unique {l : List α} {f : α → List β}
    (nd : l.Nodup)
    (each : ∀ a ∈ l, (f a).Nodup)
    (apart : ∀ a ∈ l, ∀ b ∈ l, ∀ w ∈ f a, w ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨nm,n⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨each _ (by simp),ih n
      (fun x u => each x (by simp [u]))
      (fun x u y v => apart x (by simp [u]) y (by simp [v])),?_⟩
    intro w m v r eq
    obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp r
    subst v
    exact nm ((apart a (by simp) b (by simp [hb]) w m hv).symm ▸ hb)
theorem map_unique {l : List α} {f : α → β}
    (h : l.Nodup) (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih nd (fun x u y v => inj x (by simp [u]) y (by simp [v]))⟩
    intro m
    obtain ⟨x,hx,e⟩ := List.mem_map.mp m
    exact nm ((inj x (by simp [hx]) a (by simp) e) ▸ hx)
theorem subset_length [BEq α] [LawfulBEq α] {l r : List α}
    (h : l.Nodup) (s : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    have mem : a ∈ r := s (by simp)
    have sub : l ⊆ r.erase a := by
      intro b hb
      exact (List.mem_erase_of_ne (show b ≠ a from fun e => nm (e ▸ hb))).mpr
        (s (by simp [hb]))
    have p := ih nd sub
    rw [List.length_erase_of_mem mem] at p
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega
theorem same [BEq α] [LawfulBEq α] {l r : List α}
    (a : l.Nodup) (b : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have e : r = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x w => by have := (h x).mpr w;contradiction)
    rw [e]
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp a
    have m : i ∈ r := (h i).mp (by simp)
    have h' (x : α) : x ∈ l ↔ x ∈ r.erase i := by
      by_cases w : x = i
      · subst x
        exact iff_of_false u b.not_mem_erase
      rw [List.mem_erase_of_ne w,← h]
      simp [w]
    exact (List.Perm.cons i (ih v (b.erase _) h')).trans (List.perm_cons_erase m).symm
def pieces (d : Word) (n p : Nat) : List Word :=
  (List.range (n+1)).flatMap (fun k => words d k p)
def blocks (d : Word) (n p q : Nat) : List Word :=
  (pieces (d.take n) n p).filter (fun w => w.all (fun i => decide (i < n)) && decide (carry p w = q))
def Block (d : Word) (n p q : Nat) (w : Word) :=
  Named n w ∧ WordOK d p w ∧ carry p w = q
theorem nodup_blocks (d : Word) (n p q : Nat) : (blocks d n p q).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  apply flat_unique List.nodup_range (fun _ _ => nodup_words _ _ _)
  intro k a j b w m f
  exact (mem_words.mp m).1.symm.trans (mem_words.mp f).1
theorem named_ok {d w : Word} {n p : Nat} (a : Named n w) :
    WordOK (d.take n) p w ↔ WordOK d p w := by
  induction w generalizing p with
  | nil => simp [WordOK]
  | cons i w ih =>
    have u := a i (by simp)
    have v : Named n w := fun j m => a j (by simp [m])
    rw [legal_cons,legal_cons]
    constructor
    · rintro ⟨h,off,e,l⟩
      rw [List.getElem_take] at e
      exact ⟨_,off,e,(ih v).mp l⟩
    · rintro ⟨h,off,e,l⟩
      exact ⟨by rw [List.length_take];omega,off,by rw [List.getElem_take]; exact e,(ih v).mpr l⟩
theorem mem_blocks {d w : Word} {n p q : Nat} : w ∈ blocks d n p q ↔ Block d n p q w := by
  simp only [blocks, pieces, List.mem_filter, List.mem_flatMap, List.mem_range, mem_words,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,_,_,ok⟩,b,e⟩
    exact ⟨b,(named_ok b).mp ok,e⟩
  · rintro ⟨b,ok,e⟩
    have l := subset_length (r:=List.range n) ok.1
      (fun {i} m => List.mem_range.mpr (b i m))
    rw [List.length_range] at l
    exact ⟨⟨_,Nat.lt_succ_iff.mpr l,rfl,(named_ok b).mpr ok⟩,b,e⟩
theorem block_same {d w : Word} {n p : Nat} (h : Block d n p p w) : w = [] := by
  cases w with
  | nil => rfl
  | cons i is =>
    have b := h.2.1.2.1 i (by simp)
    have m := (bit_carry p (i::is) i).mpr (.inr (by simp))
    rw [h.2.2,b.2] at m
    contradiction
end Insert
end

section
namespace Tercio
def ch : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | x+1, r+1 => ch x (r+1) + ch x r
@[simp] theorem ch_zero (x : Nat) : ch x 0 = 1 := by cases x <;> rfl
@[simp] theorem zero_ch_succ (r : Nat) : ch 0 (r+1) = 0 := by rfl
theorem pascal (x r : Nat) :
    ch (x+1) (r+1) = ch x (r+1) + ch x r := by rfl
theorem ch_nonneg (x r : Nat) : 0 ≤ ch x r := by
  induction x generalizing r with
  | zero => cases r <;> simp
  | succ x ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [pascal]
      exact Int.add_nonneg (ih _) (ih _)
theorem ch_large {x r : Nat} (h : x < r) : ch x r = 0 := by
  induction x generalizing r with
  | zero => cases r with
    | zero => omega
    | succ => rfl
  | succ x ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [pascal, ih (r:=r+1) (by omega), ih (r:=r) (by omega), Int.add_zero]
theorem ch_mul (x r : Nat) :
    ((r:Int)+1) * ch x (r+1) = ((x:Int) - r) * ch x r := by
  induction x generalizing r with
  | zero =>
    cases r <;> simp
  | succ x ih =>
    cases r with
    | zero =>
      rw [pascal, ch_zero, ch_zero]
      have h := ih 0
      simp only [ch_zero, Int.natCast_zero] at h ⊢
      simp only [Int.natCast_succ]
      grind
    | succ r =>
      have h := ih (r+1)
      have k := ih r
      rw [pascal, pascal]
      simp only [Int.natCast_succ] at *
      grind
theorem absorb (x r : Nat) (k : Int) :
    2*k*((r:Int)+1) * ch x (r+1) ≤
      ((r:Int)+1)*((r:Int)+2) * ch x (r+2) + k*(k+1)*ch x r := by
  have h := ch_mul x r
  have l := ch_mul x (r+1)
  simp only [Int.natCast_succ] at l
  let t : Int := (x:Int) - ((r:Int)+1) - k
  have a : 0 ≤ t * (t+1) := by
    by_cases b : 0 ≤ t
    · exact Int.mul_nonneg b (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have f := Int.mul_nonneg a (ch_nonneg x r)
  have e : ((r:Int)+1)*((r:Int)+2) * ch x (r+2) + k*(k+1)*ch x r -
           2*k*((r:Int)+1) * ch x (r+1) = t*(t+1)*ch x r := by
    dsimp [t]
    grind
  omega
theorem payment (x r : Nat) (k a b d : Int)
    (hk : 0 < k) (hd : 0 ≤ d)
    (ha : d*(k+1) ≤ 2*((r:Int)+1)*a)
    (hb : d*((r:Int)+2) ≤ 2*k*b) :
    d * ch x (r+1) ≤ a * ch x r + b * ch x (r+2) := by
  have p := Int.mul_le_mul_of_nonneg_left (absorb x r k) hd
  have q := Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (show 0 ≤ k by omega) (ch_nonneg x r))
  have s := Int.mul_le_mul_of_nonneg_right hb
    (Int.mul_nonneg (show 0 ≤ (r:Int)+1 by omega) (ch_nonneg x (r+2)))
  have P : 0 < 2*k*((r:Int)+1) :=
    Int.mul_pos (Int.mul_pos (by decide) hk) (by omega)
  have H : 2*k*((r:Int)+1) * (d * ch x (r+1)) ≤
           2*k*((r:Int)+1) * (a * ch x r + b * ch x (r+2)) := by
    grind
  exact Int.le_of_mul_le_mul_left H P
def rangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => rangeSum n f + f n
theorem rangeSum_succ (n : Nat) (f : Nat → Int) :
    rangeSum (n+1) f = rangeSum n f + f n := rfl
theorem rangeSum_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeSum, rangeSum, ih (fun i a => h i (by omega)), h n (by omega)]
theorem rangeSum_add (f g : Nat → Int) (n : Nat) :
    rangeSum n (fun i => f i + g i) = rangeSum n f + rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rangeSum, ih]
    omega
theorem rangeSum_move (f : Nat → Int) (n : Nat) :
    rangeSum (n+1) f = f 0 + rangeSum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    rw [rangeSum, ih, rangeSum_succ n (fun i => f (i+1))]
    omega
theorem rangeSum_zero (f : Nat → Int) (n : Nat) (hz : ∀ i, i < n → f i = 0) :
    rangeSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeSum, ih (fun j a => hz j (by omega)), hz n (by omega), Int.add_zero]
def transform (n x : Nat) (f : Nat → Int) :=
  rangeSum (n+1) (fun i => ch x i * f i)
theorem transform_zero (n : Nat) (f : Nat → Int) : transform n 0 f = f 0 := by
  unfold transform
  rw [rangeSum_move, rangeSum_zero _ n (by intro i _; simp)]
  simp
theorem transform_succ (n x : Nat) (f : Nat → Int) (h : f (n+1) = 0) :
    transform n (x+1) f = transform n x f + transform n x (fun i => f (i+1)) := by
  unfold transform
  rw [rangeSum_move, rangeSum_move (fun i => ch x i * f i)]
  simp only [pascal, ch_zero, Int.one_mul, Int.add_mul]
  rw [rangeSum_add, rangeSum_succ n (fun i => ch x i * f (i+1))]
  rw [h]
  simp only [Int.mul_zero, Int.add_zero, Int.add_assoc]
end Tercio
end

section
namespace Tercio
inductive BPoly (K : Type) where
  | lit (c : Int)
  | plus (p q : BPoly K)
  | mark (k : K) (r : Nat) (p : BPoly K)
namespace BPoly
variable {K : Type}
def eval (z : K → Nat) : BPoly K → Int
  | lit a => a
  | plus p q => eval z p + eval z q
  | mark k r p => ch (z k) r * eval z p
def foldPoly : Nat → (Nat → BPoly K) → BPoly K
  | 0, _ => lit 0
  | n+1, f => plus (foldPoly n f) (f n)
theorem eval_foldPoly (z : K → Nat) (n : Nat) (f : Nat → BPoly K) :
    eval z (foldPoly n f) = rangeSum n (fun i => eval z (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [foldPoly, eval, rangeSum, ih]
variable [DecidableEq K]
def axis (k : K) (b : Bool) (z : K → Nat) (j : K) : Nat :=
  if j = k then (if b then z j + 1 else 0) else z j
def step (k : K) (b : Bool) : BPoly K → BPoly K
  | lit a => lit a
  | plus p q => plus (step k b p) (step k b q)
  | mark _ 0 p => step k b p
  | mark j (r+1) p =>
    let q := step k b p
    if j = k then (if b then plus (mark j (r+1) q) (mark j r q) else lit 0)
    else mark j (r+1) q
theorem eval_step (k : K) (b : Bool) (p : BPoly K) (z : K → Nat) :
    eval z (step k b p) = eval (axis k b z) p := by
  induction p with
  | lit => rfl
  | plus p q hp hq => simp only [step, eval, hp, hq]
  | mark j r p hp =>
    cases r with
    | zero => simp [step, eval, hp]
    | succ r =>
      by_cases h : j = k
      · subst j
        cases b <;> simp [step, eval, hp, axis, pascal, Int.add_mul]
      · simp [step, eval, hp, axis, h]
theorem axis_onto (k : K) (z : K → Nat) : ∃ b y, z = axis k b y := by
  cases h : z k with
  | zero =>
    refine ⟨false, z, ?_⟩
    funext j
    by_cases hj : j = k <;> simp [axis, hj, h]
  | succ n =>
    refine ⟨true, fun j => z j - (if j = k then 1 else 0), ?_⟩
    funext j
    by_cases hj : j = k <;> simp [axis, hj, h]
inductive Move : BPoly K → BPoly K → Prop where
  | refl (p) : Move p p
  | symm {p q} (h : Move p q) : Move q p
  | trans {p q r} (h : Move p q) (i : Move q r) : Move p r
  | add {p q r s} (h : Move p q) (i : Move r s) : Move (plus p r) (plus q s)
  | mul (k r) {p q} (h : Move p q) : Move (mark k r p) (mark k r q)
  | commute (p q) : Move (plus p q) (plus q p)
  | assoc (p q r) : Move (plus (plus p q) r) (plus p (plus q r))
  | join (a b) : Move (plus (lit a) (lit b)) (lit (a+b))
  | zero (p) : Move (plus p (lit 0)) p
  | remove (k r) : Move (mark k r (lit 0)) (lit 0)
  | unit (k p) : Move (mark k 0 p) p
  | swap (k r j s p) : Move (mark k r (mark j s p)) (mark j s (mark k r p))
  | distrib (k r p q) : Move (mark k r (plus p q)) (plus (mark k r p) (mark k r q))
omit [DecidableEq K] in
theorem Move.sound {p q : BPoly K} (h : Move p q) (z : K → Nat) :
    eval z p = eval z q := by
  induction h <;> (try simp only [eval, ch_zero]) <;> grind
inductive Lower : ((K → Nat) → Prop) → BPoly K → Int → Prop where
  | lit {g t a} (h : t ≤ a) : Lower g (lit a) t
  | plus {g p q t u} (h : Lower g p t) (i : Lower g q u) :
      Lower g (plus p q) (t+u)
  | mark {g p} (k r) (h : Lower g p 0) : Lower g (mark k r p) 0
  | move {g p q t} (h : Move p q) (i : Lower g q t) : Lower g p t
  | pay {g} (j : K) (r : Nat) (k a b d : Int)
      (hk : 0 < k) (hd : 0 ≤ d)
      (ha : d*(k+1) ≤ 2*((r:Int)+1)*a)
      (hb : d*((r:Int)+2) ≤ 2*k*b) :
      Lower g (plus (mark j r (lit a))
        (plus (mark j (r+1) (lit (-d))) (mark j (r+2) (lit b)))) 0
  | vacuous {g p t} (a : ∀ z, ¬g z) : Lower g p t
  | forcedZero {g p} (j r) (a : ∀ z, g z → z j = 0) :
      Lower g (mark j (r+1) p) 0
  | split {g p t} (k : K)
      (s : ∀ b : Bool, Lower (fun z => g (axis k b z)) (step k b p) t) :
      Lower g p t
theorem Lower.sound {g : (K → Nat) → Prop} {p : BPoly K} {t : Int}
    (h : Lower g p t) (z : K → Nat) (hz : g z) : t ≤ eval z p := by
  induction h generalizing z with
  | lit h => exact h
  | plus _ _ hp hq => exact Int.add_le_add (hp _ hz) (hq _ hz)
  | mark j r _ hp => exact Int.mul_nonneg (ch_nonneg _ _) (hp z hz)
  | move h _ ih => rw [h.sound z]; exact ih z hz
  | pay j r k a b d hk hd ha hb =>
    have h := payment (z j) r k a b d hk hd ha hb
    simp only [eval]
    grind
  | vacuous a => exact False.elim (a z hz)
  | forcedZero j r a => simp [eval, a z hz]
  | split k _ ih =>
    obtain ⟨b, y, e⟩ := axis_onto k z
    subst z
    have H := ih b y hz
    rw [eval_step] at H
    exact H
end BPoly
end Tercio
end

section
namespace Tercio
variable {K S : Type}
def total : List S → (S → Int) → Int
  | [], _ => 0
  | j::js, f => f j + total js f
theorem total_add (s : List S) (f g : S → Int) :
    total s (fun j => f j + g j) = total s f + total s g := by
  induction s with
  | nil => simp [total]
  | cons j js ih => simp only [total, ih]; omega
theorem total_mul (s : List S) (c : Int) (f : S → Int) :
    total s (fun j => c * f j) = c * total s f := by
  induction s with
  | nil => simp [total]
  | cons j js ih => simp only [total, ih, Int.mul_add]
theorem total_congr (s : List S) {f g : S → Int}
    (h : ∀ j, f j = g j) : total s f = total s g := by rw [funext h]
theorem total_zero (s : List S) {f : S → Int} (h : ∀ j, f j = 0) : total s f = 0 := by
  induction s with
  | nil => rfl
  | cons j js ih => simp only [total, h, ih, Int.add_zero]
theorem total_nonneg (s : List S) {f : S → Int} (h : ∀ j, 0 ≤ f j) :
    0 ≤ total s f := by
  induction s with
  | nil => exact Int.le_refl _
  | cons j js ih => exact Int.add_nonneg (h j) ih
structure Vec (S : Type) where
  u : S → Int
  v : S → Int
theorem Vec.ext {x y : Vec S} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; congr
def Vec.add (x y : Vec S) : Vec S := ⟨fun j => x.u j + y.u j, fun j => x.v j + y.v j⟩
def Vec.zero : Vec S := ⟨fun _ => 0, fun _ => 0⟩
theorem Vec.zero_add (x : Vec S) : Vec.add .zero x = x := by
  apply Vec.ext <;> funext j <;> simp [add, zero]
structure Table (K S : Type) where
  states : List S
  top : S
  n : Nat
  rank : S → Nat
  active : K → S → Bool
  up : S → S → Bool
  e : S → S → Int
  cost : S → S → Int
  rate : S → Int
  top_active : ∀ k, active k top = true
  height : ∀ j, rank j ≤ n
  rise : ∀ j h, up j h = true → rank j < rank h
  gate : ∀ k j, active k j = true → 0 < rank j
namespace Table
variable (A : Table K S)
def E (k : K) (x : Vec S) : Vec S :=
  ⟨fun j => if A.active k j then x.u j else 0,
   fun j => if A.active k j then x.v j else 0⟩
def diag (k : K) (x : Vec S) (h : S) : Int :=
  if A.active k h then A.rate h * x.u h else 0
def count (k : K) (x : Vec S) (h j : S) : Int :=
  if A.active k j && A.up j h then A.e j h * x.u j else 0
def score (k : K) (x : Vec S) (h j : S) : Int :=
  if A.active k j && A.up j h then
    A.e j h * (x.v j + A.rate j * x.u j) + A.cost j h * x.u j
  else 0
def N (k : K) (x : Vec S) : Vec S :=
  ⟨fun h => total A.states (A.count k x h),
   fun h => A.diag k x h + total A.states (A.score k x h)⟩
def T (k : K) (x : Vec S) : Vec S := Vec.add (A.E k x) (A.N k x)
def run : List K → Vec S → Int
  | [], x => x.v A.top
  | k::ks, x => run ks (A.T k x)
def Later (k l : K) : Prop := ∀ j, A.active l j = true → A.active k j = true
theorem later_refl (k : K) : A.Later k k := fun _ h => h
theorem E_add (k : K) (x y : Vec S) :
    A.E k (x.add y) = (A.E k x).add (A.E k y) := by
  apply Vec.ext <;> funext j <;> cases b : A.active k j <;> simp [E, Vec.add, b]
theorem N_add (k : K) (x y : Vec S) :
    A.N k (x.add y) = (A.N k x).add (A.N k y) := by
  apply Vec.ext
  · funext h
    change total A.states (A.count k (x.add y) h) =
      total A.states (A.count k x h) + total A.states (A.count k y h)
    rw [← total_add]
    apply total_congr
    intro j
    simp only [count, Vec.add]
    split <;> grind
  · funext h
    have d : A.diag k (x.add y) h = A.diag k x h + A.diag k y h := by
      cases b : A.active k h <;> simp [diag, Vec.add, b, Int.mul_add]
    have s : total A.states (A.score k (x.add y) h) =
        total A.states (A.score k x h) + total A.states (A.score k y h) := by
      rw [← total_add]
      apply total_congr
      intro j
      simp only [score, Vec.add]
      split <;> grind
    simp only [Vec.add, N] at d s ⊢
    omega
theorem T_add (k : K) (x y : Vec S) :
    A.T k (x.add y) = (A.T k x).add (A.T k y) := by
  unfold T
  rw [A.E_add, A.N_add]
  apply Vec.ext <;> funext j <;> simp only [Vec.add] <;> omega
theorem run_add (ks : List K) (x y : Vec S) :
    A.run ks (x.add y) = A.run ks x + A.run ks y := by
  induction ks generalizing x y with
  | nil => rfl
  | cons k ks ih => simp only [run, T_add, ih]
theorem run_zero (ks : List K) : A.run ks .zero = 0 := by
  have h := A.run_add ks .zero .zero
  rw [Vec.zero_add] at h
  omega
theorem T_proj (k l : K) (hkl : A.Later k l) (x : Vec S) :
    A.T l (A.E k x) = A.T l x := by
  have ue (j : S) (a : A.active l j = true) : (A.E k x).u j = x.u j := by
    simp [E, hkl j a]
  have ve (j : S) (a : A.active l j = true) : (A.E k x).v j = x.v j := by
    simp [E, hkl j a]
  have e : A.E l (A.E k x) = A.E l x := by
    apply Vec.ext <;> funext j <;> cases b : A.active l j <;> simp [E, b] <;> simp [hkl j b]
  have n : A.N l (A.E k x) = A.N l x := by
    apply Vec.ext
    · funext h
      apply total_congr
      intro j
      cases b : A.active l j <;> simp [count, b, ue]
    · funext h
      have d : A.diag l (A.E k x) h = A.diag l x h := by
        cases b : A.active l h <;> simp [diag, b, ue]
      simp only [N, d]
      congr 1
      apply total_congr
      intro j
      cases b : A.active l j <;> simp [score, b, ue, ve]
  simp only [T, e, n]
theorem run_proj (k : K) (ks : List K) (x : Vec S)
    (h : ∀ l ∈ ks, A.Later k l) : A.run ks (A.E k x) = A.run ks x := by
  cases ks with
  | nil => simp [run, E, A.top_active]
  | cons l ls => rw [run, A.T_proj k l (h l (by simp)), run]
theorem run_cons (k : K) (ks : List K) (x : Vec S)
    (h : ∀ l ∈ ks, A.Later k l) :
    A.run (k::ks) x = A.run ks x + A.run ks (A.N k x) := by
  rw [run, T, A.run_add, A.run_proj k ks x h]
end Table
end Tercio
end

section
namespace Tercio
variable {K S : Type}
def expand (z : K → Nat) : List K → List K
  | [] => []
  | k::ks => List.replicate (z k) k ++ expand z ks
theorem mem_expand {z : K → Nat} {ks : List K} {j : K}
    (h : j ∈ expand z ks) : j ∈ ks := by
  induction ks with
  | nil => simp [expand] at h
  | cons k ks ih =>
    rw [expand, List.mem_append] at h
    cases h with
    | inl a => exact List.mem_cons.mpr (.inl (List.mem_replicate.mp a).2)
    | inr a => exact List.mem_cons.mpr (.inr (ih a))
namespace Table
variable (A : Table K S)
def Thin (t : Nat) (x : Vec S) : Prop :=
  (∀ j, A.rank j < t → x.v j = 0) ∧ (∀ j, 0 < t → A.rank j ≤ t → x.u j = 0)
theorem thin_init (x : Vec S) : A.Thin 0 x := by
  constructor <;> intros <;> omega
theorem thin_step (k : K) {t : Nat} {x : Vec S} (p : A.Thin t x) :
    A.Thin (t+1) (A.N k x) := by
  have vanish (j : S) (a : A.active k j = true) (b : A.rank j ≤ t) : x.u j = 0 :=
    p.2 j (Nat.lt_of_lt_of_le (A.gate k j a) b) b
  constructor
  · intro h small
    have d : A.diag k x h = 0 := by
      unfold diag
      split
      · next a => rw [vanish h a (by omega), Int.mul_zero]
      · rfl
    simp only [N, d, Int.zero_add]
    apply total_zero
    intro j
    simp only [score, Bool.and_eq_true]
    split
    · next a =>
        have r := A.rise j h a.2
        rw [vanish j a.1 (by omega), p.1 j (by omega)]
        simp
    · rfl
  · intro h _ small
    apply total_zero
    intro j
    simp only [count, Bool.and_eq_true]
    split
    · next a =>
        have r := A.rise j h a.2
        rw [vanish j a.1 (by omega), Int.mul_zero]
    · rfl
theorem thin_zero {t : Nat} {x : Vec S} (p : A.Thin t x) (h : A.n < t) :
    x = Vec.zero := by
  apply Vec.ext
  · funext j
    exact p.2 j (by omega) (Nat.le_trans (A.height j) (Nat.le_of_lt h))
  · funext j
    exact p.1 j (Nat.lt_of_le_of_lt (A.height j) h)
def prod : List K → Vec S → Vec S
  | [], x => x
  | k::ks, x => prod ks (A.N k x)
theorem thin_prod (ks : List K) {t : Nat} {x : Vec S} (p : A.Thin t x) :
    A.Thin (t + ks.length) (A.prod ks x) := by
  induction ks generalizing x t with
  | nil => exact p
  | cons k ks ih =>
    have h := ih (A.thin_step k p)
    rw [prod, List.length_cons, show t + (ks.length + 1) = t + 1 + ks.length by omega]
    exact h
theorem degree_bound (ks : List K) (x : Vec S) (h : A.n < ks.length) :
    A.prod ks x = Vec.zero := by
  apply A.thin_zero (A.thin_prod ks (A.thin_init x))
  omega
def powerN (k : K) (r : Nat) (x : Vec S) : Vec S :=
  A.prod (List.replicate r k) x
theorem power_zero (k : K) (x : Vec S) : A.powerN k 0 x = x := rfl
theorem power_succ (k : K) (r : Nat) (x : Vec S) :
    A.powerN k (r+1) x = A.powerN k r (A.N k x) := by
  simp only [powerN, List.replicate_succ, prod]
theorem power_vanish (k : K) (x : Vec S) : A.powerN k (A.n+1) x = .zero := by
  apply A.degree_bound
  simp
theorem block (k : K) (z : Nat) (ks : List K) (x : Vec S)
    (h : ∀ l ∈ ks, A.Later k l) :
    A.run (List.replicate z k ++ ks) x =
      transform A.n z (fun i => A.run ks (A.powerN k i x)) := by
  induction z generalizing x with
  | zero => rw [transform_zero]; rfl
  | succ z ih =>
    have ok : ∀ l ∈ List.replicate z k ++ ks, A.Later k l := by
      intro l a
      cases List.mem_append.mp a with
      | inl b =>
        rw [(List.mem_replicate.mp b).2]
        exact A.later_refl k
      | inr b => exact h l b
    rw [List.replicate_succ, List.cons_append, A.run_cons k _ x ok, ih, ih]
    rw [transform_succ _ _ _ (by rw [A.power_vanish, A.run_zero])]
    simp only [power_succ]
open BPoly
def build : List K → Vec S → BPoly K
  | [], x => lit (x.v A.top)
  | k::ks, x => foldPoly (A.n+1) (fun i => mark k i (build ks (A.powerN k i x)))
theorem eval_build (ks : List K) (h : ks.Pairwise A.Later) (x : Vec S) (z : K → Nat) :
    eval z (A.build ks x) = A.run (expand z ks) x := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    have p := List.pairwise_cons.mp h
    rw [expand, A.block k _ _ _ (fun l a => p.1 l (mem_expand a))]
    rw [build, eval_foldPoly, transform]
    apply rangeSum_congr
    intro i _
    rw [eval, ih p.2]
theorem certificate [DecidableEq K] (ks : List K) (h : ks.Pairwise A.Later) (x : Vec S)
    {g : (K → Nat) → Prop} {t : Int} (proof : Lower g (A.build ks x) t)
    (z : K → Nat) (hg : g z) : t ≤ A.run (expand z ks) x := by
  rw [← A.eval_build ks h]
  exact proof.sound z hg
end Table
end Tercio
end

section
namespace Tercio.Table
variable {K S : Type} {A : Table K S}
structure Potential (A : Table K S) where
  L : S → Int
  top_zero : L A.top = 0
  pos_e : ∀ j h, A.up j h = true → 0 ≤ A.e j h
  pos_rate : ∀ k j, A.active k j = true → 0 ≤ A.rate j
  local_bound : ∀ k j h, A.active k j = true → A.up j h = true →
    0 ≤ A.e j h * (A.rate j + L h - L j) + A.cost j h
namespace Potential
variable (D : Potential A)
def Safe (x : Vec S) (j : S) : Prop := 0 ≤ x.u j ∧ 0 ≤ x.v j + D.L j * x.u j
def Ready (k : K) (x : Vec S) : Prop := ∀ j, A.active k j = true → D.Safe x j
def All (x : Vec S) : Prop := ∀ j, D.Safe x j
theorem at_top {x : Vec S} (p : D.All x) : 0 ≤ x.v A.top := by
  have h := (p A.top).2
  simpa only [D.top_zero, Int.zero_mul, Int.add_zero] using h
theorem safe_add {x y : Vec S} {j : S} (hx : D.Safe x j) (hy : D.Safe y j) :
    D.Safe (x.add y) j := by
  refine ⟨Int.add_nonneg hx.1 hy.1, ?_⟩
  have h := Int.add_nonneg hx.2 hy.2
  simp only [Vec.add, Int.mul_add]
  omega
theorem safe_part {k : K} {x : Vec S} (p : D.Ready k x) (h j : S) :
    0 ≤ A.count k x h j ∧ 0 ≤ A.score k x h j + D.L h * A.count k x h j := by
  simp only [count, score, Bool.and_eq_true]
  split
  · next a =>
      have s := p j a.1
      have e := D.pos_e j h a.2
      have c := Int.mul_nonneg (D.local_bound k j h a.1 a.2) s.1
      have b := Int.mul_nonneg e s.2
      refine ⟨Int.mul_nonneg e s.1, ?_⟩
      grind
  · simp
theorem safe_N {k : K} {x : Vec S} (p : D.Ready k x) : D.All (A.N k x) := by
  intro h
  constructor
  · exact total_nonneg A.states (fun j => (D.safe_part p h j).1)
  · have d : 0 ≤ A.diag k x h := by
      unfold diag
      split
      · next a => exact Int.mul_nonneg (D.pos_rate k h a) (p h a).1
      · exact Int.le_refl _
    simp only [N, Int.add_assoc, ← total_mul, ← total_add]
    exact Int.add_nonneg d (total_nonneg A.states (fun j => (D.safe_part p h j).2))
theorem safe_E {k : K} {x : Vec S} (p : D.Ready k x) : D.All (A.E k x) := by
  intro j
  cases b : A.active k j with
  | false => simp [Safe, E, b]
  | true => simpa [Safe, E, b] using p j b
theorem safe_T {k : K} {x : Vec S} (p : D.Ready k x) : D.All (A.T k x) :=
  fun j => D.safe_add (D.safe_E p j) (D.safe_N p j)
theorem safe_prod {x : Vec S} (p : D.All x) (ks : List K) : D.All (A.prod ks x) := by
  induction ks generalizing x with
  | nil => exact p
  | cons k ks ih => exact ih (D.safe_N (fun j _ => p j))
theorem prune {k : K} {x : Vec S} (p : D.Ready k x) (ks : List K) :
    0 ≤ (A.prod (k::ks) x).v A.top := D.at_top (D.safe_prod (D.safe_N p) ks)
theorem safe_run {x : Vec S} (p : D.All x) (ks : List K) : 0 ≤ A.run ks x := by
  induction ks generalizing x with
  | nil => exact D.at_top p
  | cons k ks ih => exact ih (D.safe_T (fun j _ => p j))
end Potential
open BPoly
inductive Sparse (A : Table K S) : List K → Vec S → BPoly K → Prop where
  | last (x) : Sparse A [] x (lit (x.v A.top))
  | drop {x} (h : 0 ≤ x.v A.top) : Sparse A [] x (lit 0)
  | prune (D : Potential A) {ks x} (p : D.All x) : Sparse A ks x (lit 0)
  | high {ks} : Sparse A ks .zero (lit 0)
  | layer {k ks x} (f : Nat → BPoly K)
      (cert : ∀ i, i ≤ A.n → Sparse A ks (A.powerN k i x) (f i)) :
      Sparse A (k::ks) x (foldPoly (A.n+1) (fun i => mark k i (f i)))
  | move {p q ks x} (s : Sparse A ks x p) (e : Move p q) : Sparse A ks x q
theorem rangeSum_mono {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    rangeSum n f ≤ rangeSum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih (fun i a => h i (by omega))) (h n (by omega))
theorem Sparse.sound {ks : List K} {x : Vec S} {p : BPoly K} (s : Sparse A ks x p)
    (h : ks.Pairwise A.Later) (z : K → Nat) :
    eval z p ≤ A.run (expand z ks) x := by
  induction s with
  | last => exact Int.le_refl _
  | drop a => exact a
  | prune D safe => exact D.safe_run safe _
  | high => rw [A.run_zero]; exact Int.le_refl _
  | move _ e ih => rw [← e.sound]; exact ih h
  | @layer k ks x f _ ih =>
    have w := List.pairwise_cons.mp h
    rw [expand, A.block k _ _ _ (fun l a => w.1 l (mem_expand a))]
    rw [eval_foldPoly, transform]
    apply rangeSum_mono
    intro i hi
    exact Int.mul_le_mul_of_nonneg_left (ih i (by omega) w.2) (ch_nonneg _ _)
theorem sparse_positive [DecidableEq K] {ks : List K} {x : Vec S} {p : BPoly K}
    {g : (K → Nat) → Prop} (h : ks.Pairwise A.Later) (s : Sparse A ks x p)
    (c : Lower g p 1) (z : K → Nat) (hg : g z) :
    0 < A.run (expand z ks) x :=
  Int.lt_of_lt_of_le (by decide : (0:Int) < 1)
    (Int.le_trans (c.sound z hg) (s.sound h z))
end Tercio.Table
end

section
namespace Tercio.Table
variable {K S : Type} {A : Table K S}
theorem floor_bound {e b rate j h : Int} (he : 0 < e)
    (bound : j ≤ rate + (b / e + h)) : 0 ≤ e * (rate + h - j) + b := by
  have a := (Int.le_ediv_iff_mul_le he).mp (show j - rate - h ≤ b / e by omega)
  grind
def fromFloor (A : Table K S) (L : S → Int)
    (ht : L A.top = 0)
    (he : ∀ j h, A.up j h = true → 0 < A.e j h)
    (hr : ∀ k j, A.active k j = true → 0 ≤ A.rate j)
    (b : ∀ k j h, A.active k j = true → A.up j h = true →
      L j ≤ A.rate j + (A.cost j h / A.e j h + L h)) : Potential A :=
  ⟨L, ht, fun j h a => Int.le_of_lt (he j h a), hr,
   fun k j h a u => floor_bound (he j h u) (b k j h a u)⟩
structure Terminal (A : Table K S) : Prop where
  full : A.rank A.top = A.n
  free : A.rate A.top = 0
theorem Terminal.last (e : A.Terminal) (h : S) : A.up A.top h = false := by
  cases a : A.up A.top h with
  | false => rfl
  | true =>
    have u := A.rise A.top h a
    have v := A.height h
    rw [e.full] at u
    omega
theorem Terminal.full_step (e : A.Terminal) (k : K)
    (f : ∀ j, A.active k j = true → j = A.top) (x : Vec S) :
    (A.T k x).v A.top = x.v A.top := by
  have h : total A.states (A.score k x A.top) = 0 := by
    apply total_zero
    intro j
    cases b : A.active k j with
    | false => simp [score, b]
    | true => rw [f j b]; simp [score, e.last]
  simp [T, Vec.add, E, N, diag, e.free, A.top_active, h]
theorem Terminal.suffix (e : A.Terminal) (ks tail : List K)
    (f : ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) (x : Vec S) :
    A.run (ks ++ tail) x = A.run ks x := by
  induction ks generalizing x with
  | cons k ks ih =>
    rw [List.cons_append, run, ih, run]
  | nil =>
    simp only [List.nil_append, run]
    induction tail generalizing x with
    | nil => rfl
    | cons l ls ih =>
      rw [run, ih (fun k a => f k (by simp [a]))]
      exact e.full_step l (f l (by simp)) x
namespace Potential
variable (D : Potential A)
include D
theorem counts {k : K} {x : Vec S} (p : ∀ j, 0 ≤ x.u j) :
    ∀ h, 0 ≤ (A.N k x).u h := by
  intro h
  apply total_nonneg
  intro j
  simp only [count, Bool.and_eq_true]
  split
  · next a => exact Int.mul_nonneg (D.pos_e j h a.2) (p j)
  · exact Int.le_refl _
theorem counts_prod (ks : List K) {x : Vec S} (p : ∀ j, 0 ≤ x.u j) :
    ∀ h, 0 ≤ (A.prod ks x).u h := by
  induction ks generalizing x with
  | nil => exact p
  | cons k ks ih => exact ih (D.counts p)
theorem safe_skip (e : A.Terminal) {k : K} {x : Vec S} (u : ∀ j, 0 ≤ x.u j)
    (p : ∀ j, A.active k j = true → j ≠ A.top → 0 ≤ x.v j + D.L j * x.u j) :
    D.All (A.N k x) := by
  intro h
  refine ⟨D.counts u h, ?_⟩
  have d : 0 ≤ A.diag k x h := by
    unfold diag
    split
    · next a => exact Int.mul_nonneg (D.pos_rate k h a) (u h)
    · exact Int.le_refl _
  simp only [N, Int.add_assoc, ← total_mul, ← total_add]
  apply Int.add_nonneg d
  apply total_nonneg
  intro j
  by_cases q : j = A.top
  · subst j
    simp [score, count, e.last]
  cases a : A.active k j with
  | false => simp [score, count, a]
  | true =>
    have s := p j a q
    simp only [score, count, a, Bool.true_and]
    split
    · next w =>
        have c := Int.mul_nonneg (D.local_bound k j h a w) (u j)
        have b := Int.mul_nonneg (D.pos_e j h w) s
        grind
    · simp
theorem prune_skip (e : A.Terminal) {k : K} {x : Vec S} (u : ∀ j, 0 ≤ x.u j)
    (p : ∀ j, A.active k j = true → j ≠ A.top → 0 ≤ x.v j + D.L j * x.u j)
    (ks : List K) : 0 ≤ (A.prod (k::ks) x).v A.top :=
  D.at_top (D.safe_prod (D.safe_skip e u p) ks)
end Potential
end Tercio.Table
end

section
namespace Tercio
variable {K S : Type}
theorem mem_expand_pos {z : K → Nat} {ks : List K} {j : K}
    (h : j ∈ expand z ks) : z j ≠ 0 := by
  induction ks with
  | nil => simp [expand] at h
  | cons k ks ih =>
    rw [expand, List.mem_append] at h
    cases h with
    | inl a =>
      obtain ⟨p, e⟩ := List.mem_replicate.mp a
      rw [e]
      exact p
    | inr a => exact ih a
namespace Table
variable {A : Table K S}
structure Masks (A : Table K S) where
  ok : K → K → Bool
  ordered : ∀ k j, ok k j = true → A.Later k j
namespace Masks
variable (M : Masks A)
def Chain (ks : List K) (z : K → Nat) : Prop :=
  ks.Pairwise (fun i j => z i ≠ 0 → z j ≠ 0 → M.ok i j = true)
def Holds (allow : K → Bool) (ks : List K) (z : K → Nat) : Prop :=
  ∀ j ∈ ks, z j ≠ 0 → allow j = true
def narrow (allow : K → Bool) (k : K) (i : Nat) (j : K) : Bool :=
  if i = 0 then allow j else allow j && M.ok k j
open BPoly
inductive Tree (M : Masks A) : (K → Bool) → List K → Vec S → BPoly K → Prop where
  | last {a x} : Tree M a [] x (lit (x.v A.top))
  | drop {a x} (ok : 0 ≤ x.v A.top) : Tree M a [] x (lit 0)
  | prune (D : Potential A) {a ks x} (p : D.All x) : Tree M a ks x (lit 0)
  | high {a ks} : Tree M a ks .zero (lit 0)
  | skip {a k ks x p} (blocked : a k = false) (s : Tree M a ks x p) :
      Tree M a (k::ks) x p
  | layer {a k ks x} (f : Nat → BPoly K)
      (cert : ∀ i, i ≤ A.n → Tree M (M.narrow a k i) ks (A.powerN k i x) (f i)) :
      Tree M a (k::ks) x (foldPoly (A.n+1) (fun i => mark k i (f i)))
  | move {a p q ks x} (s : Tree M a ks x p) (e : Move p q) : Tree M a ks x q
variable {M}
theorem Tree.sound {ks : List K} {x : Vec S} {p : BPoly K} {a : K → Bool}
    (s : Tree M a ks x p) (z : K → Nat) (h : M.Chain ks z) (u : Holds a ks z) :
    eval z p ≤ A.run (expand z ks) x := by
  induction s with
  | last => exact Int.le_refl _
  | drop w => exact w
  | prune D safe => exact D.safe_run safe _
  | high => rw [A.run_zero]; exact Int.le_refl _
  | move _ e ih => rw [← e.sound]; exact ih h u
  | @skip a k ks x p b _ ih =>
    have zero : z k = 0 := by
      by_cases w : z k = 0
      · exact w
      · have c := u k (by simp) w
        simp [c] at b
    rw [expand, zero, List.replicate_zero, List.nil_append]
    exact ih (List.pairwise_cons.mp h).2 (fun j t => u j (by simp [t]))
  | @layer a k ks x f _ ih =>
    have w := List.pairwise_cons.mp h
    have hu : Holds a ks z := fun j t => u j (by simp [t])
    rw [expand, eval_foldPoly]
    by_cases b : z k = 0
    · change transform A.n (z k) (fun i => eval z (f i)) ≤ _
      rw [b, transform_zero, List.replicate_zero, List.nil_append]
      exact ih 0 (Nat.zero_le _) w.2 (by simpa [Holds, narrow] using hu)
    · rw [A.block k _ _ _ (fun j t =>
        M.ordered k j (w.1 j (mem_expand t) b (mem_expand_pos t))), transform]
      apply rangeSum_mono
      intro i hi
      have left : Holds (M.narrow a k i) ks z := by
        intro j t v
        simp [narrow, hu j t v, w.1 j t b v]
      exact Int.mul_le_mul_of_nonneg_left (ih i (by omega) w.2 left) (ch_nonneg _ _)
theorem frontier_positive [DecidableEq K] {ks : List K} {x : Vec S} {p : BPoly K}
    (s : Tree M (fun _ => true) ks x p)
    (c : Lower (M.Chain ks) p 1) (z : K → Nat) (h : M.Chain ks z) :
    0 < A.run (expand z ks) x := by
  have b := s.sound z h (fun _ _ _ => rfl)
  have a := c.sound z h
  omega
theorem exterior_positive [DecidableEq K] {ks : List K} {x : Vec S} {p : BPoly K}
    (s : Tree M (fun _ => true) ks x p)
    (c : Lower (M.Chain ks) p 1) (z : K → Nat) (h : M.Chain ks z)
    (e : A.Terminal) (tail : List K)
    (f : ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) :
    0 < A.run (expand z ks ++ tail) x := by
  rw [e.suffix _ _ f]
  exact frontier_positive s c z h
end Masks
end Table
end Tercio
end

section
namespace Tercio
variable {K S Z : Type}
def size (xs : List Int) : Int := xs.length
def mass (xs : List Int) : Int := total xs id
@[simp] theorem size_nil : size [] = 0 := rfl
@[simp] theorem size_cons (x : Int) (xs : List Int) :
    size (x::xs) = size xs + 1 := by simp [size]
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (x : Int) (xs : List Int) :
    mass (x::xs) = x + mass xs := rfl
theorem size_append (xs ys : List Int) : size (xs ++ ys) = size xs + size ys := by
  simp [size]
theorem mass_append (xs ys : List Int) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, mass_cons, ih, Int.add_assoc]
def charge (c : Int) (xs : List Int) : List Int := xs.map (fun x => x+c)
theorem size_charge (c : Int) (xs : List Int) : size (charge c xs) = size xs := by
  simp [size, charge]
theorem mass_charge (c : Int) (xs : List Int) : mass (charge c xs) = mass xs + c * size xs := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    change mass ((x+c) :: charge c xs) = _
    rw [mass_cons, mass_cons, size_cons, ih]
    grind
def joinCost (c : Int) (xs ys : List Int) : List Int :=
  xs.flatMap (fun x => charge (x+c) ys)
theorem size_joinCost (c : Int) (xs ys : List Int) :
    size (joinCost c xs ys) = size ys * size xs := by
  induction xs with
  | nil => simp [joinCost]
  | cons x xs ih =>
    change size (charge (x+c) ys ++ joinCost c xs ys) = _
    rw [size_append, size_charge, size_cons, ih]
    grind
theorem mass_joinCost (c : Int) (xs ys : List Int) :
    mass (joinCost c xs ys) =
      size ys * (mass xs + c * size xs) + mass ys * size xs := by
  induction xs with
  | nil => simp [joinCost]
  | cons x xs ih =>
    change mass (charge (x+c) ys ++ joinCost c xs ys) = _
    rw [mass_append, mass_charge, mass_cons, size_cons, ih]
    grind
theorem size_flat (zs : List Z) (f : Z → List Int) :
    size (zs.flatMap f) = total zs (fun j => size (f j)) := by
  induction zs with
  | nil => rfl
  | cons j zs ih => rw [List.flatMap_cons, size_append, ih, total]
theorem mass_flat (zs : List Z) (f : Z → List Int) :
    mass (zs.flatMap f) = total zs (fun j => mass (f j)) := by
  induction zs with
  | nil => rfl
  | cons j zs ih => rw [List.flatMap_cons, mass_append, ih, total]
def collect (xs : S → List Int) : Vec S :=
  ⟨fun j => size (xs j), fun j => mass (xs j)⟩
namespace Table
variable {A : Table K S}
structure Blocks (A : Table K S) where
  choices : S → S → List Int
  length_ok : ∀ j h, A.up j h = true → size (choices j h) = A.e j h
  cost_ok : ∀ j h, A.up j h = true → mass (choices j h) = A.cost j h
namespace Blocks
variable (B : Blocks A)
def strict (k : K) (xs : S → List Int) (h j : S) : List Int :=
  if A.active k j && A.up j h then joinCost (A.rate j) (xs j) (B.choices j h) else []
def step (k : K) (xs : S → List Int) (h : S) : List Int :=
  (if A.active k h then charge (A.rate h) (xs h) else []) ++
  A.states.flatMap (B.strict k xs h)
def histories : List K → (S → List Int) → List Int
  | [], xs => xs A.top
  | k::ks, xs => histories ks (B.step k xs)
theorem strict_count (k : K) (xs : S → List Int) (h j : S) :
    size (B.strict k xs h j) = A.count k (collect xs) h j := by
  simp only [strict, count, Bool.and_eq_true]
  split
  · next a => rw [size_joinCost, B.length_ok j h a.2]; rfl
  · rfl
theorem strict_mass (k : K) (xs : S → List Int) (h j : S) :
    mass (B.strict k xs h j) = A.score k (collect xs) h j := by
  simp only [strict, score, Bool.and_eq_true]
  split
  · next a => rw [mass_joinCost, B.length_ok j h a.2, B.cost_ok j h a.2]; rfl
  · rfl
theorem collect_step (k : K) (xs : S → List Int) :
    collect (B.step k xs) = A.T k (collect xs) := by
  apply Vec.ext
  · funext h
    change size (B.step k xs h) = _
    rw [step, size_append, size_flat]
    simp only [B.strict_count]
    cases a : A.active k h <;> simp [T, E, N, Vec.add, a, size_charge, collect]
  · funext h
    change mass (B.step k xs h) = _
    rw [step, mass_append, mass_flat]
    simp only [B.strict_mass]
    cases a : A.active k h <;> simp [T, E, N, diag, Vec.add, a, mass_charge, collect, Int.add_assoc]
theorem mass_histories (ks : List K) (xs : S → List Int) :
    mass (B.histories ks xs) = A.run ks (collect xs) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih => rw [histories, ih, B.collect_step, run]
variable {M : Masks A}
open BPoly
theorem conditional [DecidableEq K] {ks : List K} {p : BPoly K} (xs : S → List Int)
    (s : Masks.Tree M (fun _ => true) ks (collect xs) p)
    (c : Lower (M.Chain ks) p 1) (z : K → Nat) (h : M.Chain ks z)
    (e : A.Terminal) (tail : List K)
    (f : ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) :
    0 < mass (B.histories (expand z ks ++ tail) xs) := by
  rw [mass_histories]
  exact Masks.exterior_positive s c z h e tail f
end Blocks
end Table
end Tercio
end

section
namespace Tercio
variable {K S Z W I : Type}
theorem mass_perm {xs ys : List Int} (p : xs.Perm ys) : mass xs = mass ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [mass_cons, ih]
  | swap => simp only [mass_cons]; omega
  | trans _ _ h g => exact h.trans g
theorem mass_map (l : List W) (f : W → Int) : mass (l.map f) = total l f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, mass_cons, ih, total]
theorem total_ge (l : List W) (f : W → Int) (h : ∀ x ∈ l, 1 ≤ f x) :
    (l.length : Int) ≤ total l f := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    have a := h x (by simp)
    have b := ih (fun y p => h y (by simp [p]))
    simp only [total, List.length_cons, Int.natCast_succ]
    omega
theorem total_le (l : List W) {f g : W → Int} (h : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih => exact Int.add_le_add (h x (by simp)) (ih (fun y p => h y (by simp [p])))
theorem interchange (l : List W) (r : List I) (f : I → W → Int) :
    total l (fun x => total r (fun i => f i x)) = total r (fun i => total l (f i)) := by
  induction r with
  | nil =>
    apply total_zero
    intro x
    rfl
  | cons i r ih =>
    simp only [total, total_add, ih]
theorem weighted_upper (l : List W) (r : List I) (f : I → W → Int)
    (weights : I → Int) (score : W → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (h : ∀ i ∈ r, total l (f i) ≤ 0)
    (rounding : ∀ x ∈ l, score x ≤ total r (fun i => weights i * f i x)) :
    total l score ≤ 0 := by
  have a := total_le l rounding
  rw [interchange l r (fun i x => weights i * f i x)] at a
  simp only [total_mul] at a
  apply Int.le_trans a
  suffices q : total r (fun i => weights i * total l (f i)) ≤
      total r (fun _ => 0) by
    rw [total_zero r (f := fun _ => 0) (fun _ => rfl)] at q
    exact q
  exact total_le r (fun i b => Int.mul_nonpos_of_nonneg_of_nonpos (hw i b) (h i b))
namespace Table
variable {A : Table K S} {M : Masks A}
open BPoly
structure Row (M : Masks A) [DecidableEq K] where
  blocks : Blocks A
  start : S → List Int
  types : List K
  poly : BPoly K
  terminal : Terminal A
  tree : Masks.Tree M (fun _ => true) types (collect start) poly
  sign : Lower (M.Chain types) poly 1
namespace Row
variable [DecidableEq K] (R : Row M)
def Allowed (w : List K) : Prop :=
  ∃ z tail, M.Chain R.types z ∧ (∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top) ∧
    w = expand z R.types ++ tail
theorem positive {w : List K} (h : R.Allowed w) :
    0 < mass (R.blocks.histories w R.start) := by
  obtain ⟨z, tail, a, b, e⟩ := h
  subst w
  exact R.blocks.conditional R.start R.tree R.sign z a R.terminal tail b
theorem global_lower (orders : List Z) (words : Z → List K)
    (l : List W) (score : W → Int)
    (valid : ∀ o ∈ orders, R.Allowed (words o))
    (grouped : (l.map score).Perm
      (orders.flatMap (fun o => R.blocks.histories (words o) R.start))) :
    (orders.length : Int) ≤ total l score := by
  rw [← mass_map, mass_perm grouped, mass_flat]
  apply total_ge
  intro o h
  exact R.positive (valid o h)
theorem contradict (orders : List Z) (words : Z → List K)
    (l : List W) (score : W → Int) (nonempty : orders ≠ [])
    (valid : ∀ o ∈ orders, R.Allowed (words o))
    (grouped : (l.map score).Perm
      (orders.flatMap (fun o => R.blocks.histories (words o) R.start)))
    (r : List I) (f : I → W → Int) (weights : I → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (h : ∀ i ∈ r, total l (f i) ≤ 0)
    (rounding : ∀ x ∈ l, score x ≤ total r (fun i => weights i * f i x)) :
    False := by
  have lo := R.global_lower orders words l score valid grouped
  have hi := weighted_upper l r f weights score hw h rounding
  have len : 0 < orders.length := List.length_pos_iff.mpr nonempty
  omega
end Row
end Table
end Tercio
end

section
namespace Insert
open Cover
open Tercio
variable {K S : Type}
def InMask (p q : Nat) : Prop := ∀ i, p.testBit i = true → q.testBit i = true
def Requirement (d : Word) (n : Nat) (o : Word) (r : Nat) : Prop :=
  ∀ i, r.testBit i = true ↔ i < n ∧ ∃ x ∈ o, ∃ h : x < d.length, d[x].testBit i = true
structure Model (d : Word) (n : Nat) (A : Table K S) where
  ord : Topological d
  le : n ≤ d.length
  state : S → Nat
  req : K → Nat
  unique : ∀ j h, state j = state h → j = h
  complete : ∀ p, Legal (d.take n) p → (∃ k, InMask (req k) p) → ∃ j, state j = p
  nodup : A.states.Nodup
  all : ∀ j, j ∈ A.states
  top : ∀ i, (state A.top).testBit i = true ↔ i < n
  enabled : ∀ k j, A.active k j = true ↔ InMask (req k) (state j)
  move : ∀ j h, A.up j h = true ↔ j ≠ h ∧ InMask (state j) (state h)
def Next (d : Word) (n : Nat) (o : Word) (x : Nat) : Prop :=
  n ≤ x ∧ x ∉ o ∧ ∃ h : x < d.length, ∀ i, n ≤ i → d[x].testBit i = true → i ∈ o
def Has (d : Word) (n : Nat) (o : Word) : Prop :=
  ∃ w, WordOK d 0 w ∧ outside n w = o
theorem earlier_mem {d u : Word} (ok : WordOK d 0 u) {x : Nat} (m : x ∈ u)
    (h : x < d.length) {i : Nat} (b : d[x].testBit i = true) : i ∈ u := by
  have v := ok.2.2 x m h i b
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or] at v
  exact List.idxOf_lt_length_iff.mp (Nat.lt_of_lt_of_le v List.idxOf_le_length)
theorem prev_has {d o : Word} {n x : Nat} (w : Has d n (o ++ [x])) :
    Has d n o ∧ Next d n o x := by
  obtain ⟨v,a,e⟩ := w
  have big : n ≤ x := (mem_outside.mp (show x ∈ outside n v by rw [e];simp)).2
  obtain ⟨u,b,rfl,f,_⟩ := split_last e
  have p := (word_append _ _ _ _).mp a
  obtain ⟨h,off,bit,_⟩ := legal_cons.mp p.2
  refine ⟨⟨u,p.1,f⟩,big,?_,h,?_⟩
  · intro m
    rw [← f] at m
    have r := (bit_carry 0 u x).mpr (.inr (mem_outside.mp m).1)
    rw [off] at r
    contradiction
  · intro i hi bi
    have m := (bit_carry _ u i).mp (included.mp bit i bi)
    rw [← f]
    exact mem_outside.mpr ⟨m.resolve_left (by simp),hi⟩
namespace Model
variable {d u o : Word} {n x : Nat} {A : Table K S} (B : Model d n A)
theorem append_mask {k : K} (next : Next d n o x)
    (r : Requirement d n (o ++ [x]) (B.req k)) (a : Prefix d n o (mask n u) u) :
    WordOK d 0 (u ++ [x]) ↔ InMask (B.req k) (mask n u) := by
  obtain ⟨big,miss,h,seen⟩ := next
  obtain ⟨ok,out,_⟩ := a
  constructor
  · intro g i bi
    obtain ⟨hi,y,hy,b,c⟩ := (r i).mp bi
    have ym : y ∈ u ++ [x] := by
      rcases List.mem_append.mp hy with m|m
      · rw [← out] at m
        exact List.mem_append.mpr (.inl (mem_outside.mp m).1)
      · exact List.mem_append.mpr (.inr m)
    have z := earlier_mem g ym b c
    exact mask_bit.mpr ⟨by simpa [show i ≠ x by omega] using z,hi⟩
  · intro valid
    rw [word_append,word_single]
    refine ⟨ok,h,?_,?_⟩
    · cases z : (carry 0 u).testBit x with
      | false => rfl
      | true =>
        have m := (bit_carry 0 u x).mp z
        apply False.elim
        apply miss
        rw [← out]
        exact mem_outside.mpr ⟨m.resolve_left (by simp),big⟩
    · intro i bi
      apply (bit_carry _ _ _).mpr
      right
      by_cases small : i < n
      · have z := (r i).mpr ⟨small,x,by simp,h,bi⟩
        exact (mask_bit.mp (valid i z)).1
      · have m := seen i (by omega) bi
        rw [← out] at m
        exact (mem_outside.mp m).1
theorem append_iff {k : K} {j : S} (next : Next d n o x)
    (r : Requirement d n (o ++ [x]) (B.req k)) (a : Prefix d n o (B.state j) u) :
    WordOK d 0 (u ++ [x]) ↔ A.active k j = true := by
  rw [B.enabled,← a.2.2]
  exact B.append_mask next r ⟨a.1,a.2.1,rfl⟩
theorem moved {j h : S} {v : Word} (b : Block d n (B.state j) (B.state h) v)
    (e : j ≠ h) : A.up j h = true := by
  refine (B.move _ _).mpr ⟨e,?_⟩
  intro i hi
  rw [← b.2.2]
  exact (bit_carry _ _ _).mpr (.inl hi)
theorem state_exists {w : Word} (a : WordOK d 0 w)
    {k : K} (f : InMask (B.req k) (mask n w)) : ∃ j, B.state j = mask n w :=
  B.complete _ (legal_mask B.ord a B.le) ⟨k,f⟩
end Model
end Insert
end

section
namespace Insert
open Cover
open Tercio
variable {K S : Type} {d o : Word} {n x : Nat} {A : Table K S}
def splice (x : Nat) (us vs : List Word) : List Word :=
  us.flatMap (fun u => vs.map (fun v => u ++ x::v))
theorem mem_splice {us vs : List Word} {w : Word} :
    w ∈ splice x us vs ↔ ∃ u ∈ us, ∃ v ∈ vs, w = u ++ x::v := by
  simp [splice,eq_comm]
theorem nodup_splice {us vs : List Word} (big : n ≤ x)
    (a : us.Nodup) (b : vs.Nodup) (c : ∀ v ∈ vs, Named n v) :
    (splice x us vs).Nodup := by
  apply flat_unique a
  · intro u _
    apply map_unique b
    intro v _ w _ f
    simpa using f
  · intro u _ u' _ v h h'
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨s,t,e⟩ := List.mem_map.mp h'
    exact (split_inj big (c r m) (c s t) e.symm).1
namespace Model
variable (B : Model d n A)
def initial (h : S) : List Word := blocks d n 0 (B.state h)
def Pack (o : Word) (g : S → List Word) : Prop :=
  ∀ h, (g h).Nodup ∧ ∀ w, w ∈ g h ↔ Prefix d n o (B.state h) w
theorem packed : B.Pack [] B.initial := by
  intro h
  refine ⟨nodup_blocks _ _ _ _,?_⟩
  intro w
  rw [initial,mem_blocks]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨b,outside_named a,by rw [mask,inside_named a,c]⟩
  · rintro ⟨a,b,c⟩
    have e := named_of_outside b
    rw [mask,inside_named e] at c
    exact ⟨e,a,c⟩
def waiting (A : Table K S) (x : Nat) (k : K) (g : S → List Word) (h : S) : List Word :=
  if A.active k h then (g h).map (fun u => u ++ [x]) else []
def more (x : Nat) (k : K) (g : S → List Word) (h j : S) : List Word :=
  if A.active k j && A.up j h then splice x (g j) (blocks d n (B.state j) (B.state h)) else []
def advance (x : Nat) (k : K) (g : S → List Word) (h : S) : List Word :=
  waiting A x k g h ++ A.states.flatMap (B.more x k g h)
variable {j h : S} {k : K} {g : S → List Word} {w : Word}
theorem mem_wait : w ∈ waiting A x k g h ↔ A.active k h = true ∧
    ∃ u ∈ g h, w = u ++ [x] := by
  cases b : A.active k h <;> simp [waiting,b,eq_comm]
theorem mem_more : w ∈ B.more x k g h j ↔ A.active k j = true ∧ A.up j h = true ∧
    ∃ u ∈ g j, ∃ v, Block d n (B.state j) (B.state h) v ∧ w = u ++ x::v := by
  simp only [more,Bool.and_eq_true]
  split
  · next a => simp [mem_splice,mem_blocks,a.1,a.2]
  · next a => simp;grind
theorem same_source (big : n ≤ x) (ok : B.Pack o g)
    {i : S} {u u' v v' : Word} (m : u ∈ g j) (p : u' ∈ g i)
    (t : Named n v) (r : Named n v') (e : u ++ x::v = u' ++ x::v') : j = i := by
  have a := ((ok j).2 _ |>.mp m).2.2
  have b := ((ok i).2 _ |>.mp p).2.2
  rw [(split_inj big t r e).1] at a
  exact B.unique _ _ (a.symm.trans b)
theorem nodup_advance (big : n ≤ x) (ok : B.Pack o g) (k : K) (h : S) :
    (B.advance x k g h).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · unfold waiting
    split
    · exact map_unique (ok h).1 (by intro u _ v _ e;simpa using e)
    · simp
  · apply flat_unique B.nodup
    · intro j _
      unfold more
      split
      · exact nodup_splice big (ok j).1 (nodup_blocks _ _ _ _)
          (fun _ m => (mem_blocks.mp m).1)
      · simp
    · intro j _ i _ w p q
      obtain ⟨_,_,u,m,v,b,a⟩ := B.mem_more.mp p
      obtain ⟨_,_,u',m',v',b',a'⟩ := B.mem_more.mp q
      exact B.same_source big ok m m' b.1 b'.1 (a.symm.trans a')
  · intro w p w' q e
    subst w'
    obtain ⟨_,u,m,a⟩ := mem_wait.mp p
    obtain ⟨j,_,z⟩ := List.mem_flatMap.mp q
    obtain ⟨_,up,u',m',v',b',a'⟩ := B.mem_more.mp z
    have empty : Named n [] := by simp [Named]
    exact ((B.move _ _).mp up).1 (B.same_source big ok m' m b'.1 empty (a'.symm.trans a))
theorem pack_advance (now : Next d n o x) (r : Requirement d n (o ++ [x]) (B.req k))
    (ok : B.Pack o g) : B.Pack (o ++ [x]) (B.advance x k g) := by
  intro h
  refine ⟨B.nodup_advance now.1 ok k h,?_⟩
  intro w
  rw [advance,List.mem_append,List.mem_flatMap,mem_wait]
  constructor
  · rintro (⟨a,u,m,rfl⟩|⟨j,_,t⟩)
    · have p := ((ok h).2 u).mp m
      exact extend_prefix (v:=[]) B.ord now.1 p (by simp [Named]) rfl
        ((B.append_iff now r p).mpr a) (by simp [WordOK])
    · obtain ⟨a,_,u,m,v,b,rfl⟩ := B.mem_more.mp t
      have p := ((ok j).2 u).mp m
      exact extend_prefix B.ord now.1 p b.1 b.2.2 ((B.append_iff now r p).mpr a) b.2.1
  · intro a
    obtain ⟨u,v,rfl,p,b,f,l,e⟩ := unextend B.ord now.1 a
    obtain ⟨j,wj⟩ := B.state_exists p.1 ((B.append_mask now r p).mp f)
    rw [← wj] at p l e
    have uok := ((ok j).2 _).mpr p
    have active := (B.append_iff now r p).mp f
    have block : Block d n (B.state j) (B.state h) v := ⟨b,l,e⟩
    by_cases c : j = h
    · subst j
      rw [block_same block]
      exact .inl ⟨active,u,uok,rfl⟩
    · exact .inr ⟨j,B.all j,B.mem_more.mpr
        ⟨active,B.moved block c,u,uok,v,block,rfl⟩⟩
end Model
end Insert
end

section
namespace Insert
open Tercio
open Cover
variable {K S : Type} {d o : Word} {n x : Nat} {A : Table K S}
structure Tariff where
  rate : Nat → Int
  edge : Nat → Nat → Int
  mark : Nat → Int
  fixed : Int
namespace Tariff
variable (F : Tariff)
def fees (n : Nat) (p : Nat) : Word → Int
  | [] => 0
  | i::is =>
    if i < n then F.rate p + F.edge p i + fees n (put p i) is
    else F.rate p + fees n p is
def bill (n : Nat) (w : Word) : Int :=
  F.fixed + F.fees n 0 w + F.mark (carry 0 (w.takeWhile (fun i => decide (i < n))))
theorem fees_append (n p : Nat) (u v : Word) :
    F.fees n p (u ++ v) = F.fees n p u + F.fees n (carry p (inside n u)) v := by
  induction u generalizing p with
  | nil => simp [fees,inside,carry]
  | cons i u ih =>
    by_cases h : i < n
    · simp [fees,h,inside,carry,Int.add_assoc,ih]
    simp [fees,h,inside,Int.add_assoc,ih]
theorem mark_app (n : Nat) (u : Word) {x : Nat} (v : Word) (e : n ≤ x) :
    (u ++ x::v).takeWhile (fun i => decide (i < n)) =
      u.takeWhile (fun i => decide (i < n)) := by
  induction u with
  | nil => simp [Nat.not_lt.mpr e]
  | cons i u ih =>
    rw [List.cons_append,List.takeWhile_cons,List.takeWhile_cons]
    simp [ih]
theorem bill_app (u : Word) {x : Nat} (v : Word) (big : n ≤ x) :
    F.bill n (u ++ x::v) =
      F.fees n (mask n u) v + (F.bill n u + F.rate (mask n u)) := by
  unfold bill
  rw [mark_app n u v big,F.fees_append,fees,if_neg (Nat.not_lt.mpr big)]
  unfold mask
  omega
end Tariff
namespace Model
variable (B : Model d n A)
def beginScores (F : Tariff) (h : S) : List Int := (B.initial h).map (F.bill n)
def costs (F : Tariff) (j h : S) : List Int :=
  (blocks d n (B.state j) (B.state h)).map (F.fees n (B.state j))
structure Agrees (F : Tariff) : Prop where
  rate : ∀ j, A.rate j = F.rate (B.state j)
  count : ∀ j h, A.up j h = true → size (B.costs F j h) = A.e j h
  cost : ∀ j h, A.up j h = true → mass (B.costs F j h) = A.cost j h
variable (F : Tariff)
def asBlocks (a : B.Agrees F) : Table.Blocks A :=
  ⟨B.costs F, a.count, a.cost⟩
theorem scores_splice (a : B.Agrees F) {g : S → List Word} (p : B.Pack o g) (big : n ≤ x)
    (j h : S) :
    (splice x (g j) (blocks d n (B.state j) (B.state h))).map (F.bill n) =
    joinCost (A.rate j) ((g j).map (F.bill n)) (B.costs F j h) := by
  rw [splice,List.map_flatMap,joinCost,List.flatMap_map]
  apply flat_eq
  intro u m
  rw [charge,costs,List.map_map,List.map_map]
  have z := ((p j).2 u |>.mp m).2.2
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply,F.bill_app u _ big,z,a.rate]
theorem scores_step (a : B.Agrees F) {g : S → List Word} (p : B.Pack o g) (big : n ≤ x)
    (k : K) :
    (fun h => (B.advance x k g h).map (F.bill n)) =
    (B.asBlocks F a).step k (fun h => (g h).map (F.bill n)) := by
  funext h
  rw [advance,List.map_append,List.map_flatMap,Table.Blocks.step]
  congr 1
  · rw [waiting]
    split
    · rw [charge, List.map_map, List.map_map]
      apply List.map_congr_left
      intro u m
      have z := ((p h).2 u |>.mp m).2.2
      simp only [Function.comp_apply]
      rw [F.bill_app u [] big,z,a.rate,Tariff.fees]
      simp
    · rfl
  · apply flat_eq
    intro j _
    rw [more,Table.Blocks.strict]
    split
    · exact B.scores_splice F a p big j h
    · rfl
end Model
end Insert
end

section
namespace Insert
open Tercio
open Cover
variable {K S : Type} {d o : Word} {n x : Nat} {A : Table K S}
def Fibre (d : Word) (n : Nat) (o : Word) : List Word :=
  (orders d).filter (fun w => decide (outside n w = o))
theorem mem_fibre {w : Word} :
    w ∈ Fibre d n o ↔ w ∈ orders d ∧ outside n w = o := by
  simp [Fibre]
theorem nd_fibre (d : Word) (n : Nat) (o : Word) : (Fibre d n o).Nodup :=
  List.Nodup.sublist List.filter_sublist (nodup_orders d)
theorem orders_ok {w : Word} (h : w ∈ orders d) : WordOK d 0 w :=
  (mem_words.mp h).2
def Exterior (d : Word) (n : Nat) (o : Word) : Prop :=
  ∃ w, w ∈ orders d ∧ outside n w = o
theorem Exterior.has (a : Exterior d n o) : Has d n o := by
  obtain ⟨w,h,e⟩ := a
  exact ⟨w,orders_ok h,e⟩
theorem every_index {w : Word} (m : w ∈ orders d) {i : Nat} (hi : i < d.length) : i ∈ w :=
  (mem_orders.mp m).1.symm.subset (List.mem_range.mpr hi)
namespace Model
variable (B : Model d n A)
theorem fibre_iff (e : Exterior d n o) (w : Word) :
    w ∈ Fibre d n o ↔ Prefix d n o (B.state A.top) w := by
  rw [mem_fibre]
  constructor
  · rintro ⟨h,a⟩
    refine ⟨orders_ok h,a,?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff,mask_bit,B.top]
    exact ⟨And.right,fun b => ⟨every_index h (Nat.lt_of_lt_of_le b B.le),b⟩⟩
  · rintro ⟨ok,a,b⟩
    refine ⟨mem_words.mpr ⟨?_,ok⟩,a⟩
    have l := subset_length (r:=List.range d.length) ok.1
      (fun {i} m => List.mem_range.mpr (ok.2.1 i m).1)
    have sub : List.range d.length ⊆ w := by
      intro i hi
      by_cases named : i < n
      · have u := (B.top i).mpr named
        rw [← b] at u
        exact (mask_bit.mp u).1
      obtain ⟨v,t,z⟩ := e
      have m : i ∈ outside n v := mem_outside.mpr
        ⟨every_index t (List.mem_range.mp hi),by omega⟩
      rw [z,← a] at m
      exact (mem_outside.mp m).1
    have r := subset_length List.nodup_range sub
    rw [List.length_range] at l r
    omega
inductive Encoded : Word → List K → Prop where
  | start : Encoded [] []
  | next {o x k ks} (previous : Encoded o ks) (here : Requirement d n (o ++ [x]) (B.req k)) :
      Encoded (o ++ [x]) (ks ++ [k])
def hist (F : Tariff) (a : B.Agrees F) :
    List K → (S → List Int) → (S → List Int)
  | [], g => g
  | k::ks, g => hist F a ks ((B.asBlocks F a).step k g)
theorem hist_append (F : Tariff) (a : B.Agrees F) (ks : List K) (k : K) (g : S → List Int) :
    B.hist F a (ks ++ [k]) g = (B.asBlocks F a).step k (B.hist F a ks g) := by
  induction ks generalizing g with
  | nil => rfl
  | cons c cs ih => exact ih _
theorem hist_top (F : Tariff) (a : B.Agrees F) (ks : List K) (g : S → List Int) :
    B.hist F a ks g A.top = (B.asBlocks F a).histories ks g := by
  induction ks generalizing g with
  | nil => rfl
  | cons c cs ih => exact ih _
theorem assemble (F : Tariff) (a : B.Agrees F) {ks : List K}
    (m : Has d n o) (e : B.Encoded o ks) :
    ∃ g, B.Pack o g ∧ (fun h => (g h).map (F.bill n)) =
      B.hist F a ks (B.beginScores F) := by
  induction e with
  | start => exact ⟨B.initial,B.packed,rfl⟩
  | @next o x k ks _ r ih =>
    obtain ⟨prev,now⟩ := prev_has m
    obtain ⟨g,p,f⟩ := ih prev
    refine ⟨B.advance x k g,B.pack_advance now r p,?_⟩
    rw [B.scores_step F a p now.1, B.hist_append, f]
theorem fibre_histories (F : Tariff) (a : B.Agrees F) {ks : List K}
    (m : Exterior d n o) (e : B.Encoded o ks) :
    ((Fibre d n o).map (F.bill n)).Perm
      ((B.asBlocks F a).histories ks (B.beginScores F)) := by
  obtain ⟨g,p,f⟩ := B.assemble F a m.has e
  have h : (Fibre d n o).Perm (g A.top) := by
    refine same (nd_fibre _ _ _) (p A.top).1 ?_
    intro w
    exact (B.fibre_iff m w).trans ((p A.top).2 w).symm
  rw [← B.hist_top,← f]
  exact h.map _
theorem fibre_sum (F : Tariff) (a : B.Agrees F) {ks : List K}
    (m : Exterior d n o) (e : B.Encoded o ks) :
    total (Fibre d n o) (F.bill n) = A.run ks (collect (B.beginScores F)) := by
  rw [← mass_map,mass_perm (B.fibre_histories F a m e),Table.Blocks.mass_histories]
end Model
end Insert
end

section
namespace Cover
def NoCut (d : List Nat) : Prop :=
  ∃ c ∈ d.drop 3, c &&& 7 ≠ 7
theorem grab {d : List Nat} (i : Nat) (a : 3 ≤ i) (b : i < d.length) :
    d[i] ∈ d.drop 3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_drop]; omega,List.getElem_drop⟩
theorem has_high {c : Nat} (h : 8 ≤ c) : ∃ i, 3 ≤ i ∧ c.testBit i = true := by
  apply Classical.byContradiction
  intro no
  have E : c % 2^3 = c := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases q : i < 3
    · simp [q]
    · cases e : c.testBit i with
      | false => simp
      | true => exact False.elim (no ⟨i,by omega,e⟩)
  have a := Nat.mod_lt c (by decide : 0 < 2 ^ 3)
  rw [E] at a
  omega
theorem inherits {d : List Nat} (t : Topological d)
    {i j : Nat} (a : i < d.length) (b : j < d.length) (u : d[j].testBit i = true)
    (e : d[i] &&& 7 = 7) : d[j] &&& 7 = 7 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have w := congrArg (fun x : Nat => x.testBit k) e
  simp only [Nat.testBit_and] at w ⊢
  cases v : Nat.testBit 7 k with
  | false => simp
  | true =>
    simp [v] at w
    simp [t.transitive i a j b u k w]
theorem small_code {d : List Nat} (t : Topological d) (c : NoCut d) :
    ∃ p ∈ d.drop 3, p < 7 := by
  apply Classical.byContradiction
  intro no
  have all (i : Nat) (hi : i < d.length) (b : 3 ≤ i) : d[i] &&& 7 = 7 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have lo : 7 ≤ d[i] := by
        by_cases e : d[i] < 7
        · exact False.elim (no ⟨_,grab i b hi,e⟩)
        · omega
      by_cases e : d[i] = 7
      · simp [e]
      obtain ⟨j,hj,bj⟩ := has_high (c:=d[i]) (by omega)
      have before : j < i := by
        by_cases q : j < i
        · exact q
        · have u := Nat.lt_of_lt_of_le (t.earlier i hi)
              (Nat.pow_le_pow_right (by decide) (by omega : i ≤ j))
          rw [Nat.testBit_lt_two_pow u] at bj
          contradiction
      have jn := Nat.lt_trans before hi
      exact inherits t jn hi bj (ih j before jn hj)
  obtain ⟨k,hk,h⟩ := c
  obtain ⟨i,bi,v⟩ := List.mem_iff_getElem.mp hk
  rw [List.getElem_drop] at v
  rw [← v] at h
  exact h (all _ _ (by omega))
def opening (tail : List Nat) : List Nat := 0::0::1::tail
theorem no_four_six {tail : List Nat} (t : Topological (opening tail))
    {c : Nat} (m : c ∈ tail) : c ≠ 4 ∧ c ≠ 6 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  have a : 2 < (opening tail).length := by simp [opening]
  have b : 3+j < (opening tail).length := by simp [opening]; omega
  have w := t.transitive 2 a (3+j) b
  rw [List.getElem_drop' b] at w
  change tail[j].testBit 2 = true →
    ∀ k, Nat.testBit 1 k = true → tail[j].testBit k = true at w
  constructor <;> intro eq <;> rw [eq] at w <;>
    exact (by decide : (false : Bool) ≠ true) (w (by decide) 0 (by decide))
theorem extra_code {tail : List Nat} (t : Topological (opening tail))
    (c : NoCut (opening tail)) (a : 0 ∉ tail) (b : 1 ∉ tail) (e : 2 ∉ tail) :
    3 ∈ tail ∨ 5 ∈ tail := by
  obtain ⟨p,hp,lt⟩ := small_code t c
  change p ∈ tail at hp
  have r := no_four_six t hp
  have w : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 5 := by omega
  grind
end Cover
end

section
namespace Cover
theorem step_zero (p : Nat) (g : Nat → Nat) (i : Nat) {tail : List Nat}
    (h : ∀ c ∈ tail, c &&& p ≠ c) : step p g i tail = 0 := by
  induction tail generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [step]
    simp [h c (by simp), ih (i+1) (fun v b => h v (by simp [b]))]
theorem pop_zero (k : Nat) : pop 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pop, ih]
theorem pop_two (k : Nat) : pop 2 k ≤ 1 := by
  have a := pop_put 0 1 k
  rw [pop_zero] at a
  exact a
theorem pop_three (k : Nat) : pop 3 k ≤ 2 :=
  Nat.le_trans (pop_put 2 0 k) (Nat.succ_le_succ (pop_two k))
theorem pop_five (k : Nat) : pop 5 k ≤ 2 := by
  have a := pop_put 0 2 k
  rw [pop_zero] at a
  exact Nat.le_trans (pop_put 4 0 k) (Nat.succ_le_succ a)
theorem tail_positive {tail : List Nat} (t : Topological (opening tail))
    (p : Nat) (hp : p < 8) (m : p ∈ tail) (k : Nat)
    (h : k + pop p (opening tail).length + 1 ≤ (opening tail).length) :
    0 < step p (count (opening tail) k) 3 tail := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp m
  have u := Nat.lt_of_lt_of_le (show p < 2 ^ 3 from hp)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 3 j))
  have a := step_ge p (count (opening tail) k) tail 3 j hj
    (Nat.testBit_lt_two_pow u) (by rw [e]; simp)
  have w := pop_put p (3+j) (opening tail).length
  exact Nat.lt_of_lt_of_le (count_pos t (by omega)) a
theorem mass0 (tail : List Nat) (g : Nat → Nat) :
    step 0 g 0 (opening tail) = g 1 + g 2 + step 0 g 3 tail := by
  simp +decide [step,opening,put,Nat.add_assoc]
theorem mass1 (tail : List Nat) (g : Nat → Nat) :
    step 1 g 0 (opening tail) = g 3 + g 5 + step 1 g 3 tail := by
  simp +decide [step,opening,put,Nat.add_assoc]
theorem mass2 (tail : List Nat) (g : Nat → Nat) :
    step 2 g 0 (opening tail) = g 3 + step 2 g 3 tail := by
  simp +decide [step,opening,put]
theorem mass3 (tail : List Nat) (g : Nat → Nat) :
    step 3 g 0 (opening tail) = g 7 + step 3 g 3 tail := by
  simp +decide [step,opening,put]
theorem mass5 (tail : List Nat) (g : Nat → Nat) :
    step 5 g 0 (opening tail) = g 7 + step 5 g 3 tail := by
  simp +decide [step,opening,put]
theorem left_minor {tail : List Nat} (q : Minority (opening tail)) :
    3 * count (opening tail) (tail.length+2) 2 ≤
      count (opening tail) (tail.length+3) 0 := by
  have a := q 0 1 (by decide) (by simp [opening])
  change 3 * invCount (opening tail) 0 1 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 0 = false by decide, show Nat.testBit 0 1 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 0 1 (tail.length+2) 2 =
      count (opening tail) (tail.length+2) 2 := by rw [invCount]; rfl
  rw [e] at a
  change _ ≤ count (opening tail) (tail.length+3) 0 at a
  omega
theorem right_minor {tail : List Nat} (q : Minority (opening tail)) :
    3 * count (opening tail) (tail.length+1) 5 ≤
      count (opening tail) (tail.length+3) 0 := by
  have a := q 1 2 (by decide) (by simp [opening])
  change 3 * invCount (opening tail) 1 2 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 1 = false by decide, show Nat.testBit 0 2 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 1 2 (tail.length+2) 1 =
      step 1 (invCount (opening tail) 1 2 (tail.length+1)) 0 (opening tail) := by
    rw [invCount]; rfl
  rw [e, mass1] at a
  have f : invCount (opening tail) 1 2 (tail.length+1) 5 =
      count (opening tail) (tail.length+1) 5 := by rw [invCount]; rfl
  rw [f] at a
  change _ ≤ count (opening tail) (tail.length+3) 0 at a
  omega
theorem step_small {p c : Nat} (h : c &&& p = c) : c ≤ p := by
  have a : c &&& p ≤ p := Nat.and_le_right
  rw [h] at a
  exact a
theorem starts_data {s : List Nat} (t : Topological (opening s))
    (h : NoCut (opening s)) (q : Minority (opening s)) (a : 0 ∉ s) (b : 1 ∉ s) :
    Nonempty (Starts s) := by
  let d := opening s
  let n := s.length
  have len : d.length = n + 3 := rfl
  have z0 := step_zero 0 (count d (n+2)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    exact a (by rwa [← show c = 0 by omega]))
  have z1 := step_zero 1 (count d (n+1)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 := by omega
    grind)
  have no2 : 2 ∈ s → step 2 (count d (n+1)) 3 s ≠ 0 := by
    intro k
    exact Nat.ne_of_gt (tail_positive t 2 (by decide) k _ (by
      change n+1+pop 2 d.length+1 ≤ d.length
      have u := pop_two d.length
      omega))
  have ok3 : 3 ∈ s → 0 < step 3 (count d n) 3 s := by
    intro k
    exact tail_positive t 3 (by decide) k _ (by
      change n+pop 3 d.length+1 ≤ d.length
      have u := pop_three d.length
      omega)
  have ok5 : 5 ∈ s → 0 < step 5 (count d n) 3 s := by
    intro k
    exact tail_positive t 5 (by decide) k _ (by
      change n+pop 5 d.length+1 ≤ d.length
      have u := pop_five d.length
      omega)
  have u : count d (n+3) 0 = count d (n+2) 1 + count d (n+2) 2 := by
    rw [count]
    exact (mass0 s _).trans (by rw [z0,Nat.add_zero])
  have v : count d (n+2) 1 = count d (n+1) 3 + count d (n+1) 5 := by
    rw [count]
    exact (mass1 s _).trans (by rw [z1,Nat.add_zero]) 
  have f : count d (n+2) 2 = count d (n+1) 3 + step 2 (count d (n+1)) 3 s :=
    mass2 s _
  have z2 : 2 ∉ s := by
    intro w
    have y : 3 * count d (n+2) 2 ≤ count d (n+3) 0 := left_minor q
    have z : 3 * count d (n+1) 5 ≤ count d (n+3) 0 := right_minor q
    have g := no2 w
    omega
  refine ⟨{
    n := count d (n+3) 0
    a := count d (n+2) 2
    b := count d (n+1) 3
    c := count d (n+1) 5
    e := step 2 (count d (n+1)) 3 s
    k := count d n 7
    i := step 3 (count d n) 3 s
    j := step 5 (count d n) 3 s
    all_words := by omega
    first_swap := by omega
    minority12 := left_minor q
    minority23 := right_minor q
    left := ?_
    right := ?_
    second := no2
    after12 := ?_
    after13 := ?_
    joined := ?_
  }⟩
  · exact (mass3 s _).symm
  · exact (mass5 s _).symm
  · intro nonzero
    apply Classical.byContradiction
    intro no
    apply nonzero
    apply step_zero
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    grind
  · intro nonzero
    apply Classical.byContradiction
    intro no
    apply nonzero
    apply step_zero
    intro c hc he
    have := step_small he
    have v := no_four_six t hc
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 5 := by omega
    have m : c ≠ 2 := fun w => by rw [w] at he; contradiction
    have o : c ≠ 3 := fun w => by rw [w] at he; contradiction
    grind
  · rcases extra_code t h a b z2 with v|v
    · have := ok3 v
      omega
    · have := ok5 v
      omega
theorem start_counts {d : List Nat} (t : Topological d)
    (h : NoCut d) (q : Minority d) : CountInput d := by
  intro tail e a b
  subst d
  exact starts_data t h q a b
end Cover
end

section
namespace Insert
open Cover
open Tercio
variable {K S I : Type} {d o : Word} {n : Nat} {A : Table K S}
def distinct : List Word → List Word
  | [] => []
  | w::ws => let t := distinct ws; if w ∈ t then t else w::t
theorem mem_distinct {w : Word} {l : List Word} : w ∈ distinct l ↔ w ∈ l := by
  induction l generalizing w with
  | nil => simp [distinct]
  | cons u l ih =>
    rw [distinct]
    split
    · next a =>
        have e := ih.mp a
        simp [ih]
        grind
    simp [ih]
theorem nd_distinct (l : List Word) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons u l ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩
def outers (d : Word) (n : Nat) := distinct ((orders d).map (outside n))
theorem mem_outers : o ∈ outers d n ↔ Exterior d n o := by
  rw [outers,mem_distinct,List.mem_map]
  rfl
theorem orders_nonempty (t : Topological d) : orders d ≠ [] := by
  have a : 0 < (orders d).length := by
    rw [length_orders]
    exact count_pos t (by rw [pop_zero];omega)
  exact List.length_pos_iff.mp a
theorem outers_nonempty (t : Topological d) (n : Nat) : outers d n ≠ [] := by
  obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ (orders_nonempty t)
  exact List.ne_nil_of_mem (mem_outers.mpr ⟨w,m,rfl⟩ : outside n w ∈ outers d n)
theorem partitioned (d : Word) (n : Nat) :
    (orders d).Perm ((outers d n).flatMap (Fibre d n)) := by
  refine same (nodup_orders d) ?_ ?_
  · apply flat_unique (nd_distinct _) (fun o _ => nd_fibre d n o)
    intro x _ y _ w a b
    exact (mem_fibre.mp a).2.symm.trans (mem_fibre.mp b).2
  · intro w
    rw [List.mem_flatMap]
    exact ⟨fun a => ⟨_,mem_outers.mpr ⟨w,a,rfl⟩,mem_fibre.mpr ⟨a,rfl⟩⟩,
      by rintro ⟨_,_,m⟩;exact (mem_fibre.mp m).1⟩
namespace Model
variable (B : Model d n A)
theorem grouped (F : Tariff) (a : B.Agrees F) (keys : Word → List K)
    (e : ∀ o ∈ outers d n, B.Encoded o (keys o)) :
    ((orders d).map (F.bill n)).Perm ((outers d n).flatMap (fun o =>
      (B.asBlocks F a).histories (keys o) (B.beginScores F))) := by
  have start := (partitioned d n).map (F.bill n)
  rw [List.map_flatMap] at start
  apply start.trans
  suffices w : ∀ l : List Word, l ⊆ outers d n →
      (l.flatMap (fun o => (Fibre d n o).map (F.bill n))).Perm
      (l.flatMap (fun o => (B.asBlocks F a).histories (keys o) (B.beginScores F))) from
    w _ (List.Subset.refl _)
  intro l
  induction l with
  | nil => intro;exact .nil
  | cons x l ih =>
    intro h
    have m : x ∈ outers d n := h (by simp)
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (B.fibre_histories F a (mem_outers.mp m) (e x m)).append
      (ih (fun {u} v => h (by simp [v])))
theorem one_each (F : Tariff) (a : B.Agrees F)
    (h : ∀ o, Exterior d n o → ∃ ks, B.Encoded o ks ∧
      0 < A.run ks (collect (B.beginScores F))) :
    ((outers d n).length : Int) ≤ total (orders d) (F.bill n) := by
  rw [← mass_map,mass_perm ((partitioned d n).map (F.bill n)),List.map_flatMap,mass_flat]
  apply total_ge
  intro o m
  have e := mem_outers.mp m
  obtain ⟨ks,f,v⟩ := h o e
  rw [mass_map,B.fibre_sum F a e f]
  omega
theorem contradiction (F : Tariff) (a : B.Agrees F)
    (h : ∀ o, Exterior d n o → ∃ ks, B.Encoded o ks ∧
      0 < A.run ks (collect (B.beginScores F)))
    (r : List I) (f : I → Word → Int) (weights : I → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (hi : ∀ i ∈ r, total (orders d) (f i) ≤ 0)
    (rounding : ∀ x ∈ orders d, F.bill n x ≤ total r (fun i => weights i * f i x)) :
    False := by
  have lo := B.one_each F a h
  have up := weighted_upper _ _ _ _ _ hw hi rounding
  have pos := List.length_pos_iff.mpr (outers_nonempty B.ord n)
  omega
end Model
end Insert
end

section
namespace Insert
open Cover
variable {d o : Word} {n p r : Nat} {ban : List Nat}
theorem bounded_bits (m : Nat) (h : ∀ i, m.testBit i = true → i < n) :
    m < 2 ^ n := by
  have eq : m % 2 ^ n = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    cases a : m.testBit i with
    | false => simp
    | true => simp [h i a]
  rw [← eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem exists_required (d : Word) (n : Nat) (o : Word) :
    ∃ r, Requirement d n o r := by
  classical
  let L := (List.range n).filter (fun i =>
    decide (∃ x ∈ o, ∃ h : x < d.length, d[x].testBit i = true))
  refine ⟨carry 0 L,?_⟩
  intro i
  simp [bit_carry,L]
theorem Requirement.legal (a : Requirement d n o r) (t : Topological d) (l : n ≤ d.length) :
    Legal (d.take n) r := by
  refine ⟨?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left l]
    exact bounded_bits r (fun i hi => ((a i).mp hi).1)
  · intro i hi bi j bj
    obtain ⟨u,x,m,hx,bx⟩ := (a i).mp bi
    have li := Nat.lt_of_lt_of_le u l
    rw [List.getElem_take] at bj
    have ji := earlier_bit t li bj
    exact ⟨ji,(a j).mpr ⟨Nat.lt_trans ji u,x,m,hx,t.transitive i li x hx bx j bj⟩⟩
theorem Requirement.mono {o' : Word} (a : Requirement d n o p)
    (b : Requirement d n o' r) (s : o ⊆ o') : InMask p r := by
  intro i e
  obtain ⟨u,x,m,h,t⟩ := (a i).mp e
  exact (b i).mpr ⟨u,x,s m,h,t⟩
theorem first_legal (t : Topological d) (l : n ≤ d.length)
    {x : Nat} (a : Next d n [] x) :
    ∃ h : x < d.length, Legal (d.take n) d[x] := by
  obtain ⟨_,_,h,req⟩ := a
  have small : ∀ i, d[x].testBit i = true → i < n := by
    intro i b
    exact Nat.lt_of_not_ge (fun e => by have := req i e b; contradiction)
  refine ⟨h,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left l]
    exact bounded_bits _ small
  · intro i hi bi j bj
    rw [List.getElem_take] at bj
    have u := Nat.lt_of_lt_of_le (small i bi) l
    exact ⟨earlier_bit t u bj,t.transitive i u x h bi _ bj⟩
theorem first_has (h : Has d n o) (z : o ≠ []) : ∃ x ∈ o, Next d n [] x := by
  induction o using rev_ind with
  | z => contradiction
  | s u x ih =>
    obtain ⟨b,a⟩ := prev_has h
    by_cases w : u = []
    · subst u
      exact ⟨x,by simp,a⟩
    obtain ⟨y,m,f⟩ := ih b w
    exact ⟨y,by simp [m],f⟩
def Allows (d : Word) (n : Nat) (ban : List Nat) (r : Nat) : Prop :=
  ∃ p, Legal (d.take n) p ∧ p ∉ ban ∧ InMask p r
theorem requirement_allows (t : Topological d) (l : n ≤ d.length)
    (b : Absent ban (d.drop n)) (h : Has d n o) (z : o ≠ [])
    (a : Requirement d n o r) : Allows d n ban r := by
  obtain ⟨x,m,f⟩ := first_has h z
  obtain ⟨hx,v⟩ := first_legal t l f
  refine ⟨d[x],v,?_,?_⟩
  · intro g
    apply b _ g
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le f.1
    exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_drop]; omega,List.getElem_drop⟩
  · intro i bi
    have small : i < n := by
      by_cases u : i < n
      · exact u
      have e := Nat.lt_of_lt_of_le v.1
        (Nat.pow_le_pow_right (by decide)
          (by rw [List.length_take,Nat.min_eq_left l]; omega : (d.take n).length ≤ i))
      rw [Nat.testBit_lt_two_pow e] at bi
      contradiction
    exact (a i).mpr ⟨small,x,m,hx,bi⟩
end Insert
end

section
namespace Insert
open Tercio
variable {K S : Type} {A : Table K S}
theorem mem_expand_iff {k : K} {ks : List K} {z : K → Nat} :
    k ∈ expand z ks ↔ k ∈ ks ∧ z k ≠ 0 := by
  induction ks with
  | nil => simp [expand]
  | cons u us ih =>
    rw [expand,List.mem_append,List.mem_replicate,ih,List.mem_cons]
    grind
theorem expand_none {ks : List K} {z : K → Nat} (h : ∀ i ∈ ks, z i = 0) :
    expand z ks = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr (fun x m =>
    (mem_expand_iff.mp m).2 (h x (mem_expand_iff.mp m).1))
def bump [DecidableEq K] (k : K) (z : K → Nat) (i : K) : Nat :=
  if i = k then z i + 1 else z i
theorem expand_bump [DecidableEq K] {le : K → K → Prop} (refl : ∀ k, le k k)
    {ts : List K} {k : K} {z : K → Nat}
    (ordered : ts.Pairwise (fun i j => ¬le j i)) (m : k ∈ ts)
    (last : ∀ u ∈ expand z ts, le u k) :
    expand (bump k z) ts = expand z ts ++ [k] := by
  induction ts with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨b,t⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp m with rfl|e
    · have off (u : K) (hu : u ∈ is) : z u = 0 := by
        by_cases f : z u = 0
        · exact f
        exact False.elim (b u hu (last u (mem_expand_iff.mpr ⟨by simp [hu],f⟩)))
      have sameTail (u : K) (hu : u ∈ is) : bump k z u = 0 := by
        have ne : u ≠ k := fun e => b u hu (e ▸ refl u)
        simp [bump,off u hu,ne]
      rw [expand,expand,expand_none sameTail,expand_none off]
      simp only [List.append_nil,bump,ite_true,List.replicate_succ']
    · have neq : i ≠ k := fun f => b k e (f ▸ refl i)
      have v : ∀ u ∈ expand z is, le u k := by
        intro u a
        apply last
        rw [expand]
        exact List.mem_append.mpr (.inr a)
      rw [expand,expand,ih t e v, List.append_assoc]
      simp [bump,neq]
theorem snoc_ind {P : List K → Prop} (d : List K) (nil : P [])
    (one : ∀ a x, P a → P (a ++ [x])) : P d := by
  rw [← List.reverse_reverse d]
  generalize d.reverse = r
  induction r with
  | nil => exact nil
  | cons x r ih => rw [List.reverse_cons];exact one _ _ ih
theorem sorted_expand [DecidableEq K] {le : K → K → Prop} (refl : ∀ k, le k k)
    {ts ks : List K} (ordered : ts.Pairwise (fun i j => ¬le j i))
    (pool : ks ⊆ ts) (asc : ks.Pairwise le) : ∃ z, expand z ts = ks := by
  induction ks using snoc_ind with
  | nil => exact ⟨fun _ => 0,expand_none (by simp)⟩
  | one l k ih =>
    obtain ⟨u,_,t⟩ := List.pairwise_append.mp asc
    obtain ⟨z,e⟩ := ih (fun {i} m => pool (by simp [m])) u
    have last (i : K) (h : i ∈ expand z ts) : le i k :=
      t i (e ▸ h) k (by simp)
    exact ⟨bump k z,(expand_bump refl ordered (pool (by simp)) last).trans (by rw [e])⟩
theorem expand_chain {M : Table.Masks A} {ts : List K} {z : K → Nat}
    (p : (expand z ts).Pairwise (fun i j => M.ok i j = true)) : M.Chain ts z := by
  induction ts with
  | nil => exact .nil
  | cons i is ih =>
    rw [expand] at p
    obtain ⟨_,u,f⟩ := List.pairwise_append.mp p
    exact List.pairwise_cons.mpr ⟨fun j a x y =>
      f i (List.mem_replicate.mpr ⟨x,rfl⟩) j (mem_expand_iff.mpr ⟨a,y⟩),ih u⟩
end Insert
end

section
namespace Insert
open Cover
open Tercio
variable {K S : Type} {d o : Word} {n : Nat} {A : Table K S}
variable {M : Table.Masks A} {ban : List Nat} {types ks : List K}
theorem InMask.refl (p : Nat) : InMask p p := fun _ h => h
theorem InMask.antisymm {p q : Nat} (a : InMask p q) (b : InMask q p) : p = q := by
  apply Nat.eq_of_testBit_eq
  exact fun i => Bool.eq_iff_iff.mpr ⟨a i,b i⟩
namespace Model
variable (B : Model d n A)
structure Catalogue (ban : List Nat) (M : Table.Masks A) (types : List K) : Prop where
  bounded : ∀ j, InMask (B.state j) (B.state A.top)
  terminal : ∃ k, B.req k = B.state A.top
  covers : ∀ p, Legal (d.take n) p → Allows d n ban p → p ≠ B.state A.top →
    ∃ k ∈ types, B.req k = p
  order : types.Pairwise (fun i j => ¬InMask (B.req j) (B.req i))
  compatible : ∀ i ∈ types, ∀ j ∈ types, InMask (B.req i) (B.req j) → M.ok i j = true
theorem contained (b : B.Encoded o ks) {o' : Word} (h : o ⊆ o')
    {r : Nat} (a : Requirement d n o' r) :
    ∀ k ∈ ks, InMask (B.req k) r := by
  induction b with
  | start => simp
  | @next o x k ks _ e ih =>
    intro i hi
    rcases List.mem_append.mp hi with m|m
    · exact ih (fun {j} f => h (by simp [f])) i m
    · have q : i = k := by simpa using m
      subst i
      exact e.mono a h
theorem growing (b : B.Encoded o ks) :
    ks.Pairwise (fun i j => InMask (B.req i) (B.req j)) := by
  induction b with
  | start => exact .nil
  | @next o x k ks prev e ih =>
    refine List.pairwise_append.mpr ⟨ih,List.pairwise_singleton _ _,?_⟩
    intro i hi j hj
    have q : j = k := by simpa using hj
    subst j
    exact B.contained prev (fun {y} f => by simp [f]) e i hi
theorem tracked (C : B.Catalogue ban M types) (v : Absent ban (d.drop n)) (a : Has d n o) :
    ∃ ps tail, B.Encoded o (ps ++ tail) ∧ ps ⊆ types ∧
      ∀ k ∈ tail, B.req k = B.state A.top := by
  induction o using rev_ind with
  | z => exact ⟨[],[],.start,by simp,by simp⟩
  | s u x ih =>
    obtain ⟨p,_⟩ := prev_has a
    obtain ⟨ps,tail,f,m,b⟩ := ih p
    obtain ⟨r,g⟩ := exists_required d n (u ++ [x])
    by_cases full : r = B.state A.top
    · obtain ⟨k,hk⟩ := C.terminal
      have l : Requirement d n (u ++ [x]) (B.req k) := by rw [hk,← full];exact g
      refine ⟨ps,tail ++ [k],?_,m,?_⟩
      · rw [← List.append_assoc]
        exact .next f l
      · intro i hi
        rcases List.mem_append.mp hi with t|t
        · exact b _ t
        · rw [show i = k by simpa using t]; exact hk
    · have z : tail = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i mi
        have rel := B.contained f (fun {j} p => by simp [p]) g i (by simp [mi])
        rw [b i mi] at rel
        exact full (InMask.antisymm (fun j hj => (B.top j).mpr ((g j).mp hj).1) rel)
      subst tail
      rw [List.append_nil] at f
      have ex := requirement_allows B.ord B.le v a (by simp) g
      obtain ⟨k,mk,eq⟩ := C.covers _ (g.legal B.ord B.le) ex full
      refine ⟨ps ++ [k],[],?_,?_,by simp⟩
      · rw [List.append_nil]
        exact .next f (by rw [eq];exact g)
      · intro i hi
        rcases List.mem_append.mp hi with t|t
        · exact m t
        · rw [show i = k by simpa using t];exact mk
theorem to_chain [DecidableEq K] (C : B.Catalogue ban M types)
    (v : Absent ban (d.drop n)) (a : Has d n o) :
    ∃ z tail, B.Encoded o (expand z types ++ tail) ∧ M.Chain types z ∧
      ∀ k ∈ tail, ∀ j, A.active k j = true → j = A.top := by
  obtain ⟨ps,tail,q,s,u⟩ := B.tracked C v a
  have asc := (List.pairwise_append.mp (B.growing q)).1
  obtain ⟨z,e⟩ := sorted_expand (le:=fun i j => InMask (B.req i) (B.req j)) (fun _ => InMask.refl _) C.order s asc
  refine ⟨z,tail,by rw [e];exact q,?_,?_⟩
  · apply expand_chain
    rw [e]
    suffices h : ∀ l : List K, l ⊆ types →
        l.Pairwise (fun i j => InMask (B.req i) (B.req j)) →
        l.Pairwise (fun i j => M.ok i j = true) from h ps s asc
    intro l
    induction l with
    | nil => intros; exact .nil
    | cons i l ih =>
      intro p b
      obtain ⟨rel,dn⟩ := List.pairwise_cons.mp b
      have m : i ∈ types := p (by simp)
      have t : l ⊆ types := fun {y} a => p (by simp [a])
      exact List.pairwise_cons.mpr ⟨fun j hj => C.compatible _ m _ (t hj) (rel _ hj), ih t dn⟩
  · intro k hk j f
    have r := (B.enabled k j).mp f
    rw [u k hk] at r
    exact B.unique _ _ (InMask.antisymm (C.bounded j) r)
end Model
end Insert
end

section
namespace Tercio.Table
variable {K S : Type}
structure Engine (K S : Type) where
  top : S
  next : K → List K
  skip : K → Vec S → Bool
  diff : K → Vec S → Vec S
  full : K → Vec S → Vec S → Vec S
namespace Engine
variable (G : Engine K S)
def check : Nat → Int → List K → Vec S → Bool
  | 0, _, _, _ => false
  | t+1, c, allowed, x =>
    decide (c ≤ x.v G.top) &&
    allowed.all (fun k =>
      G.skip k x ||
      (let y := G.diff k x
       let options := G.next k
       check t 0 options y || check t c options (G.full k x y)))
variable {A : Table K S}
structure Correct (D : Potential A) (rel : K → K → Prop) : Prop where
  final : G.top = A.top
  ordered : ∀ k j, rel k j → A.Later k j
  next_key : ∀ k j, rel k j → j ∈ G.next k
  pruning : ∀ k x, G.skip k x = true → ∀ j, A.active k j = true → j ≠ A.top →
    0 ≤ x.v j + D.L j * x.u j
  difference : ∀ k x, G.diff k x = A.N k x
  step : ∀ k x, G.full k x (G.diff k x) = A.T k x
variable {G} {D : Potential A} {rel : K → K → Prop}
theorem correct {t c ks x} (ok : G.Correct D rel) (e : A.Terminal)
    (test : G.check t c ks x = true) (u : ∀ j, 0 ≤ x.u j)
    (w : List K) (m : w ⊆ ks) (s : w.Pairwise rel) : c ≤ A.run w x := by
  induction t generalizing c ks x w with
  | zero => simp [check] at test
  | succ t ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at test
    induction w with
    | nil => simpa only [run, ok.final] using test.1
    | cons k w shorter =>
      obtain ⟨step, tail⟩ := List.pairwise_cons.mp s
      have sub : w ⊆ G.next k := fun {_} h => ok.next_key _ _ (step _ h)
      have prefix_bound : c ≤ A.run w x :=
        shorter (fun {_} h => m (by simp [h])) tail
      have lift (h : 0 ≤ A.run w (A.N k x)) : c ≤ A.run (k::w) x := by
        rw [A.run_cons k w x (fun j b => ok.ordered k j (step j b))]
        omega
      have got := test.2 k (m (by simp))
      simp only [Bool.or_eq_true] at got
      rcases got with prune|delta|actual
      · exact lift (D.safe_run (D.safe_skip e u (ok.pruning _ _ prune)) w)
      · rw [ok.difference] at delta
        exact lift (ih delta (D.counts u) w sub tail)
      · rw [ok.step] at actual
        have pos : ∀ j, 0 ≤ (A.T k x).u j := by
          intro j
          have a : 0 ≤ (A.E k x).u j := by
            simp only [E]; split
            · exact u j
            · exact Int.le_refl _
          exact Int.add_nonneg a (D.counts u j)
        exact ih actual pos w sub tail
end Engine
end Tercio.Table
end

section
namespace Tercio
variable {m : Nat} {α : Type}
structure Bank (m : Nat) (α : Type) where
  data : Vector α m
def Bank.get (a : Bank m α) (i : Fin m) : α := a.data[i.val]
def cache (f : Fin m → α) : Bank m α := ⟨Vector.ofFn f⟩
@[simp] theorem cache_eq (f : Fin m → α) : (cache f).get = f := by
  funext i
  simp [cache,Bank.get]
def splitVec (p : Fin m → Int × Int) : Vec (Fin m) :=
  ⟨fun i => (p i).1,fun i => (p i).2⟩
def freeze (f : Fin m → Int × Int) : Vec (Fin m) :=
  splitVec (cache f).get
namespace Table
abbrev System (m : Nat) := Table (Fin m) (Fin m)
variable (A : System m)
def used (k : Fin m) : List (Fin m) := A.states.filter (A.active k)
def remain (k : Fin m) : List (Fin m) := (A.used k).filter (· != A.top)
def column (x : Vec (Fin m)) (h : Fin m) :
    List (Fin m) → Int × Int
  | [] => (0,0)
  | j::js =>
    let s := column x h js
    if A.up j h then
      let a := A.e j h
      let u := x.u j
      (s.1 + a*u,s.2 + a*(x.v j + A.rate j*u) + A.cost j h*u)
    else s
theorem col_ok (k : Fin m) (x : Vec (Fin m)) (h : Fin m) (l : List (Fin m)) :
    A.column x h (l.filter (A.active k)) =
    (total l (A.count k x h),total l (A.score k x h)) := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    cases a : A.active k j <;> cases b : A.up j h <;>
      simp only [List.filter_cons, a, b, Bool.false_eq_true, ite_false, ite_true,
        column, ih, total, count, score, Bool.and_self, Bool.and_true, Bool.and_false,
        Int.zero_add]
    all_goals grind
def fastN (src : Fin m → List (Fin m)) (k : Fin m) (x : Vec (Fin m)) : Vec (Fin m) :=
  let js := src k
  freeze (fun h =>
    if A.active k h then
      let y := A.column x h js
      (y.1,A.rate h*x.u h+y.2)
    else (0,0))
def fastT (k : Fin m) (x y : Vec (Fin m)) : Vec (Fin m) :=
  freeze (fun i =>
    if A.active k i then (x.u i + y.u i,x.v i + y.v i) else (y.u i,y.v i))
structure Increasing (A : System m) : Prop where
  has : ∀ j, j ∈ A.states
  mono : ∀ i j k, A.active i j = true → A.active j k = true → A.active i k = true
  move : ∀ j k, A.up j k = true → A.active j k = true
variable {A}
theorem Increasing.cold (a : Increasing A) {k h : Fin m}
    (b : A.active k h = false) (x : Vec (Fin m)) :
    (A.N k x).u h = 0 ∧ (A.N k x).v h = 0 := by
  have z (j : Fin m) : (A.active k j && A.up j h) = false := by
    cases t : A.active k j with
    | false => rfl
    | true =>
      cases u : A.up j h with
      | false => rfl
      | true =>
        have r := a.mono _ _ _ t (a.move j h u)
        rw [b] at r
        contradiction
  refine ⟨total_zero _ (fun j => by simp [count,z]),?_⟩
  have t : total A.states (A.score k x h) = 0 :=
    total_zero _ (fun j => by simp [score,z])
  simp [N,diag,b,t]
theorem Increasing.fast (a : Increasing A) (k : Fin m) (x : Vec (Fin m)) :
    A.fastN A.used k x = A.N k x := by
  apply Vec.ext <;> funext h
  all_goals
    cases b : A.active k h with
    | false => simp [fastN,freeze,splitVec,b,(a.cold b x).1,(a.cold b x).2]
    | true => simp [fastN,freeze,splitVec,b,used,A.col_ok,N,diag]
theorem fastT_eq (k : Fin m) (x y : Vec (Fin m)) :
    A.fastT k x y = (A.E k x).add y := by
  apply Vec.ext <;> funext h <;> cases b : A.active k h <;> simp [fastT,freeze,splitVec,b,E,Vec.add]
variable (A)
def machine (L : Fin m → Int) (next src : Fin m → List (Fin m)) :
    Engine (Fin m) (Fin m) :=
  ⟨A.top,next,
    fun k x => (next k).all (fun j => decide (0 ≤ x.v j + L j*x.u j)),
    A.fastN src,A.fastT⟩
def engine (L : Fin m → Int) : Engine (Fin m) (Fin m) :=
  A.machine L (cache A.remain).get (cache A.used).get
def increasing (k j : Fin m) : Prop := A.active k j = true ∧ j ≠ A.top
variable {A}
theorem Increasing.correct (a : Increasing A) (D : Potential A) :
    (A.engine D.L).Correct D A.increasing := by
  simp only [engine,cache_eq,machine]
  refine ⟨rfl,?_,?_,?_,a.fast,?_⟩
  · intro k j p h b
    exact a.mono _ _ _ p.1 b
  · intro k j p
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨a.has j,p.1⟩,bne_iff_ne.mpr p.2⟩
  · intro k x good j hj ne
    exact of_decide_eq_true (List.all_eq_true.mp good j
      (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨a.has j,hj⟩,bne_iff_ne.mpr ne⟩))
  · intro k x
    change A.fastT k x (A.fastN A.used k x) = A.T k x
    rw [a.fast,fastT_eq];rfl
end Table
end Tercio
end

section
namespace Insert.Census
open Cover Tercio
abbrev Fee := Nat → Word → Int
abbrev Pair := Int × Int
def listing (d : Word) (fee : Fee) (p : Nat) : List (Nat × Int) :=
  ((pieces d d.length p).filter (fun w => w.all (fun i => decide (i < d.length)))).map
    (fun w => (carry p w,fee p w))
def sumAt (q : Nat) : List (Nat × Int) → Pair
  | [] => (0,0)
  | (r,v)::s =>
    let t := sumAt q s
    if r = q then (t.1+1,t.2+v) else t
private theorem gather (p q n : Nat) (fee : Fee) (s : List Word) :
    sumAt q ((s.filter (fun w => w.all (fun i => decide (i < n)))).map
               (fun w => (carry p w,fee p w))) =
    let l := (s.filter (fun w => w.all (fun i => decide (i < n)) &&
                                         decide (carry p w = q))).map (fee p)
    (size l,mass l) := by
  induction s with
  | nil => simp [sumAt]
  | cons w s ih =>
    cases a : w.all (fun i => decide (i < n)) <;>
      by_cases h : carry p w = q <;>
      simp only [List.filter_cons, a, h, Bool.false_eq_true, ite_false, ite_true,
        List.map_cons, sumAt, ih, Bool.false_and, Bool.true_and, decide_true, decide_false,
        size_cons, mass_cons] <;> grind
theorem listing_correct {d e : Word} {n : Nat} (h : e.take n = d) (l : n = d.length)
    (fee : Fee) (p q : Nat) :
    sumAt q (listing d fee p) =
    (size ((blocks e n p q).map (fee p)),mass ((blocks e n p q).map (fee p))) := by
  unfold blocks
  rw [h,l]
  exact gather p q d.length fee _
abbrev State (m : Nat) := Fin (m+1)
structure Plan (m : Nat) where
  codes : Word
  ban : List Nat
  fee : Tariff
  mask : State m → Nat
namespace Plan
variable {m : Nat} (P : Plan m)
def edges : Bank (m+1) (Bank (m+1) Pair) :=
  cache (fun i =>
    let xs := listing P.codes (P.fee.fees P.codes.length) (P.mask i)
    cache (fun j => sumAt (P.mask j) xs))
def begin : Vec (State m) :=
  let xs := listing P.codes (fun _ => P.fee.bill P.codes.length) 0
  freeze (fun j => sumAt (P.mask j) xs)
theorem edges_exact {d : Word} {n : Nat} (h : d.take n = P.codes)
    (l : n = P.codes.length) (j r : State m) :
    (P.edges.get j).get r =
      let s := (blocks d n (P.mask j) (P.mask r)).map (P.fee.fees n (P.mask j))
      (size s,mass s) := by
  simp only [edges,cache_eq]
  subst n
  exact listing_correct h rfl (P.fee.fees _) _ _
theorem begin_exact {d : Word} {n : Nat} (h : d.take n = P.codes)
    (l : n = P.codes.length) :
    P.begin = collect (fun j => (blocks d n 0 (P.mask j)).map (P.fee.bill n)) := by
  subst n
  have a (j : State m) := listing_correct h rfl (fun _ => P.fee.bill P.codes.length) 0 (P.mask j)
  apply Vec.ext <;> funext j <;> simp only [begin,freeze,splitVec,cache_eq,a,collect]
end Plan
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
def sub (p q : Nat) : Bool := p &&& q == p
@[simp] theorem sub_true (p q : Nat) : sub p q = true ↔ InMask p q := by
  simp only [sub,beq_iff_eq,Cover.included,InMask]
namespace Plan
variable {m : Nat} (P : Plan m)
def masks : Bank (m+1) (Bank (m+1) Bool) :=
  cache (fun i => cache (fun j => sub (P.mask i) (P.mask j)))
def assemble (M : State m → Bank (m+1) Bool) (V : State m → Bank (m+1) Pair) :
    Table.System (m+1) :=
  { states := List.finRange (m+1)
    top := Fin.last m
    n := m+1
    rank := fun j => j.val+1
    active := fun k j => j == Fin.last m || (M k).get j
    up := fun i j => decide (i < j) && (M i).get j
    e := fun i j => ((V i).get j).1
    cost := fun i j => ((V i).get j).2
    rate := (cache (fun j => P.fee.rate (P.mask j))).get
    top_active := by intros;simp
    height := by intros;omega
    rise := by intro i j h;simp only [Bool.and_eq_true,decide_eq_true_eq] at h;exact Nat.succ_lt_succ h.1
    gate := by intros;omega }
def table : Table.System (m+1) :=
  P.assemble P.masks.get P.edges.get
def keys : List (State m) := (List.finRange (m+1)).filter (· != Fin.last m)
def shape : Bool :=
  let s := List.finRange (m+1)
  (P.mask (Fin.last m) == 2 ^ P.codes.length - 1) &&
  s.all (fun i => sub (P.mask i) (P.mask (Fin.last m)) &&
    s.all (fun j => !sub (P.mask i) (P.mask j) || decide (i ≤ j))) &&
  (ideals P.codes).all (fun p =>
    (P.ban.contains p && !(s.any (fun i => sub (P.mask i) p))) ||
    s.any (fun i => P.mask i == p))
structure Valid (P : Plan m) : Prop where
  last : P.mask (Fin.last m) = 2 ^ P.codes.length - 1
  bounded : ∀ i, InMask (P.mask i) (P.mask (Fin.last m))
  mono : ∀ i j, InMask (P.mask i) (P.mask j) → i ≤ j
  present : ∀ p ∈ ideals P.codes, (p ∉ P.ban ∨ ∃ i, InMask (P.mask i) p) →
    ∃ i, P.mask i = p
theorem shape_ok (a : P.shape = true) : P.Valid := by
  simp only [shape,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_finRange,true_implies,true_and,sub_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',List.contains_iff_mem] at a
  refine ⟨a.1.1,fun i => (a.1.2 i).1,?_,?_⟩
  · intro i j b
    exact ((a.1.2 i).2 j).resolve_left (by rw [(sub_true _ _).mpr b];simp)
  · intro p h b
    apply (a.2 p h).resolve_left
    rintro ⟨z,t⟩
    rcases b with miss|⟨i,w⟩
    · exact miss z
    · have r : (List.finRange (m+1)).any (fun i => sub (P.mask i) p) = true :=
        List.any_eq_true.mpr ⟨i,List.mem_finRange _,(sub_true _ _).mpr w⟩
      simp [r] at t
variable {P}
namespace Valid
variable (a : P.Valid)
include a
theorem unique (i j : State m) (e : P.mask i = P.mask j) : i = j := by
  apply Fin.le_antisymm
  · exact a.mono _ _ (by rw [e];exact InMask.refl _)
  · exact a.mono _ _ (by rw [e];exact InMask.refl _)
theorem enabled (k j : State m) : P.table.active k j = true ↔ InMask (P.mask k) (P.mask j) := by
  simp only [table,assemble,masks,cache_eq,Bool.or_eq_true,beq_iff_eq,sub_true]
  exact ⟨fun h => h.elim (fun e => by rw [e];exact a.bounded k) id,Or.inr⟩
theorem strict (j h : State m) :
    P.table.up j h = true ↔ j ≠ h ∧ InMask (P.mask j) (P.mask h) := by
  simp only [table,assemble,masks,cache_eq,Bool.and_eq_true,decide_eq_true_eq,sub_true]
  exact ⟨fun b => ⟨Fin.ne_of_lt b.1,b.2⟩,fun b => ⟨Nat.lt_of_le_of_ne (show j.val ≤ h.val from a.mono _ _ b.2)
    (fun e => b.1 (Fin.ext e)),b.2⟩⟩
theorem increasing : P.table.Increasing := by
  refine ⟨List.mem_finRange,?_,?_⟩
  · intro i j k h e
    exact (a.enabled _ _).mpr (fun r b => (a.enabled _ _).mp e r ((a.enabled _ _).mp h r b))
  · intro i j b
    exact (a.enabled _ _).mpr ((a.strict _ _).mp b).2
def guard (a : P.Valid) : Table.Masks P.table :=
  ⟨P.table.active,fun i j t k b => a.increasing.mono i j k t b⟩
variable {d : Word} {n : Nat}
def model (a : P.Valid) (t : Topological d) (r : n ≤ d.length)
    (h : d.take n = P.codes) : Model d n P.table where
  ord := t
  le := r
  state := P.mask
  req := P.mask
  unique := a.unique
  complete := by
    intro p legal k
    exact a.present _ (by rw [← h];exact legal_mem legal) (.inr k)
  nodup := List.nodup_finRange _
  all := List.mem_finRange
  top := by
    intro i
    change (P.mask (Fin.last m)).testBit i = true ↔ i < n
    rw [a.last,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,← h,List.length_take,Nat.min_eq_left r]
  enabled := a.enabled
  move := a.strict
theorem stocks (t : Topological d) (r : n ≤ d.length) (h : d.take n = P.codes) :
    (a.model t r h).Catalogue P.ban a.guard (keys (m:=m)) := by
  refine ⟨a.bounded,⟨Fin.last m,rfl⟩,?_,?_,?_⟩
  · intro p lega al ne
    obtain ⟨q,g,z,l⟩ := al
    obtain ⟨k,b⟩ := a.present _ (by rw [← h];exact legal_mem g) (.inl z)
    obtain ⟨j,u⟩ := a.present _ (by rw [← h];exact legal_mem lega)
      (.inr ⟨k,by rw [b];exact l⟩)
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr ?_⟩,u⟩
    rintro rfl
    exact ne u.symm
  · apply (List.Pairwise.filter _ (List.pairwise_lt_finRange (m+1))).imp
    intro i j e z
    exact Nat.not_le_of_lt (show i.val < j.val from e) (a.mono j i z)
  · intro i _ j _ e
    exact (a.enabled _ _).mpr e
theorem agrees (t : Topological d) (r : n ≤ d.length) (h : d.take n = P.codes) :
    (a.model t r h).Agrees P.fee := by
  have u : n = P.codes.length := by rw [← h,List.length_take,Nat.min_eq_left r]
  refine ⟨?_,?_,?_⟩
  · intro j; simp only [table,assemble,cache_eq];rfl
  · intro j k _
    exact (congrArg Prod.fst (P.edges_exact h u j k)).symm
  · intro j k _
    exact (congrArg Prod.snd (P.edges_exact h u j k)).symm
end Valid
end Plan
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
namespace Plan
variable {m : Nat}
abbrev Net (m : Nat) := Table.System (m+1)
def guess (A : Net m) : Bank (m+1) Int :=
  let step := fun (f : Array Int) (j : State m) =>
    if j = A.top then f else
    let terms := (A.states.filter (A.up j)).map (fun h => A.cost j h / A.e j h + f.getD h.val 0)
    let v := A.rate j + terms.foldl min (terms.headD 0)
    f.setIfInBounds j.val v
  let sol := A.states.reverse.foldl step (Array.replicate (m+1) (0:Int))
  cache (fun i => sol.getD i.val 0)
def localOK (A : Net m) (x : Vec (State m)) (L : State m → Int) : Bool :=
  (L A.top == 0) && (A.rate A.top == 0) &&
  (List.finRange (m+1)).all (fun j =>
    decide (0 ≤ x.u j) && decide (0 ≤ A.rate j) &&
    (List.finRange (m+1)).all (fun h =>
      (!A.up j h) ||
        (decide (0 ≤ A.e j h) &&
         decide (0 ≤ A.e j h * (A.rate j + L h - L j) + A.cost j h))))
theorem local_sound {A : Net m} {x : Vec (State m)} {L : State m → Int}
    (c : localOK A x L = true) :
    (∃ D : Table.Potential A, D.L = L) ∧ A.rate A.top = 0 ∧ ∀ j, 0 ≤ x.u j := by
  simp only [localOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,Bool.not_eq_true'] at c
  have B (j h : State m) (b : A.up j h = true) :=
    ((c.2 j).2 h).resolve_left (by rw [b];simp)
  exact ⟨⟨⟨L,c.1.1,fun j h b => (B j h b).1,fun _ j _ => (c.2 j).1.2,
    fun _ j h _ b => (B j h b).2⟩,rfl⟩,c.1.2,fun j => (c.2 j).1.1⟩
variable (P : Plan m)
def accepts (fuel : Nat) : Bool :=
  P.shape &&
    (let A := P.table
     let x := P.begin
     let L := (guess A).get
     localOK A x L && (A.engine L).check fuel 1 keys x)
theorem wins {fuel : Nat} (yes : P.accepts fuel = true) :
    P.Valid ∧ P.table.Terminal ∧
    ∀ w : List (State m), w ⊆ keys → w.Pairwise P.table.increasing →
      1 ≤ P.table.run w P.begin := by
  simp only [accepts,Bool.and_eq_true] at yes
  have a := P.shape_ok yes.1
  obtain ⟨⟨D,r⟩,t,u⟩ := local_sound yes.2.1
  have e : P.table.Terminal := ⟨rfl,t⟩
  have check := yes.2.2
  rw [← r] at check
  exact ⟨a,e,Table.Engine.correct (a.increasing.correct D) e check u⟩
theorem margin {d : Word} {fuel : Nat} (yes : P.accepts fuel = true)
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    ((outers d P.codes.length).length : Int) ≤
      total (orders d) (P.fee.bill P.codes.length) := by
  obtain ⟨a,e,good⟩ := P.wins yes
  have r : P.codes.length ≤ d.length := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  let B := a.model t r h
  apply B.one_each P.fee (a.agrees t r h)
  intro o exterior
  obtain ⟨ps,tail,encoded,ss,last⟩ := B.tracked (a.stocks t r h) v exterior.has
  have asc : ps.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) :=
    (List.pairwise_append.mp (B.growing encoded)).1
  have sorted : ps.Pairwise P.table.increasing := by
    suffices core : ∀ l : List (State m), l ⊆ keys →
        l.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) →
        l.Pairwise P.table.increasing from core _ ss asc
    intro l
    induction l with
    | nil => intros;exact .nil
    | cons k ks ih =>
      intro p b
      obtain ⟨rel,dn⟩ := List.pairwise_cons.mp b
      refine List.pairwise_cons.mpr ⟨?_,ih (fun {_} g => p (by simp [g])) dn⟩
      intro i mi
      exact ⟨(a.enabled k i).mpr (rel i mi),
        bne_iff_ne.mp (List.mem_filter.mp (p (by simp [mi]))).2⟩
  have done : ∀ k ∈ tail, ∀ j, P.table.active k j = true → j = P.table.top := by
    intro k b j c
    have upper := (a.enabled _ _).mp c
    have eq : P.mask k = P.mask (Fin.last m) := last _ b
    rw [eq] at upper
    exact a.unique j _ (InMask.antisymm (a.bounded j) upper)
  have init : collect (B.beginScores P.fee) = P.begin := (P.begin_exact h rfl).symm
  refine ⟨_,encoded,?_⟩
  rw [e.suffix ps tail done,init]
  exact good ps ss sorted
theorem positive {d : Word} {fuel : Nat} (yes : P.accepts fuel = true)
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    0 < total (orders d) (P.fee.bill P.codes.length) := by
  have a := P.margin yes t h v
  have b := List.length_pos_iff.mpr (outers_nonempty t P.codes.length)
  omega
end Plan
end Insert.Census
end

section
namespace Insert
open Tercio
open Tercio.BPoly
open Cover
variable {K S I : Type} {d : Word} {n : Nat} {A : Table K S}
variable {M : Table.Masks A} {ban : List Nat} {types : List K} {p : BPoly K}
namespace Model
variable (B : Model d n A) (F : Tariff) [DecidableEq K]
theorem certified (a : B.Agrees F) (C : B.Catalogue ban M types)
    (v : Absent ban (d.drop n)) (e : A.Terminal)
    (tree : Table.Masks.Tree M (fun _ => true) types (collect (B.beginScores F)) p)
    (sign : Lower (M.Chain types) p 1) :
    ((outers d n).length : Int) ≤ total (orders d) (F.bill n) := by
  apply B.one_each F a
  intro o m
  obtain ⟨z,tail,enc,chain,last⟩ := B.to_chain C v m.has
  exact ⟨_,enc,Table.Masks.exterior_positive tree sign _ chain e tail last⟩
theorem refute (a : B.Agrees F) (C : B.Catalogue ban M types)
    (v : Absent ban (d.drop n)) (e : A.Terminal)
    (tree : Table.Masks.Tree M (fun _ => true) types (collect (B.beginScores F)) p)
    (sign : Lower (M.Chain types) p 1)
    (r : List I) (f : I → Word → Int) (weights : I → Int)
    (hw : ∀ i ∈ r, 0 ≤ weights i) (hi : ∀ i ∈ r, total (orders d) (f i) ≤ 0)
    (rounding : ∀ x ∈ orders d, F.bill n x ≤ total r (fun i => weights i * f i x)) :
    False := by
  have bound := B.certified F a C v e tree sign
  have upper := weighted_upper _ _ _ _ _ hw hi rounding
  have full := List.length_pos_iff.mpr (outers_nonempty B.ord n)
  omega
end Model
end Insert
end

section
namespace Cover
def vote (i j : Nat) (w : List Nat) : Bool := decide (w.idxOf j < w.idxOf i)
def prefixVote (i j p : Nat) (w : List Nat) : Bool :=
  if p.testBit i then false else if p.testBit j then true else vote i j w
theorem vote_cons (i j p a : Nat) (bi : p.testBit i = false) (bj : p.testBit j = false) :
    (vote i j ∘ (a :: ·)) = prefixVote i j (put p a) := by
  funext w
  by_cases u : a = i
  · simp [vote, prefixVote, put_bit, bi, u]
  by_cases v : a = j
  · simp [vote, prefixVote, put_bit, bi, bj, v,show j ≠ i by omega,List.idxOf_cons]
  simp [vote, prefixVote, put_bit,bi,bj,u,v,List.idxOf_cons]
theorem votes_scan (p i j a : Nat) (g : Nat → List (List Nat)) (cs : List Nat)
    (bi : p.testBit i = false) (bj : p.testBit j = false) :
    (scan p g a cs).countP (vote i j) =
    step p (fun q => (g q).countP (prefixVote i j q)) a cs := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    rw [scan, List.countP_append, step, ih]
    split
    · rw [List.countP_map, vote_cons _ _ _ a bi bj]
    · rfl
theorem votes_words (d : List Nat) (i j k p : Nat) :
    (words d k p).countP (prefixVote i j p) = invCount d i j k p := by
  induction k generalizing p with
  | zero =>
    cases bi : p.testBit i <;> cases bj : p.testBit j <;> simp [bi,bj,words,invCount,prefixVote,vote]
  | succ k ih =>
    rw [invCount]
    cases bi : p.testBit i with
    | true =>
      simp only [ite_true]
      exact List.countP_eq_zero.mpr (by simp [prefixVote,bi])
    | false =>
      cases bj : p.testBit j with
      | true =>
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [← length_words]
        exact List.countP_eq_length.mpr (by simp [prefixVote,bi,bj])
      | false =>
        have e : prefixVote i j p = vote i j := by funext; simp [prefixVote,bi,bj]
        rw [words,e,votes_scan _ _ _ _ _ _ bi bj]
        simp only [ih,Bool.false_eq_true,ite_false]
theorem votes_orders (d : List Nat) (i j : Nat) :
    (orders d).countP (vote i j) = invCount d i j d.length 0 := by
  have e : prefixVote i j 0 = vote i j := by funext; simp [prefixVote]
  rw [← e]
  exact votes_words _ _ _ _ _
def Third (d : List Nat) : Prop :=
  ∀ i j, i < j → j < d.length →
    3 * (orders d).countP (vote i j) ≤ (orders d).length
theorem third_iff (d : List Nat) : Third d ↔ Minority d := by
  simp only [Third,Minority,votes_orders,length_orders]
end Cover
end

section
namespace Insert
open Cover
open Tercio
def raiseCode (c : Nat) := 2*c+1
def pad (d : Word) : Word := 0::d.map raiseCode
def shift (w : Word) : Word := 0::w.map Nat.succ
@[simp] theorem padded_length (d : Word) : (pad d).length = d.length+1 := by simp [pad]
@[simp] theorem shift_length (w : Word) : (shift w).length = w.length+1 := by simp [shift]
@[simp] theorem bit_low (c : Nat) : (raiseCode c).testBit 0 = true := by
  rw [Nat.testBit_zero]
  simp [raiseCode]
@[simp] theorem bit_high (c i : Nat) : (raiseCode c).testBit (i+1) = c.testBit i := by
  rw [Nat.testBit_succ, show raiseCode c / 2 = c by unfold raiseCode;omega]
@[simp] theorem pad_get (d : Word) (i : Nat) (h : i+1 < (pad d).length) :
    (pad d)[i+1] = raiseCode (d[i]'(by simpa using h)) := by
  simp [pad]
theorem raise_and (c p : Nat) : raiseCode c &&& raiseCode p = raiseCode (c &&& p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i <;> simp only [Nat.testBit_and,bit_low,bit_high] <;> rfl
theorem raise_put (p i : Nat) : put (raiseCode p) (i+1) = raiseCode (put p i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j <;> simp only [put_bit,bit_low,bit_high] <;> simp
theorem raise_inj {p q : Nat} : raiseCode p = raiseCode q ↔ p = q := by
  unfold raiseCode;omega
theorem pad_order {d : Word} (t : Topological d) : Topological (pad d) := by
  constructor
  · intro i hi
    cases i with
    | zero => simp [pad]
    | succ i =>
      have u := t.earlier i (by simpa using hi)
      rw [pad_get,Nat.pow_succ]
      unfold raiseCode
      omega
  · intro i hi j hj b k c
    cases i with
    | zero => simp [pad] at c
    | succ i =>
      cases j with
      | zero => simp [pad] at b
      | succ j =>
        rw [pad_get,bit_high] at b
        rw [pad_get] at c ⊢
        cases k with
        | zero => exact bit_low _
        | succ k =>
          rw [bit_high] at c ⊢
          exact t.transitive _ _ _ _ b _ c
theorem shifted_ok {d w : Word} {p : Nat} :
    WordOK (pad d) (raiseCode p) (w.map Nat.succ) ↔ WordOK d p w := by
  induction w generalizing p with
  | nil => simp [WordOK]
  | cons i w ih =>
    rw [List.map_cons,legal_cons,legal_cons]
    constructor
    · rintro ⟨h,a,b,c⟩
      rw [pad_get,raise_and,raise_inj] at b
      rw [bit_high] at a
      rw [raise_put,ih] at c
      exact ⟨_,a,b,c⟩
    · rintro ⟨h,a,b,c⟩
      exact ⟨by simpa using h, by rw [bit_high,a],
        by rw [pad_get,raise_and,b],by rw [raise_put,ih];exact c⟩
theorem pad_ok {d w : Word} : WordOK (pad d) 0 (shift w) ↔ WordOK d 0 w := by
  rw [shift,legal_cons]
  exact ⟨fun h => shifted_ok.mp h.choose_spec.2.2, fun h =>
    ⟨by simp, by decide, by simp [pad], shifted_ok.mpr h⟩⟩
theorem only_positive {w : Word} (h : 0 ∉ w) : ∃ v : Word, w = v.map Nat.succ := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    simp at h
    obtain ⟨v,rfl⟩ := ih h.2
    cases i with
    | zero => exact False.elim (h.1 rfl)
    | succ i => exact ⟨i::v,rfl⟩
theorem starts_zero {d : Word} {x : Nat} {xs : Word}
    (h : WordOK (pad d) 0 (x::xs)) : x = 0 := by
  obtain ⟨a,_,b,_⟩ := legal_cons.mp h
  cases x with
  | zero => rfl
  | succ x =>
    rw [pad_get] at b
    have := included.mp b 0 (bit_low _)
    contradiction
theorem unpad {d w : Word} (a : w ∈ orders (pad d)) : ∃ v, v ∈ orders d ∧ shift v = w := by
  have b := mem_words.mp a
  cases w with
  | nil => simp at b
  | cons x w =>
    have e := starts_zero b.2
    subst x
    obtain ⟨v,rfl⟩ := only_positive (List.nodup_cons.mp b.2.1).1
    exact ⟨v,mem_words.mpr ⟨by simpa using b.1,pad_ok.mp b.2⟩,rfl⟩
theorem pad_orders (d : Word) : ((orders d).map shift).Perm (orders (pad d)) := by
  refine same (map_unique (nodup_orders d) ?_) (nodup_orders _) ?_
  · intro a _ b _ e
    have v := congrArg (List.map Nat.pred) (List.cons.inj e).2
    simpa [List.map_map, Function.comp_def] using v
  · intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨v,m,rfl⟩
      have u := mem_words.mp m
      exact mem_words.mpr ⟨by simp [u.1],pad_ok.mpr u.2⟩
    exact unpad
theorem shift_pos (w : Word) (x : Nat) : (shift w).idxOf (x+1) = w.idxOf x + 1 := by
  have h : (w.map Nat.succ).idxOf (x+1) = w.idxOf x := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons,List.idxOf_cons,List.idxOf_cons (xs:=w),ih]
      simp
  rw [shift,List.idxOf_cons,h]
  simp
theorem shift_vote (w : Word) (i j : Nat) : vote (i+1) (j+1) (shift w) = vote i j w := by
  simp [vote,shift_pos]
theorem pad_ban (d : Word) (n : Nat) : Absent [0] ((pad d).drop (n+1)) := by
  intro i m
  have h : i = 0 := by simpa using m
  subst i
  change 0 ∉ (d.map raiseCode).drop n
  intro b
  have v := List.mem_of_mem_drop b
  simp [raiseCode] at v
theorem pad_total (d : Word) (f : Word → Int) :
    total (orders (pad d)) f = total (orders d) (f ∘ shift) := by
  rw [← mass_map,mass_perm ((pad_orders d).symm.map _),List.map_map,mass_map]
end Insert
end

section
namespace Insert.Tariff
open Tercio Cover
def zero : Tariff := ⟨fun _ => 0,fun _ _ => 0,fun _ => 0,0⟩
def join (f g : Tariff) : Tariff :=
  ⟨fun p => f.rate p + g.rate p,fun p i => f.edge p i + g.edge p i,
   fun p => f.mark p + g.mark p,f.fixed + g.fixed⟩
def mul (c : Int) (f : Tariff) : Tariff :=
  ⟨fun p => c*f.rate p,fun p i => c*f.edge p i,fun p => c*f.mark p,c*f.fixed⟩
def base (c : Int) (r : Nat → Int) : Tariff :=
  ⟨r,fun _ _ => 0,fun _ => 0,c⟩
theorem zero_fees (n p : Nat) (w : Word) : zero.fees n p w = 0 := by
  induction w generalizing p with
  | nil => rfl
  | cons i l ih => simp only [fees,ih];simp [zero]
theorem zero_bill (n : Nat) (w : Word) : zero.bill n w = 0 := by
  simp only [bill,zero_fees];rfl
theorem join_fees (f g : Tariff) (n p : Nat) (w : Word) :
    (join f g).fees n p w = f.fees n p w + g.fees n p w := by
  induction w generalizing p with
  | nil => rfl
  | cons i l ih =>
    simp only [fees,ih];simp only [join]
    split <;> omega
theorem join_bill (f g : Tariff) (n : Nat) (w : Word) :
    (join f g).bill n w = f.bill n w + g.bill n w := by
  simp only [bill,join_fees];simp only [join];omega
theorem mul_fees (c : Int) (f : Tariff) (n p : Nat) (w : Word) :
    (mul c f).fees n p w = c*f.fees n p w := by
  induction w generalizing p with
  | nil => simp [fees]
  | cons i l ih =>
    simp only [fees,ih];simp only [mul]
    split <;> simp only [Int.mul_add]
theorem mul_bill (c : Int) (f : Tariff) (n : Nat) (w : Word) :
    (mul c f).bill n w = c*f.bill n w := by
  simp only [bill,mul_fees];simp only [mul,Int.mul_add]
variable {α : Type}
def mix (F : α → Tariff) : List (Nat × α) → Tariff
  | [] => zero
  | (k,i)::l => join (mul k (F i)) (mix F l)
theorem mixture (F : α → Tariff) (l : List (Nat × α))
    (d : Word) (n : Nat)
    (bounds : ∀ a ∈ l, total (orders d) ((F a.2).bill n) ≤ 0) :
    total (orders d) ((mix F l).bill n) ≤ 0 := by
  induction l with
  | nil =>
    rw [mix,total_zero _ (zero_bill _)]
  | cons a l ih =>
    obtain ⟨k,i⟩ := a
    have e : (mix F ((k,i)::l)).bill n =
        fun w => k*(F i).bill n w + (mix F l).bill n w := by
      funext w
      rw [mix,join_bill,mul_bill]
    rw [e,total_add,total_mul]
    have left := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k)
      (bounds (k,i) (by simp))
    have right := ih (fun a h => bounds a (by simp [h]))
    exact Int.add_nonpos left right
end Insert.Tariff
end

section
namespace Insert.Tariff
open Tercio Cover
structure Saved (α : Type) where
  data : Array (Option α)
  original : Nat → α
variable {α : Type}
def remember (n : Nat) (keys : Word) (f : Nat → α) : Saved α :=
  let v := keys.foldl (fun (t : Array (Option α)) i => t.setIfInBounds i (some (f i)))
    (Array.replicate n none)
  ⟨v,f⟩
def Saved.get (s : Saved α) (j : Nat) : α :=
  match s.data[j]? with
  | some (some a) => a
  | _ => s.original j
private theorem kept (l : Word) (f : Nat → α) (a : Array (Option α))
    (p : ∀ i x, a[i]? = some (some x) → x = f i) :
    ∀ i x, (l.foldl (fun (t : Array (Option α)) j => t.setIfInBounds j (some (f j))) a)[i]? =
      some (some x) → x = f i := by
  induction l generalizing a with
  | nil => exact p
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    intro i x e
    rw [Array.getElem?_setIfInBounds] at e
    split at e
    · next eq =>
      subst j
      split at e
      · exact (Option.some.inj (Option.some.inj e)).symm
      · contradiction
    · exact p i x e
@[simp] theorem remember_get (n : Nat) (keys : Word) (f : Nat → α) :
    (remember n keys f).get = f := by
  funext i
  have inv : ∀ j x, (remember n keys f).data[j]? = some (some x) → x = f j := by
    apply kept
    intro j x
    rw [Array.getElem?_replicate];split <;> simp
  unfold Saved.get
  split
  · next a e => exact inv i a e
  · rfl
def assemble {n : Nat} (F : Tariff) (r s : Saved Int) (e : Saved (Bank n Int)) :
    Tariff :=
  ⟨r.get,fun p i => if h : i < n then (e.get p).get ⟨i,h⟩ else F.edge p i,s.get,F.fixed⟩
def memo (d : Word) (F : Tariff) : Tariff :=
  let m := 2 ^ d.length
  let keys := ideals d
  let r := remember m keys F.rate
  let s := remember m keys F.mark
  let e := remember m keys (fun p => cache (fun i : Fin d.length => F.edge p i.val))
  assemble F r s e
theorem memo_eq (d : Word) (F : Tariff) : memo d F = F := by
  simp only [memo,assemble,remember_get,cache_eq]
  have h : (fun p i => if _h : i < d.length then
      F.edge p (Fin.mk i _h : Fin d.length).val else F.edge p i) = F.edge := by
    funext p i
    split <;> rfl
  rw [h]
end Insert.Tariff
end

section
namespace Insert.Census
open Cover Tercio
inductive Atom where
  | height (i : Nat)
  | vote (i j : Nat)
  | successor (i : Nat)
  | gap (i j : Nat)
  | nested (i j : Nat)
  | both (i j : Nat)
  | wait (i j k : Nat)
  | slope (i j : Nat)
  | late (C j : Nat)
  deriving Repr, DecidableEq
abbrev Weights := List (Nat × Atom)
structure Scene where
  stem : Word
  request : Request
namespace Scene
variable (s : Scene)
def aug : Bool := s.request.need.contains 0
def extra : Nat := if s.aug then 1 else 0
def codes : Word := if s.aug then pad s.stem else s.stem
def bans : Word := if s.aug then [0] else s.request.ban
def live : Bool := s.aug || s.request.ban.contains 0
def fits (d : Word) : Prop :=
  ∃ us, d = s.stem ++ us ∧ us ≠ [] ∧ Fits s.request us
def earlier (i : Nat) : Nat := s.codes.getD i 0
def eligible (i : Nat) : Bool := decide (s.extra ≤ i ∧ i < s.codes.length)
def pair (i j : Nat) : Bool := s.eligible i && s.eligible j && decide (i < j)
def parallel (i j : Nat) : Bool := s.pair i j && !(s.earlier j).testBit i
def after (i : Nat) : Word :=
  (List.range s.codes.length).filter (fun j => (s.earlier j).testBit i)
def available : Atom → Bool
  | .height i => s.eligible i
  | .vote i j | .slope i j | .both i j => s.parallel i j
  | .wait i j k => s.parallel i j && (k == i || k == j)
  | .successor i => s.eligible i && !(s.after i).isEmpty
  | .gap i j => s.pair i j
  | .nested i j => s.parallel i j && sub (s.earlier j) (s.earlier i)
  | .late c j => !s.aug && s.request.need.contains c &&
      decide (0 < c ∧ c < 2 ^ (s.codes.length-1) ∧ 1 ≤ j ∧ j ≤ s.codes.length)
def ceiling (a b : Int) : Int := -((-a) / b)
def offset (i : Nat) : Int :=
  ceiling (30000 * (20000*(i:Int)+60948)) 27345
def heightCap (i : Nat) : Int :=
  let j := i+1-s.extra
  let direct := 30000*(j:Int)+50640
  if s.aug then 30000 + min direct (offset j)
  else if s.stem.count 0 = 2 ∧ i = 0 then 45000 else direct
def spacing (k : Nat) : Int :=
  max (20000*(k:Int)) (max (22500*(k:Int)-5000) (30000*(k:Int)-101280))
def lag (p i : Nat) : Int := if p.testBit i then 0 else 1
def missing (p c : Nat) : Int := if sub c p then 0 else 1
def waiting (p i : Nat) : Int := lag p i - missing p (s.earlier i)
def between (i j : Nat) : Nat :=
  (List.range s.codes.length).countP (fun k =>
    (s.earlier i).testBit k && sub (s.earlier j) (s.earlier k))
def voteFee (i j : Nat) : Tariff :=
  ⟨fun _ => 0,fun p a => if a == j && !p.testBit i then 1 else 0,fun _ => 0,0⟩
def diff (i j : Nat) (p : Nat) : Int := 30000*(lag p i-lag p j)
def multiplicity (c j : Nat) : Int :=
  let d := j - (List.range s.codes.length).countP (fun k => c.testBit k)
  if d < 3 then 0 else 25000*((d:Int)+3)
def correction (c j p : Nat) : Int :=
  let k := s.multiplicity c j
  if k = 0 then 0 else
  if !sub c p then k else
  if !p.testBit (s.codes.length-1) then 0 else
  let words := blocks s.codes s.codes.length 0 p
  let bad := words.countP fun u =>
    !sub c (carry 0 (u.takeWhile (fun i => i != s.codes.length-1)))
  ceiling (k*(bad:Int)) words.length
def rateRow : Atom → Tariff
  | .height i =>
    .base (-s.heightCap i) (fun p => 30000*lag p i)
  | .vote i j =>
    .join (.mul 90000 (voteFee i j)) (.base (-30000) (fun _ => 0))
  | .successor i =>
    .base 0 (fun p =>
      30000*(lag p i + s.waiting p i -
        (if (s.after i).any (fun j => p.testBit j) then 0 else 1)))
  | .gap i j =>
    .base (spacing (j-i)) (diff i j)
  | .nested i j =>
    .base (10000+7500*(s.between i j:Int))
      (fun p => diff i j p + 7500*(lag p i - missing p (s.earlier j)))
  | .both i j =>
    .base 11610 (fun p => diff i j p + 2205*(s.waiting p i + s.waiting p j))
  | .wait i j k =>
    .base 13590 (fun p => diff i j p + 2814*s.waiting p k)
  | .slope i j =>
    .join (.base 70000 (diff i j)) (.mul (-150000) (voteFee i j))
  | .late c j =>
    ⟨fun p => 30000*lag p (j-1) - 8059*missing p c,fun _ _ => 0,
      fun p => -s.correction c j p,-offset j⟩
def error : Atom → Int
  | .height i =>
    if s.aug then 300 else if s.stem.count 0 = 2 ∧ i = 0 then 3 else 0
  | .vote .. => 3
  | .gap i j => 8*((j-i : Nat) : Int)
  | .nested .. => 100
  | .slope .. => 1
  | .late .. => 300
  | _ => 0
def due : Weights → Int
  | [] => 0
  | (k,a)::l => (k:Int) * (3 * s.error a) + due l
def discount (w : Weights) : Int := (-s.due w) / 10000
def formula (w : Weights) : Tariff :=
  Tariff.memo s.codes (Tariff.join (.base (s.discount w) (fun _ => 0)) (Tariff.mix s.rateRow w))
def valid (w : Weights) : Bool :=
  s.live && decide (s.stem.length ≤ 12) && w.all (fun a => s.available a.2)
end Scene
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
def arrange (d ban : Word) (f : Tariff) : Σ m, Plan m :=
  let ids := ideals d
  let allowed := ids.filter (fun i => !(ban.contains i))
  let a := (ids.filter (fun p => allowed.any (fun k => sub k p))).toArray
  ⟨a.size - 1,d,ban,f,fun i => a.getD i.val 0⟩
namespace Scene
variable (s : Scene)
def ambient (d : Word) : Word := if s.aug then pad d else d
def test (t : Nat) (w : Weights) : Bool :=
  s.valid w && (arrange s.codes s.bans (s.formula w)).2.accepts t
variable {d : Word}
theorem order (t : Topological d) : Topological (s.ambient d) := by
  unfold ambient
  split
  · exact pad_order t
  · exact t
theorem first (h : s.fits d) : (s.ambient d).take s.codes.length = s.codes := by
  obtain ⟨us,rfl,_,_⟩ := h
  cases b : s.aug
  · simp [codes,ambient,b]
  · have a : pad (s.stem ++ us) = pad s.stem ++ us.map raiseCode := by simp [pad]
    simp [codes,ambient,b,a]
theorem absent (h : s.fits d) : Absent s.bans ((s.ambient d).drop s.codes.length) := by
  cases b : s.aug
  · obtain ⟨us,rfl,_,a,_⟩ := h
    simpa [codes,bans,ambient,b] using a
  · simpa [codes,bans,ambient,b] using pad_ban d s.stem.length
theorem gain (t : Topological d) (h : s.fits d) {fuel : Nat} {w : Weights}
    (pass : s.test fuel w = true) :
    0 < total (orders (s.ambient d)) ((s.formula w).bill s.codes.length) := by
  rw [test,Bool.and_eq_true] at pass
  exact Plan.positive _ pass.2 (s.order t) (s.first h) (s.absent h)
end Scene
def Estimates (d : Word) : Prop :=
  ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d →
    ∀ a : Atom, s.available a = true →
      10000 * total (orders (s.ambient d)) ((s.rateRow a).bill s.codes.length) ≤
        (3 * s.error a) * ((orders (s.ambient d)).length : Int)
theorem Scene.sum_due (s : Scene) (w : Weights) (l : List Word)
    (bounds : ∀ a ∈ w, 10000 * total l ((s.rateRow a.2).bill s.codes.length) ≤
                  (3 * s.error a.2) * (l.length : Int)) :
    10000 * total l ((Tariff.mix s.rateRow w).bill s.codes.length) ≤
      s.due w * (l.length : Int) := by
  induction w with
  | nil => simp only [Tariff.mix,total_zero _ (Tariff.zero_bill _),due]; omega
  | cons a w ih =>
    obtain ⟨k,i⟩ := a
    have e : (Tariff.mix s.rateRow ((k,i)::w)).bill s.codes.length =
        fun x => k*(s.rateRow i).bill s.codes.length x +
                 (Tariff.mix s.rateRow w).bill s.codes.length x := by
      funext x
      rw [Tariff.mix,Tariff.join_bill,Tariff.mul_bill]
    have b := Int.mul_le_mul_of_nonneg_left (bounds (k,i) (by simp)) (Int.natCast_nonneg k)
    have c := ih (fun a h => bounds a (by simp [h]))
    rw [e,total_add,total_mul,due,Int.mul_add,Int.mul_left_comm,Int.add_mul,Int.mul_assoc]
    exact Int.add_le_add b c
theorem constant_bill (z : Int) (n : Nat) (l : List Word) :
    total l ((Tariff.base z (fun _ => 0)).bill n) = z * (l.length:Int) := by
  have eq (w : Word) : (Tariff.base z (fun _ => 0)).bill n w = z := by
    have e (p : Nat) : (Tariff.base z (fun _ => 0)).fees n p w = 0 := by
      induction w generalizing p with
      | nil => rfl
      | cons i l ih => simp only [Tariff.fees,ih]; simp [Tariff.base]
    simp only [Tariff.bill,e];simp [Tariff.base]
  induction l with
  | nil => simp [total]
  | cons i l ih => rw [total,eq,ih];simp [Int.mul_add,Int.add_comm]
theorem Scene.exclude {d : Word} (s : Scene) (t : Topological d) (h : s.fits d)
    (u : Estimates d) {fuel : Nat} {w : Weights} (pass : s.test fuel w = true) : False := by
  have above := s.gain t h pass
  rw [Scene.formula,Tariff.memo_eq] at above
  simp only [Scene.test,Scene.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  let l := orders (s.ambient d)
  have low := s.sum_due w l
    (fun v b => u s pass.1.1.1 pass.1.1.2 h v.2 (pass.1.2 v b))
  have rounded : 10000 * s.discount w ≤ -s.due w := by unfold discount; omega
  have smaller := Int.mul_le_mul_of_nonneg_right rounded (Int.natCast_nonneg l.length)
  rw [Int.mul_assoc,Int.neg_mul] at smaller
  have split (f g : Tariff) :
      total l ((Tariff.join f g).bill s.codes.length) =
      total l (f.bill s.codes.length) + total l (g.bill s.codes.length) := by
    rw [← total_add]
    exact total_congr _ (Tariff.join_bill f g _)
  rw [split,constant_bill] at above
  omega
end Insert.Census
end

section
namespace Cover
def Crosses (d : List Nat) (k : Nat) : Prop :=
  ∃ (i j : Nat) (hj : j < d.length), i < k ∧ k ≤ j ∧ d[j].testBit i = false
theorem after_one {d : List Nat} (t : Topological d) (c : Crosses d 1) :
    0 ∈ d.drop 1 := by
  apply Classical.byContradiction
  intro no
  have above (i : Nat) (hi : i < d.length) (b : 1 ≤ i) : d[i].testBit 0 = true := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have nz : d[i] ≠ 0 := by
        intro e
        apply no
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
        exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_drop]; omega,
          List.getElem_drop.trans e⟩
      have someBit : ∃ j, d[i].testBit j = true := by
        apply Classical.byContradiction
        intro h
        apply nz
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.zero_testBit]
        cases w : d[i].testBit j with
        | false => rfl
        | true => exact False.elim (h ⟨_,w⟩)
      obtain ⟨j,bj⟩ := someBit
      by_cases a : j = 0
      · exact a ▸ bj
      have before : j < i := by
        by_cases q : j < i
        · exact q
        · have u := Nat.lt_of_lt_of_le (t.earlier i hi)
              (Nat.pow_le_pow_right (by decide) (by omega : i ≤ j))
          rw [Nat.testBit_lt_two_pow u] at bj
          contradiction
      have hj := Nat.lt_trans before hi
      exact t.transitive _ hj _ hi bj 0 (ih _ before hj (by omega))
  obtain ⟨i,j,hj,u,b,v⟩ := c
  rw [show i = 0 by omega,above _ hj b] at v
  contradiction
theorem after_three {d : List Nat} (c : Crosses d 3) : NoCut d := by
  obtain ⟨i,j,hj,u,b,v⟩ := c
  refine ⟨_,grab _ b hj,?_⟩
  intro e
  have t := congrArg (fun x : Nat => x.testBit i) e
  simp only [Nat.testBit_and,v,Bool.false_and] at t
  have f : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases f with rfl|rfl|rfl <;> contradiction
end Cover
end

section
namespace Insert.Census
open Cover
def Exhaustion : Prop := ∀ {d : Word}, Topological d → 13 ≤ d.length →
    Crosses d 1 → UniqueChild d → Estimates d → False
end Insert.Census
end

section
namespace Gap
open Cover Tercio Insert
variable {d u w : Word} {k p j : Nat}
theorem early_word (v : WordOK d p w) (a : j ∈ w) :
    ∃ r : Word, WordOK d (put p j) r ∧ r.length + 1 = w.length ∧
                   r.insertIdx (w.idxOf j) j = w := by
  induction w generalizing p with
  | nil => simp at a
  | cons i l ih =>
    obtain ⟨b,off,inside,h⟩ := legal_cons.mp v
    by_cases hj : i = j
    · subst i
      exact ⟨l,h,rfl,by simp⟩
    obtain ⟨r,z,t,g⟩ := ih h (by simpa [Ne.symm hj] using a)
    have c : put (put p i) j = put (put p j) i := by
      unfold put
      rw [Nat.or_assoc,Nat.or_comm (2^i),← Nat.or_assoc]
    rw [c] at z
    refine ⟨i::r,legal_cons.mpr ⟨b,?_,?_,z⟩,by simp [t],?_⟩
    · simp [put_bit,off,Ne.symm hj]
    · apply included.mpr
      intro q m
      simp [put_bit,included.mp inside q m]
    · simp [List.idxOf_cons,hj,g]
theorem part_count (l : List Word) (f : Word → Bool) :
    (l.filter f).length + (l.filter fun r => !f r).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases a : f i <;> simp [a] <;> omega
theorem attach_len (v : List Word) (j : Nat) (s : Word) :
    (s.flatMap fun i => v.map (fun r => r.insertIdx i j)).length = s.length * v.length := by
  induction s with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,
                             List.length_cons,Nat.succ_mul,Nat.add_comm]
def atMost (d : Word) (i m : Nat) : Prop :=
  total (orders d) (fun w => (w.idxOf i:Int)+1) ≤ (m:Int) * ((orders d).length:Int)
theorem tail (l : List Word) (j L : Nat) :
    ((L*((l.filter (fun w => decide (L ≤ w.idxOf j))).length) : Nat):Int) ≤
      total l (fun w => (w.idxOf j:Int)+1) := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [total,List.filter_cons]
    split
    · rename_i h
      rw [List.length_cons,Nat.mul_succ]
      simp only [decide_eq_true_eq] at h
      omega
    · omega
theorem force_general (L : Nat) (v : j < d.length) (h : j ∉ u)
    (emb : ∀ r ∈ words d (k+1) p, u ++ r ∈ orders d)
    (cost : atMost d j 37) :
    L * count d (k+1) p ≤ L * (L * count d k (put p j)) + 37 * count d d.length 0 := by
  let l := words d (k+1) p
  let f (r : Word) := decide (r.idxOf j < L)
  let a := words d k (put p j)
  let xs := (List.range L).flatMap (fun i => a.map fun r => r.insertIdx i j)
  have ss : l.filter f ⊆ xs := by
    intro w m
    obtain ⟨g,b⟩ := List.mem_filter.mp m
    obtain ⟨e,z⟩ := mem_words.mp g
    have mem : j ∈ w := (List.mem_append.mp (every_index (emb w g) v)).resolve_left h
    obtain ⟨r,s,t,c⟩ := early_word z mem
    exact List.mem_flatMap.mpr ⟨w.idxOf j, List.mem_range.mpr (of_decide_eq_true b),
      List.mem_map.mpr ⟨r, mem_words.mpr ⟨by omega,s⟩,c⟩⟩
  have early := List.Nodup.length_le_of_subset ((nodup_words _ _ _).filter f) ss
  have xn : xs.length = L * count d k (put p j) := by
    simp only [xs,a,attach_len,List.length_range,length_words]
  rw [xn] at early
  let b := l.filter fun r => !f r
  let y := (orders d).filter fun w => decide (L ≤ w.idxOf j)
  have nd : (b.map (u ++ ·)).Nodup :=
    List.Pairwise.map _ (fun _ _ g e => g (List.append_cancel_left e))
      ((nodup_words _ _ _).filter _)
  have z : b.map (u ++ ·) ⊆ y := by
    intro w m
    obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
    obtain ⟨good,ht⟩ := List.mem_filter.mp g
    refine List.mem_filter.mpr ⟨emb r good,?_⟩
    simp only [f,Bool.not_eq_true',decide_eq_false_iff_not] at ht
    simp only [List.idxOf_append,h,ite_false,decide_eq_true_eq]
    omega
  have late := nd.length_le_of_subset z
  rw [List.length_map] at late
  have low : (↑(L*y.length) : Int) ≤ _ := Int.le_trans (tail (orders d) j L) cost
  have a1 := Nat.mul_le_mul_left L early
  have a2 := Nat.mul_le_mul_left L late
  have eq : (l.filter f).length + b.length = count d (k+1) p :=
    (part_count l f).trans (length_words _ _ _)
  rw [← eq,Nat.mul_add,← length_orders]
  exact Nat.add_le_add a1 (Nat.le_trans a2 (by omega))
end Gap
end

section
namespace Gap
open Cover Tercio Insert
variable {d u w s : Word} {k p j : Nat}
def Rare (d : Word) : Prop :=
  ∀ i j, i < j → j < d.length →
    300000000 * (orders d).countP (vote i j) ≤ 100000003 * (orders d).length
def Early (d : Word) : Prop :=
  ∀ j (v : j < d.length), d[j] < 8 → atMost d j 37
theorem cheap (c : Early (opening s)) (small : p < 8) (m : p ∈ s)
    (u : Word) (low : ∀ i ∈ u, i < 3)
    (emb : ∀ r ∈ words (opening s) (k+1) p, u ++ r ∈ orders (opening s)) :
    256 * count (opening s) (k+1) p ≤
      65536 * step p (count (opening s) k) 3 s + 37 * count (opening s) (s.length+3) 0 := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp m
  have v : 3+i < (opening s).length := by simp [opening]; omega
  have same : (opening s)[3+i] = p := by rw [List.getElem_drop' v];exact e
  have co := c (3+i) v (by rwa [same])
  have off : p.testBit (3+i) = false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show p < 2 ^ 3 from small)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 3 i)))
  have ge := step_ge p (count (opening s) k) s 3 i hi off (by rw [e];simp)
  have cost := force_general 256 v (fun h => by have := low _ h;omega) emb co
  change _ ≤ _ + 37 * count (opening s) (s.length+3) 0 at cost
  omega
theorem start2 (w : Word) (h : w ∈ words (opening s) (s.length+2) 2) :
    [1] ++ w ∈ orders (opening s) := by
  obtain ⟨e,b⟩ := mem_words.mp h
  exact mem_words.mpr ⟨by simp [e,opening],legal_cons.mpr ⟨by simp [opening],rfl,by simp +decide [opening],b⟩⟩
theorem start12 (w : Word) (h : w ∈ words (opening s) (s.length+1) 3) :
    [0,1] ++ w ∈ orders (opening s) := by
  obtain ⟨e,b⟩ := mem_words.mp h
  exact mem_words.mpr ⟨by simp [e,opening],legal_cons.mpr ⟨by simp [opening],rfl,by simp [opening],
    legal_cons.mpr ⟨by simp [opening],rfl,by simp +decide [opening],b⟩⟩⟩
theorem start13 (w : Word) (h : w ∈ words (opening s) (s.length+1) 5) :
    [0,2] ++ w ∈ orders (opening s) := by
  obtain ⟨e,b⟩ := mem_words.mp h
  exact mem_words.mpr ⟨by simp [e,opening],legal_cons.mpr ⟨by simp [opening],rfl,by simp [opening],
    legal_cons.mpr ⟨by simp [opening],rfl,by simp +decide [opening],b⟩⟩⟩
def Few (d : Word) : Prop :=
  ∀ i j, i < j → j < d.length →
    300000000 * invCount d i j d.length 0 ≤ 100000003 * count d d.length 0
theorem few {d} (v : Rare d) : Few d := by
  simpa only [Rare,votes_orders,length_orders,Few] using v
theorem left_minor {tail : List Nat} (q : Few (opening tail)) :
    300000000 * count (opening tail) (tail.length+2) 2 ≤
      100000003 * count (opening tail) (tail.length+3) 0 := by
  have a := q 0 1 (by decide) (by simp [opening])
  change 300000000 * invCount (opening tail) 0 1 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 0 = false by decide, show Nat.testBit 0 1 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 0 1 (tail.length+2) 2 =
      count (opening tail) (tail.length+2) 2 := by rw [invCount]; rfl
  rw [e] at a
  change _ ≤ 100000003 * count (opening tail) (tail.length+3) 0 at a
  omega
theorem right_minor {tail : List Nat} (q : Few (opening tail)) :
    300000000 * count (opening tail) (tail.length+1) 5 ≤
      100000003 * count (opening tail) (tail.length+3) 0 := by
  have a := q 1 2 (by decide) (by simp [opening])
  change 300000000 * invCount (opening tail) 1 2 (tail.length+3) 0 ≤ _ at a
  rw [invCount] at a
  simp only [show Nat.testBit 0 1 = false by decide, show Nat.testBit 0 2 = false by decide,
    Bool.false_eq_true, ite_false, mass0] at a
  have e : invCount (opening tail) 1 2 (tail.length+2) 1 =
      step 1 (invCount (opening tail) 1 2 (tail.length+1)) 0 (opening tail) := by
    rw [invCount]; rfl
  rw [e, mass1] at a
  have f : invCount (opening tail) 1 2 (tail.length+1) 5 =
      count (opening tail) (tail.length+1) 5 := by rw [invCount]; rfl
  rw [f] at a
  change _ ≤ 100000003 * count (opening tail) (tail.length+3) 0 at a
  omega
end Gap
end

section
namespace Gap
open Cover Tercio Insert Insert.Census
theorem small_error (n a b c e : Nat) (all : a+b+c=n) (sum : b+e=a)
    (left : 300000000*a ≤ 100000003*n) (right : 300000000*c ≤ 100000003*n) :
    300000000*a ≥ 99999994*n ∧ 300000000*b ≥ 99999994*n ∧
    300000000*c ≥ 99999994*n ∧ 100000000*e ≤ 3*n ∧
    100000000*b ≤ 100000000*c+3*n ∧ 100000000*c ≤ 100000000*b+3*n := by
  omega
theorem expense (n x e : Nat) (pos : 0 < n) (large : 300000000*x ≥ 99999994*n)
    (cheap : 256*x ≤ 65536*e+37*n) : 3*n < 100000000*e := by omega
theorem unique {d : Word} (top : Topological d) (cross : Crosses d 3)
    (rare : Rare d) (early : Early d) : UniqueChild d := by
  intro s eq a b
  subst d
  let d := opening s
  let n := s.length
  have t : Topological d := top
  have cost : Early d := early
  have q : Few d := few rare
  have pos : 0 < count d (n+3) 0 :=
    count_pos t (by rw [pop_zero]; exact Nat.le_refl _)
  have z0 := step_zero 0 (count d (n+2)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    exact a (by rwa [← show c = 0 by omega]))
  have z1 := step_zero 1 (count d (n+1)) 3 (tail := s) (by
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 := by omega
    grind)
  have u : count d (n+3) 0 = count d (n+2) 1 + count d (n+2) 2 := by
    rw [count]
    exact (mass0 s _).trans (by rw [z0,Nat.add_zero])
  have v : count d (n+2) 1 = count d (n+1) 3 + count d (n+1) 5 := by
    rw [count]
    exact (mass1 s _).trans (by rw [z1,Nat.add_zero])
  have f : count d (n+1) 3 + step 2 (count d (n+1)) 3 s = count d (n+2) 2 :=
    (mass2 s _).symm
  obtain ⟨aa,ab,ac,ae,bc,cb⟩ := small_error (count d (n+3) 0) (count d (n+2) 2)
    (count d (n+1) 3) (count d (n+1) 5) (step 2 (count d (n+1)) 3 s) (by rw [u,v];omega) f
    (left_minor q) (right_minor q)
  have z2 : 2 ∉ s := by
    intro m
    have l := cheap cost (by decide : 2 < 8) m [1] (by simp) (start2 (s:=s))
    exact Nat.not_lt_of_ge ae (expense _ _ _ pos aa l)
  have subs3 : 3 ∈ s → 5 ∈ s := by
    intro m
    have l := cheap cost (by decide : 3 < 8) m [0,1] (by simp) (start12 (s:=s))
    have pay := expense _ _ (step 3 (count d n) 3 s) pos ab l
    have r : step 5 (count d n) 3 s ≠ 0 := by
      have g : count d (n+1) 3 = count d n 7 + step 3 (count d n) 3 s := mass3 s _
      have h : count d (n+1) 5 = count d n 7 + step 5 (count d n) 3 s := mass5 s _
      omega
    apply Classical.byContradiction
    intro no
    apply r
    apply step_zero
    intro c hc he
    have := step_small he
    have v := no_four_six t hc
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 5 := by omega
    have m : c ≠ 2 := fun w => by rw [w] at he; contradiction
    have o : c ≠ 3 := fun w => by rw [w] at he; contradiction
    grind
  have subs5 : 5 ∈ s → 3 ∈ s := by
    intro m
    have l := cheap cost (by decide : 5 < 8) m [0,2] (by simp) (start13 (s:=s))
    have pay := expense _ _ (step 5 (count d n) 3 s) pos ac l
    have r : step 3 (count d n) 3 s ≠ 0 := by
      have g : count d (n+1) 3 = count d n 7 + step 3 (count d n) 3 s := mass3 s _
      have h : count d (n+1) 5 = count d n 7 + step 5 (count d n) 3 s := mass5 s _
      omega
    apply Classical.byContradiction
    intro no
    apply r
    apply step_zero
    intro c hc he
    have := step_small he
    have k : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    grind
  rcases extra_code t (after_three cross) a b z2 with m|m
  · exact ⟨z2,m,subs3 m⟩
  · exact ⟨z2,subs5 m,m⟩
theorem contradiction (yes : Insert.Census.Exhaustion)
    {d : Word} (t : Topological d) (long : 13 ≤ d.length)
    (a : Crosses d 1) (b : Crosses d 3) (q : Rare d) (e : Early d) (u : Estimates d) :
    False := yes t long a (unique t b q e) u
end Gap
end

section
namespace Insert.Census
open Cover Tercio
abbrev Payload := Request × Weights
inductive Tree where
  | reserve
  | leaf (n : Node) (rows : List Payload)
  | split (cs : List Tree)
namespace Tree
def bare : Nat → Tree → Cover.Plan
  | 0, _ => .reserve
  | _+1, .reserve => .reserve
  | _+1, .leaf n rows => .leaf n (rows.map Prod.fst)
  | h+1, .split cs => .split (cs.map (bare h))
def checked (fuel : Nat) : Nat → Tree → Bool
  | 0, _ => false
  | _+1, .reserve => true
  | _+1, .leaf n rows => rows.all (fun a => (Scene.mk n.d a.1).test fuel a.2)
  | h+1, .split cs => cs.all (checked fuel h)
theorem found {p : Tree} {h fuel : Nat} {n : Node} {r : Request}
    (b : checked fuel h p = true) (m : Found n r (bare h p)) :
    ∃ w, (Scene.mk n.d r).test fuel w = true := by
  induction h generalizing p with
  | zero => contradiction
  | succ h ih =>
    cases p with
    | reserve =>
      rw [bare] at m
      cases m
    | leaf v rs =>
      rw [bare] at m
      cases m with
      | here a =>
        obtain ⟨⟨j,w⟩,q,e⟩ := List.mem_map.mp a
        change j = r at e
        subst j
        rw [checked,List.all_eq_true] at b
        have proof := b (r,w) q
        exact ⟨w,proof⟩
    | split cs =>
      rw [bare] at m
      cases m with
      | child a k =>
        obtain ⟨c,q,rfl⟩ := List.mem_map.mp a
        rw [checked,List.all_eq_true] at b
        exact ih (p:=c) (b c q) k
def test (p : Tree) (fuel h : Nat) (k : Kind) : Bool :=
  Cover.verify h k (root k) (p.bare h) && p.checked fuel h
theorem passed {p : Tree} {fuel h : Nat} {k : Kind} (a : p.test fuel h k = true) :
    Covers h k (p.bare h) ∧ p.checked fuel h = true := by
  rw [test,Bool.and_eq_true] at a
  exact ⟨root_sound a.1,a.2⟩
theorem impossible {p : Tree} {h fuel : Nat} {d : Word} {k : Kind}
    (t : Topological d) (u : Estimates d) (b : checked fuel h p = true)
    (e : Applies k (bare h p) d) : False := by
  obtain ⟨n,r,us,f,eq,nonempty,_,fits⟩ := e
  obtain ⟨w,rw⟩ := found b f
  exact (Scene.mk n.d r).exclude t ⟨us,eq,nonempty,fits⟩ u rw
end Tree
structure Forest where
  minima : Tree
  one : Tree
  many : Tree
namespace Forest
def accepts (F : Forest) (fuel : Nat) : Bool :=
  F.minima.test fuel 12 .minima &&
  F.one.test fuel 10 .one &&
  F.many.test fuel 10 .many
theorem exclude {F : Forest} {fuel : Nat} (yes : F.accepts fuel = true)
    {d : Word} (t : Topological d) (long : 13 ≤ d.length)
    (a : Crosses d 1) (special : UniqueChild d) (u : Estimates d) : False := by
  simp only [accepts,Bool.and_eq_true] at yes
  obtain ⟨m,ma⟩ := Tree.passed yes.1.1
  obtain ⟨o,oa⟩ := Tree.passed yes.1.2
  obtain ⟨v,va⟩ := Tree.passed yes.2
  rcases combine m o v _ t (after_one t a) long special with x|x|x
  · exact Tree.impossible t u ma x
  · exact Tree.impossible t u oa x
  · exact Tree.impossible t u va x
end Forest
end Insert.Census
end

section
namespace Insert
open Cover
open Tercio
def addName (n p x : Nat) : Nat := if x < n then put p x else p
theorem addName_bit {n i : Nat} (h : i < n) (p x : Nat) :
    (addName n p x).testBit i = (p.testBit i || decide (x = i)) := by
  by_cases e : x < n
  · rw [addName,if_pos e,put_bit]
  · simp [addName,e,show x ≠ i by omega]
def lag (p i : Nat) (w : Word) : Int :=
  if p.testBit i then 0 else
    if i ∈ w then (w.idxOf i : Int) + 1 else (w.length : Int)
def inv (p i j : Nat) (w : Word) : Int :=
  if p.testBit i = false ∧ p.testBit j = false ∧ vote i j w = true then 1 else 0
def pos (w : Word) (i : Nat) : Int := (w.idxOf i : Int) + 1
def inversion (w : Word) (i j : Nat) : Int := if vote i j w then 1 else 0
theorem lag_cons {n i : Nat} (h : i < n) (p x : Nat) (w : Word) :
    lag p i (x::w) = (if p.testBit i then 0 else 1) + lag (addName n p x) i w := by
  rw [lag,lag,addName_bit h]
  cases a : p.testBit i
  · by_cases e : x = i
    · simp [e]
    · simp only [List.mem_cons, idxOf_cons_eq, e, Ne.symm e, false_or,
        List.length_cons, Bool.false_eq_true, ite_false, decide_false, Bool.or_false,
        Int.natCast_succ]
      split <;> omega
  · simp
theorem inv_cons {n i j : Nat} (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (p x : Nat) (w : Word) :
    inv p i j (x::w) =
      (if x = j ∧ p.testBit i = false ∧ p.testBit j = false then 1 else 0) +
      inv (addName n p x) i j w := by
  rw [inv,inv,addName_bit hi,addName_bit hj]
  by_cases u : x = i
  · subst x
    simp [vote,ne]
  by_cases v : x = j
  · subst x
    simp [vote,List.idxOf_cons,Ne.symm ne]
  simp [vote,List.idxOf_cons,u,v]
theorem lag_shift {d w : Word} (h : w ∈ orders d) (i : Nat) (a : i < d.length) :
    lag 1 (i+1) (w.map Nat.succ) = pos w i := by
  have v := shift_pos w i
  rw [shift,List.idxOf_cons] at v
  have m : i+1 ∈ w.map Nat.succ := List.mem_map.mpr ⟨i,every_index h a,rfl⟩
  have off : Nat.testBit 1 (i+1) = false := by rw [Nat.testBit_succ]; simp
  simp [lag,off,m,pos]
  simpa using v
theorem inv_shift (w : Word) (i j : Nat) :
    inv 1 (i+1) (j+1) (w.map Nat.succ) = inversion w i j := by
  have v := shift_vote w i j
  rw [vote,shift,List.idxOf_cons,List.idxOf_cons] at v
  have q : vote (i+1) (j+1) (w.map Nat.succ) = vote i j w := by
    simpa [vote] using v
  simp [inv,inversion,q,Nat.testBit_succ]
end Insert
end

section
namespace Insert.Census
open Cover Tercio
def visits (n : Nat) : Nat → Word → List Nat
  | _, [] => []
  | p, i::is => p :: visits n (addName n p i) is
def initialMask (n : Nat) (w : Word) : Nat :=
  carry 0 (w.takeWhile (fun i => decide (i < n)))
def finish (n c : Nat) (w : Word) : Int :=
  total (visits n 0 w) (fun p => Scene.missing p c)
def arrival (n : Nat) (js w : Word) : Int :=
  total (visits n 0 w) (fun p => if js.any (fun j => p.testBit j) then 0 else 1)
theorem fees_at (F : Tariff) (n p i : Nat) (w : Word) :
    F.fees n p (i::w) = F.rate p + (if i < n then F.edge p i else 0) +
      F.fees n (addName n p i) w := by
  by_cases b : i < n <;> simp [Tariff.fees,addName,b]
theorem fees_zero {F : Tariff} (z : ∀ p i, F.edge p i = 0) (n p : Nat) (w : Word) :
    F.fees n p w = total (visits n p w) F.rate := by
  induction w generalizing p with
  | nil => rfl
  | cons i l ih => simp [fees_at,z,visits,total,ih]
theorem base_bill (c : Int) (r : Nat → Int) (n : Nat) (w : Word) :
    (Tariff.base c r).bill n w = c + total (visits n 0 w) r := by
  rw [Tariff.bill,fees_zero (fun _ _ => rfl)]
  simp [Tariff.base]
theorem lag_time {n i : Nat} (a : i < n) (p : Nat) (w : Word) :
    total (visits n p w) (fun h => Scene.lag h i) = Insert.lag p i w := by
  induction w generalizing p with
  | nil => simp [visits,total,Insert.lag]
  | cons k w ih =>
    rw [visits,total,ih,lag_cons a];rfl
theorem at_pos {d w : Word} {n i : Nat} (u : w ∈ orders d) (len : n ≤ d.length)
    (a : i < n) : total (visits n 0 w) (fun h => Scene.lag h i) = pos w i := by
  rw [lag_time a]
  simp [Insert.lag,pos,every_index u (Nat.lt_of_lt_of_le a len)]
theorem vote_steps {n i j : Nat} (a : i < j) (b : j < n) (p : Nat) (w : Word)
    (nd : w.Nodup) (left : j ∈ w → p.testBit j = false) :
    (Scene.voteFee i j).fees n p w = inv p i j w := by
  induction w generalizing p with
  | nil => simp [Tariff.fees,inv,vote]
  | cons k w ih =>
    obtain ⟨nm,dist⟩ := List.nodup_cons.mp nd
    have low (q : j ∈ w) : (addName n p k).testBit j = false := by
      have ne : k ≠ j := by rintro rfl;exact nm q
      simp [addName_bit b,left (by simp [q]),ne]
    rw [fees_at,ih _ dist low,inv_cons (Nat.lt_trans a b) b (Nat.ne_of_lt a)]
    by_cases q : k = j
    · subst k
      have off := left (by simp)
      simp [Scene.voteFee,b,off]
    · simp [Scene.voteFee,q]
theorem vote_bill {n i j : Nat} (a : i < j) (b : j < n) {w : Word} (nd : w.Nodup) :
    (Scene.voteFee i j).bill n w = inversion w i j := by
  rw [Tariff.bill,vote_steps a b 0 w nd (fun _ => Nat.zero_testBit j)]
  simp [Scene.voteFee,inv,inversion]
theorem total_sub {α : Type} (s : List α) (f g : α → Int) :
    total s (fun j => f j - g j) = total s f - total s g := by
  induction s with
  | nil => rfl
  | cons i l ih => simp only [total,ih];omega
namespace Scene
variable (s : Scene)
def waitTime (i : Nat) (w : Word) : Int :=
  pos w i - finish s.codes.length (s.earlier i) w
def value (w : Word) : Atom → Int
  | .height i => 30000*pos w i - s.heightCap i
  | .vote i j => 90000*inversion w i j - 30000
  | .successor i => 30000*(pos w i + s.waitTime i w - arrival s.codes.length (s.after i) w)
  | .gap i j => 30000*(pos w i - pos w j) + spacing (j-i)
  | .nested i j => 30000*(pos w i - pos w j) + 10000 +
      7500*(pos w i - finish s.codes.length (s.earlier j) w + (s.between i j:Int))
  | .both i j => 30000*(pos w i - pos w j) + 11610 + 2205*(s.waitTime i w + s.waitTime j w)
  | .wait i j k => 30000*(pos w i - pos w j) + 13590 + 2814*s.waitTime k w
  | .slope i j => 30000*(pos w i - pos w j) + 70000 - 150000*inversion w i j
  | .late c j => 30000*pos w (j-1) - 8059*finish s.codes.length c w -
      s.correction c j (initialMask s.codes.length w) - offset j
end Scene
end Insert.Census
end

section
namespace Insert.Census.Scene
open Cover Tercio
variable {s : Scene} {d w : Word}
theorem long_enough (h : s.fits d) : s.codes.length ≤ (s.ambient d).length := by
  obtain ⟨us,rfl,_,_⟩ := h
  cases b : s.aug <;> simp [codes,ambient,b]
theorem charge_late (s : Scene) (c j : Nat) (w : Word) :
    (s.rateRow (.late c j)).bill s.codes.length w =
     -offset j + total (visits s.codes.length 0 w)
       (fun p => 30000*lag p (j-1) - 8059*missing p c) -
        s.correction c j (initialMask s.codes.length w) := by
  rw [Tariff.bill,fees_zero (fun _ _ => rfl)]
  rfl
theorem signal (h : s.fits d) (m : w ∈ orders (s.ambient d))
    {a : Atom} (ok : s.available a = true) :
    (s.rateRow a).bill s.codes.length w = s.value w a := by
  have rank := fun {i} (b : i < s.codes.length) => at_pos m (long_enough h) b
  have nd := (mem_words.mp m).2.1
  have delta (i j : Nat) (hi : i < s.codes.length) (hj : j < s.codes.length) :
      total (visits s.codes.length 0 w) (diff i j) = 30000*(pos w i-pos w j) := by
    unfold diff
    rw [total_mul,total_sub,rank hi,rank hj]
  have wait (i : Nat) (b : i < s.codes.length) :
      total (visits s.codes.length 0 w) (fun p => s.waiting p i) = s.waitTime i w := by
    unfold waiting waitTime finish
    rw [total_sub,rank b]
  cases a with
  | height i =>
    simp only [available,eligible,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_mul,rank ok.2,value];omega
  | vote i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    have r := vote_bill (show i < j by omega) (show j < s.codes.length by omega) nd
    rw [rateRow,Tariff.join_bill,Tariff.mul_bill,r,base_bill,
      total_zero _ (fun _ => rfl),value]
    omega
  | successor i =>
    simp only [available,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_mul,total_sub,total_add,rank ok.1.2,wait i ok.1.2,value]
    simp only [arrival,Int.zero_add]
  | gap i j =>
    simp only [available,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,delta i j (by omega) (by omega),value];omega
  | nested i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_add,delta i j (by omega) (by omega),
        total_mul,total_sub,rank (by omega),value,finish]
    omega
  | both i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_add,delta i j (by omega) (by omega),
        total_mul,total_add,wait i (by omega),wait j (by omega),value]
    omega
  | wait i j k =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,decide_eq_true_eq] at ok
    rw [rateRow,base_bill,total_add,delta i j (by omega) (by omega),
        total_mul,wait k (by omega),value]
    omega
  | slope i j =>
    simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    have r := vote_bill (show i < j by omega) (show j < s.codes.length by omega) nd
    rw [rateRow,Tariff.join_bill,Tariff.mul_bill,r,base_bill,
        delta i j (by omega) (by omega),value]
    omega
  | late c j =>
    simp only [available,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [charge_late,total_sub,total_mul,total_mul,rank (by omega),value,finish]
    omega
end Insert.Census.Scene
end

section
namespace Insert.Census
open Tercio Cover
variable {α β : Type}
theorem total_group (l : List α) (p : α → Bool) (f : α → Int) :
    total l f = total (l.filter p) f + total (l.filter (fun x => !p x)) f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases b : p i <;> simp only [List.filter_cons,b,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,total,ih] <;> omega
def partAt [DecidableEq β] (l : List α) (key : α → β) (x : α) : List α :=
  l.filter (fun y => decide (key y = key x))
theorem by_groups [DecidableEq β] (l : List α) (key : α → β) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ total (partAt l key x) f) : 0 ≤ total l f := by
  suffices v : ∀ n : Nat, ∀ s : List α, s.length < n →
      (∀ x ∈ s, 0 ≤ total (partAt s key x) f) → 0 ≤ total s f from
    v _ l (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro s len;omega
  | succ n ih =>
    intro s len g
    cases s with
    | nil => exact Int.le_refl _
    | cons i s =>
      let keep := fun x => decide (key x = key i)
      let other := (i::s).filter (fun x => !keep x)
      rw [total_group _ keep]
      refine Int.add_nonneg (g i (by simp)) (ih other ?_ ?_)
      · have u := List.length_filter_le (fun x => !keep x) s
        have a : other.length ≤ s.length := by simpa [other,keep] using u
        rw [List.length_cons] at len
        omega
      · intro x hx
        have ok := List.mem_filter.mp hx
        have ne : key x ≠ key i := by simpa [keep] using ok.2
        have eq : partAt other key x = partAt (i::s) key x := by
          unfold partAt other
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          by_cases b : key y = key x <;> simp [keep,b,ne]
        rw [eq]
        exact g x ok.1
theorem hits (l : List α) (p : α → Bool) (k : Int) :
    total l (fun x => if p x then k else 0) = k * (l.countP p : Int) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [total,List.countP_cons,ih]
    cases p a <;> simp [Int.mul_add,Int.add_comm]
theorem total_const (l : List α) (k : Int) :
    total l (fun _ => k) = k*(l.length:Int) := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total,ih,List.length_cons,Int.natCast_succ,Int.mul_add];grind
def front (n : Nat) (w : Word) : Word := w.takeWhile (fun i => decide (i < n))
def rest (n : Nat) (w : Word) : Word := w.dropWhile (fun i => decide (i < n))
def ticket (n : Nat) (w : Word) : Nat × Word := (initialMask n w,rest n w)
theorem split_front (n : Nat) (w : Word) : front n w ++ rest n w = w :=
  List.takeWhile_append_dropWhile
theorem short_front (n : Nat) (w : Word) : Named n (front n w) := by
  induction w with
  | nil => simp [front,Named]
  | cons i w ih =>
    by_cases b : i < n
    · simp [front,Named,b] at ih ⊢
      exact ih
    · simp [front,Named,b]
theorem front_rest (n : Nat) (w : Word) :
    front n (rest n w) = [] ∧ rest n (rest n w) = rest n w := by
  induction w with
  | nil => simp [front,rest]
  | cons i w ih =>
    by_cases b : i < n
    · simp [front,rest,b] at ih ⊢
      exact ih
    · simp [front,rest,b]
theorem attach {n : Nat} {u : Word} (a : Named n u) (w : Word) :
    front n (u ++ rest n w) = u ∧ rest n (u ++ rest n w) = rest n w := by
  induction u with
  | nil => exact front_rest _ _
  | cons i u ih =>
    have b := a i (by simp)
    have h := ih (fun j hj => a j (by simp [hj]))
    simp [front,rest,b] at h ⊢
    exact h
variable {d w : Word} {n : Nat}
theorem pieces_of (a : w ∈ orders d) (n : Nat) :
    front n w ∈ blocks d n 0 (initialMask n w) ∧ WordOK d (initialMask n w) (rest n w) := by
  have t := (mem_words.mp a).2
  rw [← split_front n w,word_append] at t
  exact ⟨mem_blocks.mpr ⟨short_front _ _,t.1,rfl⟩,t.2⟩
theorem initial_perm {p : Nat} {u v : Word} (a : u ∈ blocks d n 0 p)
    (b : v ∈ blocks d n 0 p) : u.Perm v := by
  have x := mem_blocks.mp a
  have y := mem_blocks.mp b
  apply same x.2.1.1 y.2.1.1
  intro i
  have h := congrArg (fun r : Nat => r.testBit i) (x.2.2.trans y.2.2.symm)
  have f := Bool.eq_iff_iff.mp h
  simpa [bit_carry] using f
theorem exchange (a : w ∈ orders d) (n : Nat) {u : Word}
    (b : u ∈ blocks d n 0 (initialMask n w)) :
    u ++ rest n w ∈ orders d ∧ ticket n (u ++ rest n w) = ticket n w := by
  have x := mem_blocks.mp b
  have split := pieces_of a n
  have ids := attach x.1 w
  refine ⟨mem_words.mpr ⟨?_,?_⟩,?_⟩
  · rw [List.length_append,(initial_perm b split.1).length_eq,← List.length_append,split_front]
    exact (mem_words.mp a).1
  · rw [word_append,x.2.2]
    exact ⟨x.2.1,split.2⟩
  · change (carry 0 (front _ _),rest _ _) = _
    rw [ids.1,ids.2,x.2.2]
    rfl
theorem grouped (a : w ∈ orders d) (n : Nat) :
    (partAt (orders d) (ticket n) w).Perm
      ((blocks d n 0 (initialMask n w)).map (fun u => u ++ rest n w)) := by
  apply same ((nodup_orders d).sublist List.filter_sublist)
    (map_unique (nodup_blocks _ _ _ _) (fun _ _ _ _ h => List.append_cancel_right h))
  intro v
  rw [List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y⟩
    have equal := Prod.mk.inj (show (initialMask n v,rest n v) = (initialMask n w,rest n w) from y)
    refine ⟨front n v,by rw [← equal.1];exact (pieces_of x n).1,?_⟩
    rw [← equal.2,split_front]
  · rintro ⟨u,b,rfl⟩
    exact exchange a n b
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio
def failBlock (n c : Nat) (u : Word) : Bool :=
  !sub c (carry 0 (u.takeWhile (fun i => i != n-1)))
theorem omit_last {n p c : Nat} {d u : Word} (b : u ∈ blocks d n 0 p)
    (low : sub c p = true) (absent : p.testBit (n-1) = false) :
    failBlock n c u = false := by
  have e := (mem_blocks.mp b).2.2
  have miss : n-1 ∉ u := by
    intro m
    have r := (bit_carry 0 u (n-1)).mpr (.inr m)
    rw [e,absent] at r
    contradiction
  have skip : ∀ l : Word, n-1 ∉ l → l.takeWhile (fun i => i != n-1) = l := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      simp only [List.mem_cons,not_or] at h
      rw [List.takeWhile_cons_of_pos (p:=fun i => i != n-1) (a:=x) (bne_iff_ne.mpr (Ne.symm h.1)),ih h.2]
  unfold failBlock
  rw [skip u miss,e,low]
  rfl
theorem ceiling_product (a : Int) (n : Nat) (h : 0 < n) :
    a ≤ Scene.ceiling a n * (n:Int) := by
  have z := Int.ediv_mul_le (-a) (show (n:Int) ≠ 0 by omega)
  rw [Scene.ceiling,Int.neg_mul]
  omega
namespace Scene
variable (s : Scene)
def penalty (c j : Nat) (u : Word) : Int :=
  if failBlock s.codes.length c u then s.multiplicity c j else 0
def surplus (c j : Nat) (w : Word) : Int :=
  s.correction c j (initialMask s.codes.length w) -
    s.penalty c j (front s.codes.length w)
theorem block_due (c j p : Nat) (u : Word)
    (b : u ∈ blocks s.codes s.codes.length 0 p) :
    0 ≤ total (blocks s.codes s.codes.length 0 p)
      (fun a => s.correction c j p - s.penalty c j a) := by
  have pos : 0 ≤ s.multiplicity c j := by simp only [multiplicity];split <;> omega
  by_cases z : s.multiplicity c j = 0
  · apply total_nonneg
    intro i
    simp [correction,penalty,z]
  cases e : sub c p with
  | false =>
    apply total_nonneg
    intro i
    simp [correction,penalty,z,e]
    split <;> omega
  | true =>
    cases t : p.testBit (s.codes.length-1) with
    | false =>
      let xs := blocks s.codes s.codes.length 0 p
      have q := total_le (l:=xs) (f:=fun _ => 0)
          (g:=fun a => s.correction c j p - s.penalty c j a)
          (fun i hi => by simp [correction,penalty,z,e,t,omit_last hi e t])
      rw [total_zero _ (fun _ => rfl)] at q
      exact q
    | true =>
      simp only [correction,z,e,t,Bool.not_true,Bool.false_eq_true,ite_false]
      rw [total_sub,total_const]
      unfold penalty
      rw [hits]
      have h := List.length_pos_iff.mpr (List.ne_nil_of_mem b)
      exact Int.sub_nonneg_of_le (ceiling_product _ _ h)
variable {d w : Word}
theorem surplus_group (h : d.take s.codes.length = s.codes) (a : w ∈ orders d) (c j : Nat) :
    0 ≤ total (partAt (orders d) (ticket s.codes.length) w) (s.surplus c j) := by
  let n := s.codes.length
  let p := initialMask n w
  have e : blocks d n 0 p = blocks s.codes n 0 p := by
    change blocks d s.codes.length 0 p = blocks s.codes s.codes.length 0 p
    simp only [blocks,h,List.take_length]
  have z := (pieces_of a n).1
  change front n w ∈ blocks d n 0 p at z
  have b := s.block_due c j _ _ (e ▸ z)
  rw [← e] at b
  rw [← mass_map,mass_perm ((grouped a n).map _),List.map_map,mass_map]
  apply Int.le_trans b
  apply total_le
  intro u m
  have g := (attach (mem_blocks.mp m).1 w).1
  have k := (mem_blocks.mp m).2.2
  change s.correction c j p - s.penalty c j u ≤
    s.correction c j (carry 0 (front n (u ++ rest n w))) -
    s.penalty c j (front n (u ++ rest n w))
  rw [g,k]
theorem surplus_all (h : d.take s.codes.length = s.codes) (c j : Nat) :
    0 ≤ total (orders d) (s.surplus c j) :=
  by_groups _ (ticket s.codes.length) _ (fun _ m => s.surplus_group h m c j)
end Scene
end Insert.Census
end

section
namespace Insert.Census
open Cover Tercio Gap
namespace Scene
variable (s : Scene)
def ordinary (w : Word) (a : Atom) : Int :=
  match a with
  | .late c j => 30000*pos w (j-1) - 8059*finish s.codes.length c w -
      s.penalty c j (front s.codes.length w) - offset j
  | k => s.value w k
def bound (d : Word) (a : Atom) : Prop :=
  s.available a = true →
    10000 * total (orders (s.ambient d)) (fun w => s.ordinary w a) ≤
      (3 * s.error a) * ((orders (s.ambient d)).length : Int)
variable {s} {d : Word}
theorem votes (q : Rare d) {i j : Nat} (h : i < j) (l : j < d.length) :
    10000 * total (orders d) (fun w => 90000*inversion w i j - 30000) ≤
      9 * ((orders d).length : Int) := by
  have p := q i j h l
  unfold inversion
  rw [total_sub,total_mul,hits,total_const]
  omega
theorem voted (q : Rare d) (h : s.fits d) (i j : Nat) : s.bound d (.vote i j) := by
  intro valid
  have a := long_enough h
  simp only [available,parallel,pair,eligible,Bool.and_eq_true,decide_eq_true_eq] at valid
  simp only [ordinary,value,error]
  cases b : s.aug with
  | false =>
    simp only [ambient,b,Bool.false_eq_true,ite_false] at a ⊢
    exact votes q (by omega) (by omega)
  | true =>
    simp only [ambient,b,ite_true,padded_length] at a ⊢
    simp only [extra,b,ite_true] at valid
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    rw [pad_total, ← (pad_orders d).length_eq, List.length_map, Nat.add_comm 1 x, Nat.add_comm 1 y]
    simp only [Function.comp_def,inversion,shift_vote]
    exact votes q (i:=x) (j:=y) (by omega) (by omega)
theorem comparison (s : Scene) {d : Word} (h : s.fits d) {a : Atom}
    (b : s.bound d a) (ok : s.available a = true) :
    10000 * total (orders (s.ambient d)) ((s.rateRow a).bill s.codes.length) ≤
      (3 * s.error a) * ((orders (s.ambient d)).length : Int) := by
  have fit : total (orders (s.ambient d)) ((s.rateRow a).bill s.codes.length) ≤
      total (orders (s.ambient d)) (fun w => s.value w a) :=
    total_le _ (fun w m => Int.le_of_eq (signal h m ok))
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left fit (by decide : (0 : Int) ≤ 10000))
  have u := b ok
  cases a with
  | late c j =>
    have move := s.surplus_all (s.first h) c j
    have eq : (fun w => s.ordinary w (.late c j)) =
        fun w => s.value w (.late c j) + s.surplus c j w := by
      funext w
      simp only [ordinary,value,surplus]
      omega
    rw [eq,total_add] at u
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_add_of_nonneg_right move) (by decide : (0 : Int) ≤ 10000)) u
  | _ => exact u
end Scene
structure RankBounds (d : Word) : Prop where
  height : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i, s.bound d (.height i)
  successor : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i, s.bound d (.successor i)
  gap : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.gap i j)
  nested : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.nested i j)
  both : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.both i j)
  wait : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j k, s.bound d (.wait i j k)
  slope : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.slope i j)
  late : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ c j, s.bound d (.late c j)
theorem RankBounds.suffice {d : Word} (r : RankBounds d) (q : Rare d) : Estimates d := by
  intro s l size f a b
  apply Scene.comparison s f _ b
  cases a with
  | height i => exact r.height _ l size f i
  | vote i j => exact Scene.voted q f i j
  | successor i => exact r.successor _ l size f i
  | gap i j => exact r.gap _ l size f i j
  | nested i j => exact r.nested _ l size f i j
  | both i j => exact r.both _ l size f i j
  | wait i j k => exact r.wait _ l size f i j k
  | slope i j => exact r.slope _ l size f i j
  | late c j => exact r.late _ l size f c j
end Insert.Census
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
structure Strict (r : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
def Top (r : α → α → Prop) (xs : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, r a b → xs.idxOf a < xs.idxOf b
def Ext (r : α → α → Prop) (xs w : List α) : Prop :=
  w.Perm xs ∧ Top r w
structure Uniform (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop where
  points : xs.Nodup
  unique : W.Nodup
  all : ∀ w, w ∈ W ↔ Ext r xs w
def before (a b : α) (w : List α) := decide (w.idxOf a < w.idxOf b)
def count (W : List (List α)) (a b : α) := W.countP (before a b)
def Low (W : List (List α)) (a b : α) : Prop :=
  3 * count W b a ≤ W.length
def Ordered (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop :=
  Uniform r xs W ∧ Top r xs ∧ xs.Pairwise (Low W)
variable {r : α → α → Prop} {xs w : List α} {W : List (List α)} {a b : α}
theorem distinct_index (h : a ∈ xs) (l : b ∈ xs) (e : a ≠ b) :
    xs.idxOf a ≠ xs.idxOf b := by
  intro t
  have x := List.getElem_idxOf (List.idxOf_lt_length_of_mem h)
  have y := List.getElem_idxOf (List.idxOf_lt_length_of_mem l)
  simp only [t] at x
  exact e (x.symm.trans y)
theorem at_pair {p : α → α → Prop} (d : xs.Pairwise p) (h : a ∈ xs) (l : b ∈ xs)
    (lt : xs.idxOf a < xs.idxOf b) : p a b := by
  have t := List.pairwise_iff_getElem.mp d _ _
    (List.idxOf_lt_length_of_mem h) (List.idxOf_lt_length_of_mem l) lt
  simpa only [List.getElem_idxOf] using t
theorem top_iff (s : Strict r) (nd : xs.Nodup) :
    Top r xs ↔ xs.Pairwise (fun a b => ¬r b a) := by
  constructor
  · intro t
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt h
    have e := t _ (List.getElem_mem hj) _ (List.getElem_mem hi) h
    rw [nd.idxOf_getElem,nd.idxOf_getElem] at e
    omega
  · intro p a ha b hb u
    have d := distinct_index ha hb (show a ≠ b by intro e; exact s.irrefl b (e ▸ u))
    apply Classical.byContradiction
    intro x
    exact at_pair p hb ha (by omega) u
theorem Uniform.replace (u : Uniform r xs W) {ys : List α} (e : ys.Perm xs) :
    Uniform r ys W := by
  refine ⟨e.nodup_iff.mpr u.points,u.unique,?_⟩
  intro v
  rw [u.all]
  exact ⟨fun h => ⟨h.1.trans e.symm,h.2⟩,fun h => ⟨h.1.trans e,h.2⟩⟩
theorem Uniform.perm (u : Uniform r xs W) {w} (m : w ∈ W) : w.Perm xs :=
  ((u.all _).mp m).1
theorem Uniform.position (u : Uniform r xs W) {w} (m : w ∈ W) : Top r w :=
  ((u.all _).mp m).2
theorem Uniform.sees (u : Uniform r xs W) {w} (m : w ∈ W) (h : a ∈ xs) : a ∈ w :=
  (u.perm m).symm.subset h
theorem Uniform.zero (u : Uniform r xs W) (h : a ∈ xs) (l : b ∈ xs)
    (p : r a b) : count W b a = 0 := by
  have n : ¬0 < count W b a := by
    intro t
    obtain ⟨v,m,e⟩ := List.countP_pos_iff.mp t
    have f := u.position m a (u.sees m h) b (u.sees m l) p
    have g : v.idxOf b < v.idxOf a := of_decide_eq_true e
    omega
  omega
theorem Uniform.flip (u : Uniform r xs W) (h : a ∈ xs) (l : b ∈ xs)
    (ne : a ≠ b) : count W a b + count W b a = W.length := by
  have h' (v) (m : v ∈ W) : v.idxOf a ≠ v.idxOf b :=
    distinct_index (u.sees m h) (u.sees m l) ne
  clear u
  unfold count
  induction W with
  | nil => rfl
  | cons w W ih =>
    have e := h' w (by simp)
    have t := ih (fun v m => h' v (by simp [m]))
    simp only [List.countP_cons,before,decide_eq_true_eq,List.length_cons]
    split <;> split <;> omega
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {xs : List α} {W : List (List α)} {a b c : α}
theorem sorted {p : α → α → Prop} (x : List α)
    (tr : ∀ a ∈ x, ∀ b ∈ x, ∀ c ∈ x, p a b → p b c → p a c)
    (all : ∀ a ∈ x, ∀ b ∈ x, p a b ∨ p b a) :
    ∃ y : List α, y.Perm x ∧ y.Pairwise p := by
  classical
  let le (a b : α) := decide (b ∈ x → a ∈ x ∧ p a b)
  have f : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c
    simp only [le,decide_eq_true_eq]
    intro ab bc z
    obtain ⟨y,h⟩ := bc z
    obtain ⟨w,g⟩ := ab y
    exact ⟨w,tr a w b y c z g h⟩
  have g : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    by_cases h : a ∈ x
    · by_cases k : b ∈ x
      · simpa only [h,k,true_and,true_implies] using all a h b k
      · exact .inl (fun u => False.elim (k u))
    exact .inr (fun u => False.elim (h u))
  have m := List.mergeSort_perm x le
  refine ⟨_,m,List.Pairwise.imp_of_mem ?_ (List.pairwise_mergeSort f g x)⟩
  intro a b _ i q
  exact (of_decide_eq_true q (m.subset i)).2
theorem priority (s : Strict r) (_nd : xs.Nodup) (f : α → Nat)
    (mono : ∀ a b, r a b → f a ≤ f b) :
    ∃ w, Ext r xs w ∧ ∀ x ∈ xs, ∀ y ∈ xs, f x < f y → w.idxOf x < w.idxOf y := by
  classical
  let pre (x : α) := xs.countP (fun t => decide (r t x))
  have inc (x y : α) (mx : x ∈ xs) (lt : r x y) : pre x < pre y := by
    let l := xs.erase x
    have e : xs.Perm (x::l) := List.perm_cons_erase mx
    have h : l.countP (fun t => decide (r t x)) ≤ l.countP (fun t => decide (r t y)) := by
      exact List.countP_mono_left (fun t _ b => decide_eq_true (s.trans (of_decide_eq_true b) lt))
    unfold pre
    rw [e.countP_eq,e.countP_eq (fun t => decide (r t y))]
    simp only [List.countP_cons,decide_eq_true_eq,lt,s.irrefl,ite_false,ite_true]
    omega
  let q (x y : α) := f x < f y ∨ f x = f y ∧ pre x ≤ pre y
  have tr : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, q a b → q b c → q a c := by
    intro a _ b _ c _; unfold q;omega
  have comp : ∀ a ∈ xs, ∀ b ∈ xs, q a b ∨ q b a := by
    intro a _ b _;unfold q;omega
  obtain ⟨w,e,h⟩ := sorted xs tr comp
  have forward (x : α) (u : x ∈ xs) (y : α) (v : y ∈ xs) (z : ¬q y x) :
      w.idxOf x < w.idxOf y := by
    have eq : x ≠ y := by rintro rfl;exact z (.inr ⟨rfl,Nat.le_refl _⟩)
    have ne := distinct_index (e.symm.subset u) (e.symm.subset v) eq
    apply Classical.byContradiction
    intro b
    exact z (at_pair h (e.symm.subset v) (e.symm.subset u) (by omega))
  refine ⟨w,⟨e,?_⟩,?_⟩
  · intro x u y v z
    have k := inc x y (e.subset u) z
    have g := mono _ _ z
    apply forward x (e.subset u) y (e.subset v)
    unfold q;omega
  · intro x u y v z
    apply forward x u y v
    unfold q;omega
theorem exists_ext (s : Strict r) (nd : xs.Nodup) : ∃ w, Ext r xs w := by
  obtain ⟨w,h,_⟩ := priority s nd (fun _ => 0) (by intros;exact Nat.le_refl _)
  exact ⟨w,h⟩
theorem Uniform.pos (u : Uniform r xs W) (s : Strict r) : 0 < W.length := by
  obtain ⟨v,h⟩ := exists_ext s u.points
  exact List.length_pos_of_mem ((u.all _).mpr h)
theorem triple (s : Strict r) (u : Uniform r xs W) (x : a ∈ xs) (y : b ∈ xs) (z : c ∈ xs)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h : ¬r a b) (l : ¬r b c) (m : ¬r a c) :
    ∃ w ∈ W, w.idxOf c < w.idxOf b ∧ w.idxOf b < w.idxOf a := by
  classical
  let down (a x : α) := x = a ∨ r x a
  let f (t : α) : Nat := if down c t then 0 else if down b t then 1 else 2
  have d {v w t} (e : r v w) (g : down t w) : down t v := by
    rcases g with rfl|b
    · exact .inr e
    · exact .inr (s.trans e b)
  have mono : ∀ v w, r v w → f v ≤ f w := by
    intro v w k
    unfold f
    by_cases i : down c w
    · simp [i,d k i]
    by_cases j : down b w
    · simp [i,j,d k j];split <;> omega
    simp [i,j];repeat first | omega | split
  obtain ⟨v,e,t⟩ := priority s u.points f mono
  exact ⟨v,(u.all v).mpr e,t c z b y (by simp [f,down,bc,l]),
    t b y a x (by simp [f,down,ab,bc,ac,h,l,m])⟩
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {xs : List α} {W : List (List α)} {a b c : α}
theorem union_bound (W : List (List α)) (a b c : α) :
    count W c a + W.countP (fun w => before c b w && before b a w)
      ≤ count W b a + count W c b := by
  unfold count
  induction W with
  | nil => exact Nat.le_refl _
  | cons w W ih =>
    simp only [List.countP_cons,Bool.and_eq_true,before,decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> split <;> omega
theorem Uniform.low_trans (u : Uniform r xs W) (s : Strict r)
    (conn : ∀ a ∈ xs, ∀ b ∈ xs, Low W a b ∨ Low W b a)
    (x : a ∈ xs) (y : b ∈ xs) (z : c ∈ xs)
    (h : Low W a b) (k : Low W b c) : Low W a c := by
  apply Classical.byContradiction
  intro t
  have v := (conn a x c z).resolve_left t
  have ab : a ≠ b := by rintro rfl;exact t k
  have bc : b ≠ c := by rintro rfl;exact t h
  have ac : a ≠ c := by rintro rfl;exact t v
  have p := u.flip x z ac
  have l := union_bound W a b c
  have n := u.pos s
  unfold Low at *
  have ha : ¬r a b := by intro e; have := u.zero x y e;omega
  have hb : ¬r b c := by intro e; have := u.zero y z e;omega
  have hc : ¬r a c := by intro e; have := u.zero x z e;omega
  obtain ⟨w,m,i,j⟩ := triple s u x y z ab bc ac ha hb hc
  have pos : 0 < W.countP (fun v => before c b v && before b a v) :=
    List.countP_pos_iff.mpr ⟨w,m,by simp [before,i,j]⟩
  omega
theorem Uniform.arrange (u : Uniform r xs W) (s : Strict r)
    (conn : ∀ a ∈ xs, ∀ b ∈ xs, Low W a b ∨ Low W b a) :
    ∃ ys : List α, ys.Perm xs ∧ Ordered r ys W := by
  obtain ⟨ys,e,d⟩ := sorted (p := Low W) xs (fun _ x _ y _ z => u.low_trans s conn x y z) conn
  refine ⟨ys,e,u.replace e,?_,d⟩
  apply (top_iff s (e.nodup_iff.mpr u.points)).mpr
  apply List.Pairwise.imp_of_mem _ d
  intro a b x y k j
  have neq : b ≠ a := by rintro rfl;exact s.irrefl _ j
  have f := u.flip (e.subset y) (e.subset x) neq
  have z := u.zero (e.subset y) (e.subset x) j
  have h := u.pos s
  unfold Low at k
  omega
def Balanced (strict : Bool) (xs : List α) (W : List (List α)) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧
    W.length + strict.toNat ≤ 3 * count W a b ∧
    W.length + strict.toNat ≤ 3 * count W b a
theorem no_pair {strict : Bool} (h : ¬Balanced strict xs W) (x : a ∈ xs) (y : b ∈ xs) :
    Low W a b ∨ Low W b a := by
  by_cases e : a = b
  · subst b
    left
    have z : ¬0 < count W a a := by
      intro p
      obtain ⟨_,_,m⟩ := List.countP_pos_iff.mp p
      simp [before] at m
    unfold Low;omega
  have no : ¬(W.length + strict.toNat ≤ 3 * count W a b ∧
              W.length + strict.toNat ≤ 3 * count W b a) :=
    fun p => h ⟨a,x,b,y,e,p⟩
  unfold Low
  cases strict <;> simp [Bool.toNat] at no <;> omega
end Balance
end

section
namespace Balance
open Cover
variable {α : Type}
variable {r : α → α → Prop} {xs : List α} {d : List Nat}
structure Chart (r : α → α → Prop) (xs : List α) (d : List Nat) : Prop where
  length : d.length = xs.length
  bit : ∀ j (hj : j < d.length) k,
    d[j].testBit k = true ↔ ∃ hk : k < xs.length, r xs[k] (xs[j]'(by omega))
def mask (p : α → Bool) : List α → Nat
  | [] => 0
  | x::l => if p x then 2*mask p l+1 else 2*mask p l
theorem mask_iff (p : α → Bool) (x : List α) (k : Nat) :
    (mask p x).testBit k = true ↔ ∃ hk : k < x.length, p x[k] = true := by
  induction x generalizing k with
  | nil => simp [mask]
  | cons a x ih =>
    cases k with
    | zero =>
      cases f : p a <;> simp [mask,f,Nat.testBit_zero]
    | succ k =>
      have div : mask p (a::x) / 2 = mask p x := by rw [mask];split <;> omega
      rw [Nat.testBit_succ,div,ih]
      simp
theorem chart_exists (r : α → α → Prop) (xs : List α) : ∃ d, Chart r xs d := by
  classical
  refine ⟨xs.map (fun x => mask (fun y => decide (r y x)) xs),by simp,?_⟩
  intro j hj k
  rw [List.getElem_map,mask_iff]
  simp only [decide_eq_true_eq]
theorem Chart.edge (g : Chart r xs d) (i j : Nat) (hi : i < d.length) (hj : j < d.length) :
    d[j].testBit i = true ↔
      r (xs[i]'(by rw [← g.length];exact hi)) (xs[j]'(by rw [← g.length];exact hj)) := by
  rw [g.bit]
  exact ⟨by rintro ⟨_,x⟩;exact x,fun x => ⟨by rw [← g.length];exact hi,x⟩⟩
theorem Chart.good [DecidableEq α] (g : Chart r xs d) (s : Strict r) (nd : xs.Nodup) (t : Top r xs) :
    Topological d := by
  constructor
  · intro j hj
    apply Nat.lt_pow_two_of_testBit
    intro k b
    cases f : d[j].testBit k with
    | false => rfl
    | true =>
      obtain ⟨hk,x⟩ := (g.bit j hj k).mp f
      have u := t _ (List.getElem_mem hk) _ (List.getElem_mem _) x
      rw [nd.idxOf_getElem,nd.idxOf_getElem] at u
      omega
  · intro i hi j hj f k e
    obtain ⟨hk,x⟩ := (g.bit i hi k).mp e
    exact (g.bit j hj k).mpr ⟨hk,s.trans x ((g.edge i j hi hj).mp f)⟩
theorem Chart.lossless (g : Chart r xs d) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) :
    r xs[i] xs[j] ↔ (d[j]'(by rw [g.length];exact hj)).testBit i = true :=
  (g.edge i j (by rw [g.length];exact hi) _).symm
def Cut (r : α → α → Prop) (p q : List α) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, r a b
theorem Chart.cross {p q : List α} (g : Chart r (p++q) d)
    (h : ¬Crosses d p.length) : Cut r p q := by
  intro a x b y
  obtain ⟨i,u,rfl⟩ := List.getElem_of_mem x
  obtain ⟨j,v,rfl⟩ := List.getElem_of_mem y
  have lg := g.length
  simp only [List.length_append] at lg
  have hj : p.length+j < d.length := by omega
  have e : d[p.length+j].testBit i = true := by
    cases f : d[p.length+j].testBit i with
    | false => exact False.elim (h ⟨i,_,hj,u,by omega,f⟩)
    | true => rfl
  have t := (g.edge i _ (by omega) hj).mp e
  simpa [List.getElem_append_left u,List.getElem_append_right] using t
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {xs w : List α} {d v : List Nat} {W : List (List α)}
def number (xs w : List α) := w.map (fun x => xs.idxOf x)
theorem number_self (nd : xs.Nodup) : number xs xs = List.range xs.length := by
  apply List.ext_getElem (by simp [number])
  intro i h k
  simp only [number,List.getElem_map,List.getElem_range,nd.idxOf_getElem]
theorem number_pos (m : w ⊆ xs) {x : α} (b : x ∈ xs) :
    (number xs w).idxOf (xs.idxOf x) = w.idxOf x := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have h := ih (fun {_} k => m (by simp [k]))
    have v : y ∈ xs := m (by simp)
    by_cases q : y = x
    · simp [q,number]
    have a := distinct_index v b q
    simp only [number,List.map_cons,List.idxOf_cons,beq_iff_eq,a,q,ite_false]
    simpa [number,a,q,show (y == x) = false from beq_eq_false_iff_ne.mpr q, show (xs.idxOf y == xs.idxOf x) = false from beq_eq_false_iff_ne.mpr a] using congrArg Nat.succ h
theorem Chart.represents (g : Chart r xs d) (nd : xs.Nodup) (e : w.Perm xs) :
    number xs w ∈ orders d ↔ Top r w := by
  have pm : (number xs w).Perm (List.range d.length) := by
    rw [g.length,← number_self nd]
    exact e.map _
  have at_i (i : Nat) (h : i < xs.length) :
      (number xs w).idxOf i = w.idxOf xs[i] := by
    have q := number_pos e.subset (List.getElem_mem h)
    rwa [nd.idxOf_getElem] at q
  rw [mem_orders,Extension]
  constructor
  · intro l a x b y k
    obtain ⟨i,u,rfl⟩ := List.getElem_of_mem (e.subset x)
    obtain ⟨j,v,rfl⟩ := List.getElem_of_mem (e.subset y)
    rw [← at_i _ u,← at_i _ v]
    exact l.2 _ _ _ ((g.lossless u v).mp k)
  · intro h
    refine ⟨pm,?_⟩
    intro j hj i b
    obtain ⟨hi,q⟩ := (g.bit j hj i).mp b
    have v : j < xs.length := by rw [← g.length];exact hj
    rw [at_i i hi,at_i j v]
    exact h _ (e.symm.subset (List.getElem_mem hi)) _
      (e.symm.subset (List.getElem_mem v)) q
variable [Inhabited α]
def letters (xs : List α) (v : List Nat) := v.map (fun i => xs.getD i default)
omit [DecidableEq α] in
theorem letters_self (xs : List α) : letters xs (List.range xs.length) = xs := by
  apply List.ext_getElem (by simp [letters])
  intro i h k
  simp only [letters,List.getElem_map,List.getElem_range,List.getD,
    List.getElem?_eq_getElem k,Option.getD_some]
theorem number_letters (nd : xs.Nodup) (m : v ⊆ List.range xs.length) :
    number xs (letters xs v) = v := by
  rw [number,letters,List.map_map]
  apply List.ext_getElem (by simp)
  intro i h k
  have b := List.mem_range.mp (m (List.getElem_mem k))
  simp only [List.getElem_map,Function.comp_apply,List.getD,List.getElem?_eq_getElem b,
    Option.getD_some,nd.idxOf_getElem]
theorem letters_number (m : w ⊆ xs) : letters xs (number xs w) = w := by
  rw [letters,number,List.map_map]
  apply List.ext_getElem (by simp)
  intro i h k
  have b := List.idxOf_lt_length_of_mem (m (List.getElem_mem k))
  simp only [List.getElem_map,Function.comp_apply,List.getD,List.getElem?_eq_getElem b,
    Option.getD_some,List.getElem_idxOf]
theorem Chart.enumerate (g : Chart r xs d) (nd : xs.Nodup) :
    Uniform r xs ((orders d).map (letters xs)) := by
  have pm (v) (a : v ∈ orders d) : v.Perm (List.range xs.length) := by
    rw [← g.length];exact (mem_orders.mp a).1
  refine ⟨nd,Insert.map_unique (nodup_orders d) ?_,?_⟩
  · intro a h b k e
    have q := congrArg (number xs) e
    rwa [number_letters nd (pm _ h).subset,number_letters nd (pm _ k).subset] at q
  · intro u
    rw [List.mem_map]
    constructor
    · rintro ⟨v,h,rfl⟩
      have m := pm v h
      have pr : (letters xs v).Perm xs := by
        have j : (letters xs v).Perm (letters xs (List.range xs.length)) := m.map _
        rwa [letters_self] at j
      exact ⟨pr,(g.represents nd pr).mp (by rwa [number_letters nd m.subset])⟩
    · intro a
      exact ⟨number xs u,(g.represents nd a.1).mpr a.2,letters_number a.1.subset⟩
omit [Inhabited α] in
theorem Chart.identify (g : Chart r xs d) (u : Uniform r xs W) :
    (W.map (number xs)).Perm (orders d) := by
  cases xs with
  | nil =>
    have l := g.length
    have p : d = [] := List.length_eq_zero_iff.mp l
    subst d
    have e : W.Perm [[]] := by
      apply Insert.same u.unique (by simp)
      intro w
      rw [u.all]
      simp [Ext,Top]
      rintro rfl; simp
    exact e.map _
  | cons x l =>
    letI : Inhabited α := ⟨x⟩
    have v := g.enumerate u.points
    have f := Insert.same u.unique v.unique (fun w => (u.all w).trans (v.all w).symm)
    have h := f.map (number (x::l))
    rw [List.map_map] at h
    have q : List.map (number (x::l) ∘ letters (x::l)) (orders d) = (orders d).map id := by
      apply List.map_congr_left
      intro w o
      apply number_letters u.points
      rw [← g.length]
      exact (mem_orders.mp o).1.subset
    rwa [q,List.map_id] at h
omit [Inhabited α] in
theorem Chart.mass (g : Chart r xs d) (u : Uniform r xs W) :
    (orders d).length = W.length := by
  simpa only [List.length_map] using (g.identify u).length_eq.symm
omit [Inhabited α] in
theorem Chart.votes (g : Chart r xs d) (u : Uniform r xs W)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    (orders d).countP (vote i j) = count W xs[j] xs[i] := by
  rw [← (g.identify u).countP_eq,List.countP_map]
  apply List.countP_congr
  intro w m
  have a := number_pos (u.perm m).subset (List.getElem_mem hi)
  have b := number_pos (u.perm m).subset (List.getElem_mem hj)
  rw [u.points.idxOf_getElem] at a b
  simp only [Function.comp_apply,vote,before,a,b]
omit [Inhabited α] in
theorem Chart.third (g : Chart r xs d) (u : Uniform r xs W) :
    xs.Pairwise (Low W) ↔ Third d := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro p i j lt e
    rw [g.length] at e
    have a := Nat.lt_trans lt e
    rw [g.mass u,g.votes u a e]
    exact p i j a e lt
  · intro p i j a b lt
    have j' : j < d.length := by rw [g.length];exact b
    have f := p i j lt j'
    rwa [g.mass u,g.votes u a b] at f
end Balance
end

section
namespace Balance
open Cover
variable {d w : List Nat} {i j : Nat}
def crown (d : List Nat) := d ++ [2^d.length-1]
@[simp] theorem crown_length (d : List Nat) : (crown d).length = d.length+1 := by
  simp [crown]
theorem crown_old (d : List Nat) (i : Nat) (h : i < d.length) :
    (crown d)[i]'(by simp;omega) = d[i] := List.getElem_append_left h
theorem crown_new (d : List Nat) :
    (crown d)[d.length]'(by simp) = 2^d.length-1 := by
  simp [crown,List.getElem_append_right]
theorem goes_back (t : Topological d) {i j} {h : j < d.length}
    (b : d[j].testBit i = true) : i < j := by
  apply Classical.byContradiction
  intro o
  have a := Nat.lt_of_lt_of_le (t.earlier j h) (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : j ≤ i))
  have f := Nat.testBit_lt_two_pow a
  exact Bool.noConfusion (f.symm.trans b)
theorem crown_good (t : Topological d) : Topological (crown d) := by
  have z := crown_length d
  constructor
  · intro j hj
    by_cases h : j < d.length
    · rw [crown_old d j h]
      exact t.earlier _ _
    have e : j = d.length := by omega
    subst j
    rw [crown_new]
    have := Nat.two_pow_pos d.length
    omega
  · intro i hi j hj f k b
    by_cases h : j < d.length
    · rw [crown_old d j h] at f ⊢
      have a := Nat.lt_trans (goes_back t f) h
      rw [crown_old d i a] at b
      exact t.transitive _ _ _ _ f _ b
    have e : j = d.length := by omega
    subst j
    rw [crown_new,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at f ⊢
    rw [crown_old d i f] at b
    exact Nat.lt_trans (goes_back t b) f
theorem crown_cross (k : Crosses d i) : Crosses (crown d) i := by
  obtain ⟨x,y,h,a,b,c⟩ := k
  exact ⟨x,y,by rw [crown_length];omega,a,b,by rwa [crown_old d y h]⟩
theorem in_range {n} (e : w.Perm (List.range n)) (x : i < n) :
    (w++[n]).idxOf i = w.idxOf i := by
  simp [List.idxOf_append,e.symm.subset (List.mem_range.mpr x)]
theorem above_range {n} (e : w.Perm (List.range n)) : (w++[n]).idxOf n = w.length := by
  have h : n ∉ w := fun m => Nat.lt_irrefl _ (List.mem_range.mp (e.subset m))
  simp [List.idxOf_append,h]
theorem crown_orders_iff (t : Topological d) :
    w++[d.length] ∈ orders (crown d) ↔ w ∈ orders d := by
  have l := crown_length d
  rw [mem_orders,mem_orders,Extension,Extension,congrArg List.range l,List.range_succ,List.perm_append_right_iff]
  constructor
  · rintro ⟨e,l⟩
    refine ⟨e,?_⟩
    intro j hj i b
    have v := l j (by omega) i (by rwa [crown_old d j hj])
    rwa [in_range e (Nat.lt_trans (goes_back t b) hj),in_range e hj] at v
  · rintro ⟨e,l⟩
    refine ⟨e,?_⟩
    intro j hj i b
    by_cases h : j < d.length
    · rw [crown_old d j h] at b
      rw [in_range e (Nat.lt_trans (goes_back t b) h),in_range e h]
      exact l _ _ _ b
    have g : j = d.length := by omega
    subst j
    rw [crown_new,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at b
    rw [in_range e b,above_range e]
    exact List.idxOf_lt_length_of_mem (e.symm.subset (List.mem_range.mpr b))
theorem below_top (a : w ∈ orders (crown d)) (h : i < d.length) :
    w.idxOf i < w.idxOf d.length := by
  exact (mem_orders.mp a).2 _ (by simp : d.length < (crown d).length) i
    (by rw [crown_new,Nat.testBit_two_pow_sub_one];exact decide_eq_true h)
theorem crown_last (a : w ∈ orders (crown d)) : ∃ v, w = v++[d.length] := by
  have e := (mem_orders.mp a).1
  obtain f|⟨v,x,h⟩ := List.eq_nil_or_concat w
  · subst w
    have := e.length_eq
    simp at this
  rw [List.concat_eq_append] at h
  subst w
  have z : x ∉ v := by
    have g := (List.nodup_append.mp (e.nodup_iff.mpr (List.nodup_range)))
    intro u
    exact g.2.2 _ u _ (by simp) rfl
  have y := List.mem_range.mp (e.subset (show x ∈ v++[x] by simp))
  rw [crown_length] at y
  by_cases h : x = d.length
  · exact ⟨v,by rw [h]⟩
  have m : d.length ∈ v := by
    have l := e.symm.subset (List.mem_range.mpr (by simp : d.length < (crown d).length))
    simpa [Ne.symm h] using l
  have f := below_top a (show x < d.length by omega)
  simp only [List.idxOf_append,z,m,ite_true,ite_false,List.idxOf_cons_self,Nat.zero_add] at f
  have := List.idxOf_lt_length_of_mem m
  omega
theorem crown_orders (t : Topological d) :
    (orders (crown d)).Perm ((orders d).map (fun w => w++[d.length])) := by
  refine Insert.same (nodup_orders _) (Insert.map_unique (nodup_orders d) ?_) ?_
  · intro a _ b _ e
    simpa only [List.append_cancel_right_eq] using e
  · intro v
    rw [List.mem_map]
    constructor
    · intro m
      obtain ⟨w,rfl⟩ := crown_last m
      exact ⟨w,(crown_orders_iff t).mp m,rfl⟩
    · rintro ⟨w,m,rfl⟩
      exact (crown_orders_iff t).mpr m
theorem crown_third (t : Topological d) (k : Third d) : Third (crown d) := by
  intro i j a b
  rw [crown_length] at b
  by_cases h : j < d.length
  · have u := crown_orders t
    rw [u.length_eq,u.countP_eq,List.length_map,List.countP_map]
    have g : (orders d).countP (vote i j ∘ (fun w => w++[d.length])) =
        (orders d).countP (vote i j) := by
      apply List.countP_congr
      intro w m
      have f := (mem_orders.mp m).1
      simp only [Function.comp_apply,vote,in_range f h,in_range f (Nat.lt_trans a h)]
    rw [g]
    exact k _ _ a h
  have eq : j = d.length := by omega
  subst j
  have f : (orders (crown d)).countP (vote i d.length) = 0 := by
    apply List.countP_eq_zero.mpr
    intro w m l
    have u := below_top m a
    have v : w.idxOf d.length < w.idxOf i := of_decide_eq_true l
    omega
  simp [f]
end Balance
end

section
namespace Balance
open Cover Insert.Census
def raiseBy : Nat → List Nat → List Nat
  | 0, d => d
  | n+1, d => crown (raiseBy n d)
theorem raiseBy_length (n : Nat) (d : List Nat) : (raiseBy n d).length = d.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [raiseBy,crown_length,ih];omega
theorem raiseBy_valid {d : List Nat} (t : Topological d) (q : Third d)
    (n : Nat) : Topological (raiseBy n d) ∧ Third (raiseBy n d) := by
  induction n with
  | zero => exact ⟨t,q⟩
  | succ n ih => exact ⟨crown_good ih.1,crown_third ih.1 ih.2⟩
theorem raiseBy_cross {d : List Nat} {i} (h : Crosses d i) (n : Nat) :
    Crosses (raiseBy n d) i := by
  induction n with
  | zero => exact h
  | succ n ih => exact crown_cross ih
theorem crown_rare (t : Topological d) (k : Gap.Rare d) : Gap.Rare (crown d) := by
  intro i j a b
  rw [crown_length] at b
  by_cases h : j < d.length
  · have u := crown_orders t
    rw [u.length_eq,u.countP_eq,List.length_map,List.countP_map]
    have g : (orders d).countP (vote i j ∘ (fun w => w++[d.length])) =
        (orders d).countP (vote i j) := by
      apply List.countP_congr
      intro w m
      have f := (mem_orders.mp m).1
      simp only [Function.comp_apply,vote,in_range f h,in_range f (Nat.lt_trans a h)]
    rw [g]
    exact k _ _ a h
  have eq : j = d.length := by omega
  subst j
  have f : (orders (crown d)).countP (vote i d.length) = 0 := by
    apply List.countP_eq_zero.mpr
    intro w m l
    have u := below_top m a
    have v : w.idxOf d.length < w.idxOf i := of_decide_eq_true l
    omega
  simp [f]
theorem raise_rare {d : List Nat} (t : Topological d) (q : Gap.Rare d)
    (n : Nat) : Topological (raiseBy n d) ∧ Gap.Rare (raiseBy n d) := by
  induction n with
  | zero => exact ⟨t,q⟩
  | succ n ih => exact ⟨crown_good ih.1,crown_rare ih.1 ih.2⟩
def Estimates : Prop := ∀ d : List Nat, Topological d → Gap.Rare d →
  4 ≤ d.length → Gap.Early (raiseBy 100 d) ∧ RankBounds (raiseBy 100 d)
def ObstructionFree : Prop := ∀ d : List Nat, Topological d → Third d →
  Crosses d 1 → Crosses d 3 → False
def GapFree : Prop := ∀ d : List Nat, Topological d → Gap.Rare d →
  Crosses d 1 → Crosses d 3 → False
theorem no_core (yes : Insert.Census.Exhaustion)
    (p : Estimates) : GapFree := by
  intro d t q a b
  obtain ⟨s,u⟩ := raise_rare t q 100
  have lg : 13 ≤ (raiseBy 100 d).length := by rw [raiseBy_length];omega
  have size : 4 ≤ d.length := by obtain ⟨_,_,u,_,v,_⟩ := b;omega
  obtain ⟨e,z⟩ := p _ t q size
  exact Gap.contradiction yes s lg (raiseBy_cross a 100)
    (raiseBy_cross b 100) u e (z.suffice u)
theorem impossible (yes : Insert.Census.Exhaustion)
    (p : Estimates) : ObstructionFree := by
  intro d t q
  exact no_core yes p d t (fun i j x y => by have := q i j x y;omega)
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {p q w : List α} {U V W : List (List α)}
theorem uniform_exists (r : α → α → Prop) (h : p.Nodup) : ∃ U, Uniform r p U := by
  cases p with
  | nil =>
    refine ⟨[[]],h,by simp,?_⟩
    intro w
    simp [Ext,Top]
    rintro rfl;simp
  | cons a xs =>
    letI : Inhabited α := ⟨a⟩
    obtain ⟨d,f⟩ := chart_exists r (a::xs)
    exact ⟨_,f.enumerate h⟩
omit [DecidableEq α] in
theorem Cut.disjoint (c : Cut r p q) (s : Strict r) {x : α} (b : x ∈ q) :
    x ∉ p := fun a => s.irrefl x (c x a x b)
omit [DecidableEq α] in
theorem Cut.nd (c : Cut r p q) (s : Strict r) (h : p.Nodup) (k : q.Nodup) :
    (p++q).Nodup := by
  rw [List.nodup_append]
  exact ⟨h,k,by intro a x b y eq; exact c.disjoint s y (eq ▸ x)⟩
theorem Cut.join (c : Cut r p q) (s : Strict r)
    {u v} (h : Ext r p u) (k : Ext r q v) (d : p.Nodup) (e : q.Nodup) :
    Ext r (p++q) (u++v) := by
  have pm := h.1.append k.1
  refine ⟨pm,(top_iff s (pm.nodup_iff.mpr (c.nd s d e))).mpr (List.pairwise_append.mpr ?_)⟩
  refine ⟨(top_iff s (h.1.nodup_iff.mpr d)).mp h.2,
    (top_iff s (k.1.nodup_iff.mpr e)).mp k.2,?_⟩
  intro a x b y z
  exact s.irrefl a (s.trans (c a (h.1.subset x) b (k.1.subset y)) z)
omit [DecidableEq α] in
theorem partition_run (f : α → Bool)
    (h : w.Pairwise (fun a b => f b = true → f a = true)) :
    w.filter f ++ w.filter (fun a => !f a) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp h
    cases t : f a with
    | true => simp [t,ih v]
    | false =>
      have e : w.filter f = [] := List.filter_eq_nil_iff.mpr fun b y z => by
        have := u b y z
        exact Bool.noConfusion (t.symm.trans this)
      have g := ih v
      rw [e,List.nil_append] at g
      simp [t,e,g]
theorem Cut.separate (c : Cut r p q) (s : Strict r)
    (d : p.Nodup) (e : q.Nodup) (h : Ext r (p++q) w) :
    ∃ u v, Ext r p u ∧ Ext r q v ∧ u++v=w := by
  let f (x : α) := decide (x ∈ p)
  have a : p.filter f = p := List.filter_eq_self.mpr fun _ m => decide_eq_true m
  have b : q.filter f = [] := List.filter_eq_nil_iff.mpr (fun x m k => c.disjoint s m (of_decide_eq_true k))
  have a' : p.filter (fun x => !f x) = [] :=
    List.filter_eq_nil_iff.mpr fun x m => by simp [f,m]
  have b' : q.filter (fun x => !f x) = q :=
    List.filter_eq_self.mpr fun x m => by simp [f,c.disjoint s m]
  have u := h.1.filter f
  have v := h.1.filter (fun x => !f x)
  rw [List.filter_append,a,b,List.append_nil] at u
  rw [List.filter_append,a',b',List.nil_append] at v
  have pair := (top_iff s (h.1.nodup_iff.mpr (c.nd s d e))).mp h.2
  refine ⟨_,_,⟨u,(top_iff s (u.nodup_iff.mpr d)).mpr (pair.filter _)⟩,
    ⟨v,(top_iff s (v.nodup_iff.mpr e)).mpr (pair.filter _)⟩,partition_run _ ?_⟩
  apply List.Pairwise.imp_of_mem _ pair
  intro x y i _ z m
  rcases List.mem_append.mp (h.1.subset i) with k|k
  · exact decide_eq_true k
  · exact False.elim (z (c y (of_decide_eq_true m) x k))
def concat (U V : List (List α)) :=
  U.flatMap (fun x => V.map (fun y => x++y))
theorem Uniform.concat (u : Uniform r p U) (v : Uniform r q V)
    (s : Strict r) (c : Cut r p q) : Uniform r (p++q) (Balance.concat U V) := by
  refine ⟨c.nd s u.points v.points,?_,?_⟩
  · apply Insert.flat_unique u.unique
    · intro a _
      exact Insert.map_unique v.unique (fun _ _ _ _ h => List.append_inj_right h rfl)
    · intro a x b y z i j
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
      obtain ⟨_,_,m⟩ := List.mem_map.mp j
      exact List.append_inj_left m.symm ((u.perm x).length_eq.trans (u.perm y).length_eq.symm)
  · intro w
    rw [Balance.concat,List.mem_flatMap]
    constructor
    · rintro ⟨a,x,k⟩
      obtain ⟨b,y,rfl⟩ := List.mem_map.mp k
      exact c.join s ((u.all a).mp x) ((v.all b).mp y) u.points v.points
    · intro k
      obtain ⟨a,b,x,y,rfl⟩ := c.separate s u.points v.points k
      exact ⟨a,(u.all _).mpr x,List.mem_map.mpr ⟨b,(v.all _).mpr y,rfl⟩⟩
theorem Uniform.product (w : Uniform r (p++q) W) (u : Uniform r p U) (v : Uniform r q V)
    (s : Strict r) (c : Cut r p q) : W.Perm (Balance.concat U V) := by
  have t := u.concat v s c
  exact Insert.same w.unique t.unique fun x => (w.all x).trans (t.all x).symm
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {p q : List α} {U V W : List (List α)} {a b : α}
omit [DecidableEq α] in
theorem concat_length (U V : List (List α)) :
    (concat U V).length = U.length * V.length := by
  induction U with
  | nil => simp [concat]
  | cons a U ih => simp only [concat,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.succ_mul,Nat.add_comm] at *;omega
omit [DecidableEq α] in
theorem concat_left (U V : List (List α)) (f : List α → Bool)
    (h : ∀ a ∈ U, ∀ b ∈ V, f (a++b) = f a) :
    (concat U V).countP f = U.countP f * V.length := by
  induction U with
  | nil => simp [concat]
  | cons a U ih =>
    have e : (V.map (fun b => a++b)).countP f = if f a then V.length else 0 := by
      rw [List.countP_map]
      have m : (f ∘ (fun b => a++b)) = (fun b => f (a++b)) := rfl
      have g : (V.countP (fun b => f (a++b))) = V.countP (fun _ => f a) :=
        List.countP_congr (fun b x => by rw [h a (by simp) b x])
      rw [m,g]
      cases y : f a <;> simp
    rw [show concat (a::U) V = V.map (fun b => a++b) ++ concat U V from rfl,
      List.countP_append,List.countP_cons,e,ih (fun _ x => h _ (by simp [x]))]
    cases y : f a <;> simp [Nat.add_mul,Nat.add_comm]
omit [DecidableEq α] in
theorem concat_right (U V : List (List α)) (f : List α → Bool)
    (h : ∀ a ∈ U, ∀ b ∈ V, f (a++b) = f b) :
    (concat U V).countP f = U.length * V.countP f := by
  induction U with
  | nil => simp [concat]
  | cons a U ih =>
    have e : (V.map (fun b => a++b)).countP f = V.countP f := by
      rw [List.countP_map]
      exact List.countP_congr (fun b x => Iff.of_eq (congrArg (· = true) (h a (by simp) b x)))
    rw [show concat (a::U) V = V.map (fun b => a++b) ++ concat U V from rfl,
      List.countP_append,e,ih (fun _ x => h _ (by simp [x])),List.length_cons,Nat.succ_mul,Nat.add_comm]
structure Factor (r : α → α → Prop) (p q : List α)
    (U V W : List (List α)) : Prop where
  s : Strict r
  c : Cut r p q
  u : Uniform r p U
  v : Uniform r q V
  w : Uniform r (p++q) W
namespace Factor
variable (f : Factor r p q U V W)
include f
theorem length : W.length = U.length * V.length :=
  (f.w.product f.u f.v f.s f.c).length_eq.trans (concat_length _ _)
theorem left (x : a ∈ p) (y : b ∈ p) : count W a b = count U a b * V.length := by
  unfold count
  rw [(f.w.product f.u f.v f.s f.c).countP_eq]
  apply concat_left
  intro i h _ _
  simp [before,List.idxOf_append,f.u.sees h x,f.u.sees h y]
theorem right (x : a ∈ q) (y : b ∈ q) : count W a b = U.length * count V a b := by
  unfold count
  rw [(f.w.product f.u f.v f.s f.c).countP_eq]
  apply concat_right
  intro i h _ _
  have mx : a ∉ i := fun m => f.c.disjoint f.s x ((f.u.perm h).subset m)
  have my : b ∉ i := fun m => f.c.disjoint f.s y ((f.u.perm h).subset m)
  simp [before,List.idxOf_append,mx,my]
theorem low_left (x : a ∈ p) (y : b ∈ p) : Low W a b ↔ Low U a b := by
  unfold Low
  rw [f.left y x,f.length,← Nat.mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (f.v.pos f.s),fun h => Nat.mul_le_mul_right _ h⟩
theorem low_right (x : a ∈ q) (y : b ∈ q) : Low W a b ↔ Low V a b := by
  unfold Low
  rw [f.right y x,f.length,Nat.mul_left_comm]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (f.u.pos f.s),fun h => Nat.mul_le_mul_left _ h⟩
theorem split_top (d : Top r (p++q)) : Top r p ∧ Top r q := by
  have t := List.pairwise_append.mp ((top_iff f.s f.w.points).mp d)
  exact ⟨(top_iff f.s f.u.points).mpr t.1,(top_iff f.s f.v.points).mpr t.2.1⟩
theorem split (t : Top r (p++q)) (m : (p++q).Pairwise (Low W)) :
    Ordered r p U ∧ Ordered r q V := by
  have h := f.split_top t
  have k := List.pairwise_append.mp m
  exact ⟨⟨f.u,h.1,List.Pairwise.imp_of_mem (fun x y => (f.low_left x y).mp) k.1⟩,
    ⟨f.v,h.2,List.Pairwise.imp_of_mem (fun x y => (f.low_right x y).mp) k.2.1⟩⟩
theorem combine (g : p.Pairwise (Low U)) (h : q.Pairwise (Low V)) :
    (p++q).Pairwise (Low W) := by
  rw [List.pairwise_append]
  refine ⟨List.Pairwise.imp_of_mem (fun x y => (f.low_left x y).mpr) g,
    List.Pairwise.imp_of_mem (fun x y => (f.low_right x y).mpr) h,?_⟩
  intro a x b y
  have z := f.w.zero (List.mem_append_left q x) (List.mem_append_right p y) (f.c _ x _ y)
  simp [Low,z]
theorem lift_left (e : Balanced false p U) : Balanced false (p++q) W := by
  obtain ⟨a,x,b,y,h,i,j⟩ := e
  refine ⟨a,List.mem_append_left _ x,b,List.mem_append_left _ y,h,?_⟩
  simp only [Bool.toNat_false,Nat.add_zero] at i j ⊢
  rw [f.length,f.left x y,f.left y x,← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ i,Nat.mul_le_mul_right _ j⟩
theorem lift_right (e : Balanced false q V) : Balanced false (p++q) W := by
  obtain ⟨a,x,b,y,h,i,j⟩ := e
  refine ⟨a,List.mem_append_right _ x,b,List.mem_append_right _ y,h,?_⟩
  simp only [Bool.toNat_false,Nat.add_zero] at i j ⊢
  rw [f.length,f.right x y,f.right y x,Nat.mul_left_comm 3 U.length,Nat.mul_left_comm 3 U.length]
  exact ⟨Nat.mul_le_mul_left _ i,Nat.mul_le_mul_left _ j⟩
end Factor
theorem factor (s : Strict r) (c : Cut r p q) (w : Uniform r (p++q) W) :
    ∃ U V, Factor r p q U V W := by
  have a := List.nodup_append.mp w.points
  obtain ⟨U,u⟩ := uniform_exists r a.1
  obtain ⟨V,v⟩ := uniform_exists r a.2.1
  exact ⟨U,V,s,c,u,v,w⟩
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {a b c : α} {W : List (List α)} {d : List Nat}
def Triple (r : α → α → Prop) (a b c : α) : Prop :=
  r a c ∧ ¬r a b ∧ ¬r b a ∧ ¬r b c ∧ ¬r c b
theorem bad2 : ¬ Third [0,0] := by
  intro t
  exact (by decide : ¬(3*(orders [0,0]).countP (vote 0 1) ≤ (orders [0,0]).length))
    (t 0 1 (by decide) (by decide))
theorem bad000 : ¬ Third [0,0,0] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem bad002 : ¬ Third [0,0,2] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem bad003 : ¬ Third [0,0,3] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem bad010 : ¬ Third [0,1,0] := by
  intro t
  have h := t 1 2 (by decide) (by decide)
  revert h;decide
theorem exact001 : Third [0,0,1] := by
  intro i j h b
  change j < 3 at b
  have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem pair_good (s : Strict r) (u : Ordered r [a,b] W) : r a b := by
  obtain ⟨d,g⟩ := chart_exists r [a,b]
  have z := g.length
  have h := g.good s u.1.points u.2.1
  have t := (g.third u.1).mp u.2.2
  obtain ⟨i,j,rfl⟩ : ∃ i j, d = [i,j] := by
    match d with
    | [i,j] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at z
  have x : i < 1 := h.earlier 0 (by simp)
  have y : j < 2 := h.earlier 1 (by simp)
  have e : i = 0 := by omega
  subst i
  have f : j = 0 ∨ j = 1 := by omega
  rcases f with rfl|rfl
  · exact False.elim (bad2 t)
  exact (g.edge 0 1 (by simp) (by simp)).mp (by decide)
omit [DecidableEq α] in
theorem triple_codes (t : Topological d) (l : d.length=3) :
    ∃ i j, d = [0,i,j] ∧ i < 2 ∧ j < 4 := by
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, d = [i,j,k] := by
    match d with
    | [i,j,k] => exact ⟨_,_,_,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at l
  have z : i < 1 := t.earlier 0 (by simp)
  have e : i = 0 := by omega
  subst i
  exact ⟨j,k,rfl,t.earlier 1 (by simp),t.earlier 2 (by simp)⟩
theorem first_three (s : Strict r) (u : Ordered r [a,b,c] W) :
    Cut r [a] [b,c] ∨ Triple r a b c := by
  obtain ⟨d,g⟩ := chart_exists r [a,b,c]
  have t := g.good s u.1.points u.2.1
  have q := (g.third u.1).mp u.2.2
  obtain ⟨i,j,rfl,x,y⟩ := triple_codes t g.length
  have ab : i.testBit 0 = true ↔ r a b := g.edge 0 1 (by simp) (by simp)
  have ac : j.testBit 0 = true ↔ r a c := g.edge 0 2 (by simp) (by simp)
  have bc : j.testBit 1 = true ↔ r b c := g.edge 1 2 (by simp) (by simp)
  have back := (top_iff s u.1.points).mp u.2.1
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at back
  have f : i=0 ∨ i=1 := by omega
  rcases f with rfl|rfl
  · have e : j=1 := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (bad000 q)
      · rfl
      · exact False.elim (bad002 q)
      · exact False.elim (bad003 q)
    subst j
    right
    exact ⟨ac.mp (by decide),fun r => (by decide : ¬(0:Nat).testBit 0 = true) (ab.mpr r),
      back.1 b (.inl rfl),fun r => (by decide : ¬(1:Nat).testBit 1 = true) (bc.mpr r),
      back.2.1 c rfl⟩
  · have ab' := ab.mp (by decide)
    have ac' : r a c := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (bad010 q)
      · exact ac.mp (by decide)
      · exact s.trans ab' (bc.mp (by decide))
      · exact ac.mp (by decide)
    left
    intro x h z l
    obtain rfl := List.mem_singleton.mp h
    rcases List.mem_cons.mp l with rfl|m
    · exact ab'
    obtain rfl := List.mem_singleton.mp m
    exact ac'
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {a b c : α} {W : List (List α)} {p q : List α}
theorem Triple.chart (k : Triple r a b c) (s : Strict r) (nd : [a,b,c].Nodup) :
    Chart r [a,b,c] [0,0,1] := by
  obtain ⟨ac,ab,ba,bc,cb⟩ := k
  have ca : ¬r c a := fun x => s.irrefl a (s.trans ac x)
  have f : Top r [a,b,c] := by
    apply (top_iff s nd).mpr
    simp [ba,ca,cb]
  obtain ⟨d,g⟩ := chart_exists r [a,b,c]
  have t := g.good s nd f
  obtain ⟨i,j,rfl,x,y⟩ := triple_codes t g.length
  have u : i.testBit 0 ≠ true :=
    fun h => ab ((g.edge 0 1 (by simp) (by simp)).mp h)
  have v : j.testBit 0 = true := (g.edge 0 2 (by simp) (by simp)).mpr ac
  have w : j.testBit 1 ≠ true :=
    fun h => bc ((g.edge 1 2 (by simp) (by simp)).mp h)
  have e : i = 0 := by
    by_cases h : i=1
    · subst i;exact False.elim (u (by decide))
    omega
  have l : j=1 := by
    have d : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases d with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : (0:Nat).testBit 0 ≠ true) v)
    · rfl
    · exact False.elim (w (by decide))
    · exact False.elim (w (by decide))
  subst i;subst j;exact g
theorem Triple.counts (k : Triple r a b c) (s : Strict r) (u : Uniform r [a,b,c] W) :
    [a,b,c].Pairwise (Low W) ∧ Balanced false [a,b,c] W := by
  have g := k.chart s u.points
  refine ⟨(g.third u).mpr exact001,?_⟩
  have neq : a ≠ b :=
    fun e => (List.nodup_cons.mp u.points).1 (by simp [e])
  have l : W.length = 3 := g.mass u |>.symm.trans (by decide)
  have v : count W b a = 1 :=
    (g.votes u (i:=0) (j:=1) (by simp) (by simp)).symm.trans (by decide)
  have p := u.flip (by simp) (by simp) neq
  exact ⟨a,by simp,b,by simp,neq,by simp [l];omega,by simp [l,v]⟩
theorem low_no_strict (m : p.Pairwise (Low W)) :
    ¬Balanced true p W := by
  rintro ⟨i,x,j,y,neq,a,b⟩
  simp only [Bool.toNat_true] at a b
  rcases Nat.lt_or_gt_of_ne (distinct_index x y neq) with h|h
  · have e := at_pair m x y h
    unfold Low at e
    omega
  · have e := at_pair m y x h
    unfold Low at e
    omega
inductive Blocks (r : α → α → Prop) : List α → Prop where
  | nil : Blocks r []
  | one {a : α} {p : List α} : Cut r [a] p → Blocks r p → Blocks r (a::p)
  | three {a b c : α} {p : List α} : Triple r a b c → Cut r [a,b,c] p →
      Blocks r p → Blocks r (a::b::c::p)
def Nonchain (r : α → α → Prop) (p : List α) : Prop :=
  ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ ¬r x y ∧ ¬r y x
omit [DecidableEq α] in
theorem Nonchain.tail (h : Nonchain r (a::p)) (c : Cut r [a] p) : Nonchain r p := by
  obtain ⟨x,hx,y,hy,ne,f,g⟩ := h
  rcases List.mem_cons.mp hx with rfl|l
  · rcases List.mem_cons.mp hy with rfl|m
    · exact False.elim (ne rfl)
    exact False.elim (f (c _ (by simp) _ m))
  rcases List.mem_cons.mp hy with rfl|m
  · exact False.elim (g (c _ (by simp) _ l))
  exact ⟨x,l,y,m,ne,f,g⟩
theorem Blocks.votes (s : Strict r) (t : Blocks r p) (u : Uniform r p W) :
    p.Pairwise (Low W) ∧ (Nonchain r p → Balanced false p W) := by
  induction t generalizing W with
  | nil => simp [Nonchain]
  | @one a p c _ ih =>
    obtain ⟨U,V,g⟩ := factor s c u
    obtain ⟨m,e⟩ := ih g.v
    exact ⟨g.combine (by simp) m,fun h => g.lift_right (e (h.tail c))⟩
  | @three a b c p k h _ ih =>
    obtain ⟨U,V,g⟩ := factor s h u
    obtain ⟨m,e⟩ := k.counts s g.u
    exact ⟨g.combine m (ih g.v).1,fun _ => g.lift_left e⟩
end Balance
end

section
namespace Balance
variable {α : Type} [DecidableEq α]
variable {r : α → α → Prop} {p q : List α} {a b c : α} {W : List (List α)}
theorem start (s : Strict r) (ker : ObstructionFree) (u : Ordered r (a::b::c::p) W) :
    Cut r [a] (b::c::p) ∨ (Triple r a b c ∧ Cut r [a,b,c] p) := by
  obtain ⟨d,g⟩ := chart_exists r (a::b::c::p)
  have f := ker d (g.good s u.1.points u.2.1) ((g.third u.1).mp u.2.2)
  by_cases hit : Cover.Crosses d 1
  · have e := Chart.cross (p:=[a,b,c]) (q:=p) g (f hit)
    obtain ⟨U,V,v⟩ := factor s e u.1
    rcases first_three s (v.split u.2.1 u.2.2).1 with l|m
    · left
      intro x i y j
      have j' : y ∈ [b,c]++p := j
      rcases List.mem_append.mp j' with k|k
      · exact l x i y k
      · exact e x (by simpa using Or.inl (List.mem_singleton.mp i) : x ∈ [a,b,c]) y k
    exact .inr ⟨m,e⟩
  exact .inl (Chart.cross (p:=[a]) (q:=b::c::p) g hit)
theorem decompose (s : Strict r) (ker : ObstructionFree) (u : Ordered r p W) :
    Blocks r p := by
  induction n : p.length using Nat.strongRecOn generalizing W p with
  | ind n ih =>
    match p with
    | [] => exact .nil
    | [a] => exact .one (by simp [Cut]) .nil
    | [a,b] =>
      have f := pair_good s u
      exact .one (by simpa [Cut] using f) (.one (by simp [Cut]) .nil)
    | a::b::c::p =>
      rcases start s ker u with l|⟨t,m⟩
      · obtain ⟨U,V,f⟩ := factor s l u.1
        apply Blocks.one l
        exact ih _ (by simp at n; simp;omega) (f.split u.2.1 u.2.2).2 rfl
      · obtain ⟨U,V,f⟩ := factor s m u.1
        apply Blocks.three t m
        exact ih _ (by simp at n;omega) (f.split u.2.1 u.2.2).2 rfl
def Special (r : α → α → Prop) (xs : List α) : Prop :=
  ∃ ys : List α, ys.Perm xs ∧ Blocks r ys
theorem extreme_iff (s : Strict r) (ker : ObstructionFree) (u : Uniform r p W) :
    ¬Balanced true p W ↔ Special r p := by
  constructor
  · intro l
    obtain ⟨q,e,v⟩ := u.arrange s (fun _ x _ y => no_pair l x y)
    exact ⟨q,e,decompose s ker v⟩
  · rintro ⟨q,e,k⟩ ⟨i,x,j,y,z,h,l⟩
    exact low_no_strict (k.votes s (u.replace e)).1
      ⟨i,e.symm.subset x,j,e.symm.subset y,z,h,l⟩
omit [DecidableEq α] in
theorem Nonchain.permute (h : Nonchain r p) (e : q.Perm p) : Nonchain r q := by
  obtain ⟨x,i,y,j,v⟩ := h
  exact ⟨x,e.symm.subset i,y,e.symm.subset j,v⟩
theorem minority (s : Strict r) (ker : ObstructionFree)
    (u : Uniform r p W) (n : Nonchain r p) : Balanced false p W := by
  by_cases z : Balanced true p W
  · obtain ⟨i,x,j,y,v,h,l⟩ := z
    refine ⟨i,x,j,y,v,?_⟩
    simp only [Bool.toNat_true,Bool.toNat_false] at h l ⊢
    omega
  obtain ⟨q,e,k⟩ := (extreme_iff s ker u).mp z
  obtain ⟨i,x,j,y,v,h,l⟩ := (k.votes s (u.replace e)).2 (n.permute e)
  exact ⟨i,e.subset x,j,e.subset y,v,h,l⟩
open Insert.Census
theorem one_third (ok : Insert.Census.Exhaustion)
    (inputs : Balance.Estimates) (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ W.length ≤ 3 * count W a b ∧
        3 * count W a b ≤ 2 * W.length := by
  obtain ⟨a,x,b,y,z,h,l⟩ := minority s (impossible ok inputs) u n
  have f := u.flip x y z
  refine ⟨a,x,b,y,z,?_⟩
  simp only [Bool.toNat_false] at h l
  omega
theorem equality (ok : Insert.Census.Exhaustion)
    (inputs : Balance.Estimates) (s : Strict r) (u : Uniform r p W) :
    (¬∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ W.length < 3 * count W a b ∧
        3 * count W a b < 2 * W.length) ↔ Special r p := by
  rw [← extreme_iff s (impossible ok inputs) u]
  apply not_congr
  constructor
  · rintro ⟨a,x,b,y,z,l,h⟩
    have := u.flip x y z
    exact ⟨a,x,b,y,z,by simp only [Bool.toNat_true];omega⟩
  · rintro ⟨a,x,b,y,z,l,h⟩
    have := u.flip x y z
    simp only [Bool.toNat_true] at l h
    exact ⟨a,x,b,y,z,by omega⟩
end Balance
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
variable {w : Word} {x k : Nat} {p : Nat → Bool}
def last (p : Nat → Bool) : Word → Nat
  | [] => 0
  | i::v => if (i::v).any p then last p v + 1 else 0
theorem last_length (p : Nat → Bool) (w : Word) : last p w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [last,List.length_cons]
    split <;> omega
theorem last_zero (h : w.any p = false) : last p w = 0 := by
  cases w with
  | nil => rfl
  | cons i w => simp only [last,h,Bool.false_eq_true,ite_false]
theorem member_last (nd : w.Nodup) (m : x ∈ w) (a : p x = true) :
    w.idxOf x < last p w := by
  induction w with
  | nil => simp at m
  | cons i w ih =>
    have t : (i::w).any p = true := List.any_eq_true.mpr ⟨x,m,a⟩
    simp only [last,t,ite_true,idxOf_cons_eq]
    split
    · omega
    · next ne =>
      have h := ih (List.nodup_cons.mp nd).2 (by simpa [Ne.symm ne] using m)
      omega
theorem last_le (nd : w.Nodup) :
    last p w ≤ k ↔ ∀ x ∈ w, p x = true → w.idxOf x < k := by
  refine ⟨fun h x m a => Nat.lt_of_lt_of_le (member_last nd m a) h,?_⟩
  intro u
  induction w generalizing k with
  | nil => simp [last]
  | cons i w ih =>
    rw [last]
    split
    · next h =>
      obtain ⟨x,m,b⟩ := List.any_eq_true.mp h
      have low := u _ m b
      have g : last p w ≤ k-1 := by
        apply ih (List.nodup_cons.mp nd).2
        intro j a e
        have ne : i ≠ j := by rintro rfl;exact (List.nodup_cons.mp nd).1 a
        have t := u j (by simp [a]) e
        simp only [idxOf_cons_eq,ne,ite_false] at t
        omega
      omega
    · omega
theorem first_le (_m : x ∈ w) (g : p x = true) : w.findIdx p ≤ w.idxOf x := by
  apply Classical.byContradiction
  intro e
  have t := List.not_of_lt_findIdx (Nat.gt_of_not_le e)
  rw [List.getElem_idxOf] at t
  exact Bool.noConfusion (t.symm.trans g)
theorem le_first (nd : w.Nodup) (e : k ≤ w.length) :
    k ≤ w.findIdx p ↔ ∀ x ∈ w, p x = true → k ≤ w.idxOf x := by
  refine ⟨fun h _ m a => Nat.le_trans h (first_le m a),?_⟩
  intro u
  by_cases h : w.findIdx p < w.length
  · have t := u _ (List.getElem_mem h) List.findIdx_getElem
    rwa [nd.idxOf_getElem] at t
  omega
theorem in_take (nd : w.Nodup) (m : x ∈ w) :
    x ∈ w.take k ↔ w.idxOf x < k := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,l,rfl⟩
    rw [nd.idxOf_getElem]
    omega
  · intro l
    exact ⟨w.idxOf x,by have := List.idxOf_lt_length_of_mem m;omega,List.getElem_idxOf _⟩
theorem sum_eq {α : Type} (l : List α) {f g : α → Int} (h : ∀ a ∈ l, f a = g a) :
    total l f = total l g :=
  Int.le_antisymm (total_le _ (fun a m => Int.le_of_eq (h a m)))
    (total_le _ (fun a m => Int.le_of_eq (h a m).symm))
theorem sum_range {α : Type} (l : List α) (f : α → Int) (k : Nat) (b : k ≤ l.length)
    (h : ∀ j (a : j < l.length), f l[j] = if j < k then 1 else 0) :
    total l f = (k:Int) := by
  induction l generalizing k with
  | nil =>
    have e : k=0 := by simp at b;exact b
    simp [e,total]
  | cons i l ih =>
    have q : f i = if 0 < k then 1 else 0 := h 0 (by simp)
    rw [total,q,ih (k-1) (by simp at b;omega)]
    · split <;> omega
    · intro j a
      have u : f l[j] = if j+1 < k then 1 else 0 := h (j+1) (by simp [a])
      rw [u]
      split <;> split <;> omega
end Slots
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
variable {w d js : Word} {x k n c : Nat}
@[simp] theorem visits_size (n p : Nat) (w : Word) :
    (visits n p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => simp [visits,ih]
theorem visits_bit {n x : Nat} (h : x < n) (w : Word) (p k : Nat)
    (a : k < (visits n p w).length) :
    (visits n p w)[k].testBit x = true ↔ p.testBit x = true ∨ x ∈ w.take k := by
  induction w generalizing p k with
  | nil => simp at a
  | cons i w ih =>
    cases k with
    | zero => simp [visits]
    | succ k =>
      have t : k < (visits n (addName n p i) w).length := by simpa using a
      simp only [visits,List.getElem_cons_succ,ih _ _ t,addName_bit h,List.take_succ_cons,
        List.mem_cons,Bool.or_eq_true,decide_eq_true_eq]
      simp only [or_assoc,eq_comm (a:=i) (b:=x)]
theorem mask_done (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^n)
    (a : k < (visits n 0 w).length) :
    sub c (visits n 0 w)[k] = true ↔ last (Nat.testBit c) w ≤ k := by
  have nd := (orders_ok m).1
  have small (i) (e : c.testBit i = true) : i < n := by
    apply Classical.byContradiction
    intro g
    have q := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide : 2>0) (by omega : n ≤ i)))
    exact Bool.noConfusion (q.symm.trans e)
  have link (i) (e : c.testBit i = true) :
      (visits n 0 w)[k].testBit i = true ↔ w.idxOf i < k := by
    rw [visits_bit (small i e),in_take nd (every_index m (Nat.lt_of_lt_of_le (small i e) len))]
    simp
  rw [sub_true,last_le nd]
  exact ⟨fun h i _ e => (link i e).mp (h i e),
    fun h i e => (link i e).mpr (h i (every_index m (Nat.lt_of_lt_of_le (small i e) len)) e)⟩
theorem finish_eq (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^n) :
    finish n c w = (last (Nat.testBit c) w : Int) := by
  refine sum_range _ _ _ (by rw [visits_size];exact last_length _ _) ?_
  intro j a
  have h := mask_done m len b a
  simp only [Scene.missing,h]
  split <;> split <;> omega
def anyOf (js : Word) (i : Nat) := decide (i ∈ js)
theorem one_seen (m : w ∈ orders d) (len : n ≤ d.length)
    (all : ∀ i ∈ js, i < n) (a : k < (visits n 0 w).length) :
    js.any (fun i => (visits n 0 w)[k].testBit i) = true ↔ w.findIdx (anyOf js) < k := by
  have nd := (orders_ok m).1
  have link (i) (h : i ∈ js) :
      (visits n 0 w)[k].testBit i = true ↔ w.idxOf i < k := by
    rw [visits_bit (all i h),in_take nd (every_index m (Nat.lt_of_lt_of_le (all i h) len))]
    simp
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,h,b⟩
    exact Nat.lt_of_le_of_lt (first_le (every_index m (Nat.lt_of_lt_of_le (all i h) len))
      (show anyOf js i = true from decide_eq_true h)) ((link _ h).mp b)
  · intro l
    rw [visits_size] at a
    have z := Nat.lt_trans l a
    have u : w[w.findIdx (anyOf js)] ∈ js := by
      have g : anyOf js w[w.findIdx (anyOf js)] = true := List.findIdx_getElem
      simpa only [anyOf,decide_eq_true_eq] using g
    exact ⟨_,u,(link _ u).mpr (by rwa [nd.idxOf_getElem])⟩
theorem arrival_eq (m : w ∈ orders d) (len : n ≤ d.length) (all : ∀ i ∈ js, i < n)
    (some : js ≠ []) : arrival n js w = (w.findIdx (anyOf js) : Int)+1 := by
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ some
  have lt : w.findIdx (anyOf js) < w.length := List.findIdx_lt_length_of_exists
    ⟨i,every_index m (Nat.lt_of_lt_of_le (all i h) len),decide_eq_true h⟩
  rw [← Int.natCast_succ]
  refine sum_range _ _ _ (by rw [visits_size];omega) ?_
  intro j a
  simp only [one_seen m len all a]
  split <;> split <;> omega
end Slots
end

section
namespace Slots
open Insert Cover Tercio
variable {e w : Word} {x y i j k : Nat}
theorem insert_erased (m : x ∈ w) : (w.erase x).insertIdx (w.idxOf x) x = w := by
  induction w with
  | nil => simp at m
  | cons a w ih =>
    by_cases h : a = x
    · simp [h]
    have b : x ∈ w := by simpa [Ne.symm h] using m
    simp [List.erase_cons_tail,h,List.idxOf_cons,ih b]
theorem slot_after_erase (m : x ∈ w) : w.idxOf x ≤ (w.erase x).length := by
  have v := List.idxOf_lt_length_of_mem m
  rw [List.length_erase_of_mem m]
  omega
theorem inserted (v : x ∉ e) (l : k ≤ e.length) :
    (e.insertIdx k x).erase x = e ∧ (e.insertIdx k x).idxOf x = k := by
  induction e generalizing k with
  | nil =>
    have i : k=0 := by simpa using l
    simp [i]
  | cons a e ih =>
    have d := not_or.mp (mt List.mem_cons.mpr v)
    cases k with
    | zero => simp
    | succ k =>
      have t := ih d.2 (by simpa using l : k ≤ e.length)
      simp [List.erase_cons_tail,Ne.symm d.1,List.idxOf_cons,t]
def jump (k i : Nat) : Nat := if i < k then i else i+1
theorem jump_iff (k i j : Nat) : jump k i < jump k j ↔ i < j := by
  unfold jump;split <;> split <;> omega
theorem idx_after (ne : y ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf y = jump k (e.idxOf y) := by
  induction k generalizing e with
  | zero => simp [List.idxOf_cons,Ne.symm ne,jump]
  | succ k ih =>
    cases e with
    | nil => simp at l
    | cons a e =>
      have t := ih (by simpa using l : k ≤ e.length)
      by_cases q : a=y
      · simp [q,jump]
      simp only [List.insertIdx_succ_cons,idxOf_cons_eq,q,ite_false,t,jump]
      split <;> split <;> omega
theorem left_of (v : x ∉ e) (ne : y ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf y < (e.insertIdx k x).idxOf x ↔ e.idxOf y < k := by
  rw [(inserted v l).2,idx_after ne l]
  unfold jump;split <;> omega
theorem right_of (v : x ∉ e) (ne : y ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf x < (e.insertIdx k x).idxOf y ↔ k ≤ e.idxOf y := by
  rw [(inserted v l).2,idx_after ne l]
  unfold jump;split <;> omega
theorem neither {z} (a : y ≠ x) (b : z ≠ x) (l : k ≤ e.length) :
    (e.insertIdx k x).idxOf y < (e.insertIdx k x).idxOf z ↔ e.idxOf y < e.idxOf z := by
  rw [idx_after a l,idx_after b l,jump_iff]
end Slots
end

section
namespace Slots
open Insert Cover Tercio
variable {d w e : Word} {x y k : Nat}
def down (d : Word) (x i : Nat) := (d.getD x 0).testBit i
def up (d : Word) (x i : Nat) := down d i x
def lo (d : Word) (x : Nat) (w : Word) := last (down d x) w
def hi (d : Word) (x : Nat) (w : Word) := w.findIdx (up d x)
def Window (d : Word) (x : Nat) (e : Word) (k : Nat) :=
  lo d x e ≤ k ∧ k ≤ hi d x e
structure Reduced (d : Word) (x : Nat) (e : Word) : Prop where
  pm : (x::e).Perm (List.range d.length)
  respects : ∀ i (h : i < d.length) j, d[i].testBit j = true → i ≠ x → j ≠ x →
    e.idxOf j < e.idxOf i
theorem down_get (d : Word) {x : Nat} (a : x < d.length) :
    down d x = Nat.testBit d[x] := by
  funext j
  simp [down,List.getD,List.getElem?_eq_getElem a]
theorem down_small (t : Topological d) {x i} (v : down d x i = true) :
    x < d.length ∧ i < x := by
  by_cases a : x < d.length
  · rw [down_get d a] at v
    exact ⟨a,Balance.goes_back t v⟩
  simp [down,List.getD,List.getElem?_eq_none (Nat.le_of_not_gt a)] at v
theorem hi_len (d : Word) (x : Nat) (e : Word) : hi d x e ≤ e.length :=
  List.findIdx_le_length
theorem Window.len (h : Window d x e k) : k ≤ e.length := Nat.le_trans h.2 (hi_len _ _ _)
namespace Reduced
variable (p : Reduced d x e)
include p
theorem nd : e.Nodup :=
  (List.nodup_cons.mp (p.pm.nodup_iff.mpr List.nodup_range)).2
theorem fresh : x ∉ e := (List.nodup_cons.mp (p.pm.nodup_iff.mpr List.nodup_range)).1
theorem old (hx : y < d.length) (b : y ≠ x) : y ∈ e := by
  have g := p.pm.symm.subset (List.mem_range.mpr hx)
  simpa [b] using g
theorem full (t : Topological d) (h : Window d x e k) : e.insertIdx k x ∈ orders d := by
  apply mem_orders.mpr
  refine ⟨(List.perm_insertIdx x e h.len).trans p.pm,?_⟩
  intro i a j b
  have pred := Balance.goes_back t b
  by_cases f : i=x
  · subst i
    have ne := Nat.ne_of_lt pred
    apply (left_of p.fresh ne h.len).mpr
    exact (last_le p.nd).mp h.1 j (p.old (Nat.lt_trans pred a) ne) (by rwa [down_get d a])
  by_cases g : j=x
  · subst j
    apply (right_of p.fresh f h.len).mpr
    exact (le_first p.nd h.len).mp h.2 i (p.old a f) (by rwa [up,down_get d a])
  exact (neither g f h.len).mpr (p.respects _ a _ b f g)
end Reduced
theorem reduced_of (l : k ≤ e.length) (a : e.insertIdx k x ∈ orders d) :
    Reduced d x e := by
  have u := mem_orders.mp a
  refine ⟨(List.perm_insertIdx x e l).symm.trans u.1,?_⟩
  intro i h j b f g
  exact (neither g f l).mp (u.2 _ h _ b)
theorem legal_of (t : Topological d) (l : k ≤ e.length) (a : e.insertIdx k x ∈ orders d) :
    Window d x e k := by
  have p := reduced_of l a
  have u := mem_orders.mp a
  constructor
  · apply (last_le p.nd).mpr
    intro i _ h
    obtain ⟨b,v⟩ := down_small t h
    apply (left_of p.fresh (Nat.ne_of_lt v) l).mp
    exact u.2 x b i (by rwa [down_get d b] at h)
  · apply (le_first p.nd l).mpr
    intro i _ h
    unfold up at h
    obtain ⟨b,v⟩ := down_small t h
    apply (right_of p.fresh (Nat.ne_of_gt v) l).mp
    exact u.2 i b x (by rwa [down_get d b] at h)
theorem erase_properties (t : Topological d) (a : w ∈ orders d) (b : x < d.length) :
    Reduced d x (w.erase x) ∧ Window d x (w.erase x) (w.idxOf x) := by
  have m := every_index a b
  have g : (w.erase x).insertIdx (w.idxOf x) x ∈ orders d := by rwa [insert_erased m]
  exact ⟨reduced_of (slot_after_erase m) g,legal_of t (slot_after_erase m) g⟩
end Slots
end

section
namespace Slots
open Insert Cover Tercio
variable {d w e : Word} {x k : Nat}
theorem lo_fixed (t : Topological d) (p : Reduced d x e) (l : Window d x e k) :
    lo d x (e.insertIdx k x) = lo d x e := by
  have nd := (orders_ok (p.full t l)).1
  apply Nat.le_antisymm
  · apply (last_le nd).mpr
    intro i m a
    have ne := Nat.ne_of_lt (down_small t a).2
    have g : i ∈ e := ((List.mem_insertIdx l.len).mp m).resolve_left ne
    have lt := (last_le p.nd).mp l.1 _ g a
    rw [idx_after ne l.len,jump,if_pos lt]
    exact member_last p.nd g a
  · apply (last_le p.nd).mpr
    intro i m a
    have ne := Nat.ne_of_lt (down_small t a).2
    have g : i ∈ e.insertIdx k x := (List.mem_insertIdx l.len).mpr (.inr m)
    have h := member_last nd g a
    rw [idx_after ne l.len,jump] at h
    unfold lo
    split at h <;> omega
theorem hi_fixed (t : Topological d) (p : Reduced d x e) (l : Window d x e k) :
    hi d x (e.insertIdx k x) = hi d x e + 1 := by
  have nd := (orders_ok (p.full t l)).1
  have len : (e.insertIdx k x).length = e.length+1 := by
    rw [List.length_insertIdx,if_pos l.len]
  apply Nat.le_antisymm
  · have m := hi_len d x (e.insertIdx k x)
    change (e.insertIdx k x).findIdx (up d x) ≤ e.findIdx (up d x) + 1
    by_cases h : e.findIdx (up d x) < e.length
    · have a : up d x e[e.findIdx (up d x)] = true := List.findIdx_getElem
      have ne := Nat.ne_of_gt (down_small t a).2
      have g : e[e.findIdx (up d x)] ∈ e.insertIdx k x :=
        (List.mem_insertIdx l.len).mpr (.inr (List.getElem_mem h))
      have f := first_le g a
      rw [idx_after ne l.len,p.nd.idxOf_getElem,jump] at f
      split at f <;> omega
    · unfold hi at m
      omega
  · apply (le_first nd (by rw [len];exact Nat.succ_le_succ (hi_len _ _ _))).mpr
    intro i m a
    have ne := Nat.ne_of_gt (down_small t a).2
    have g : i ∈ e := ((List.mem_insertIdx l.len).mp m).resolve_left ne
    have b : hi d x e ≤ e.idxOf i := first_le g a
    have c := Nat.le_trans l.2 b
    rw [idx_after ne l.len,jump,if_neg (Nat.not_lt_of_le c)]
    omega
theorem ends (t : Topological d) (a : w ∈ orders d) (b : x < d.length) :
    lo d x w = lo d x (w.erase x) ∧ hi d x w = hi d x (w.erase x)+1 := by
  obtain ⟨p,h⟩ := erase_properties t a b
  have f := lo_fixed t p h
  have g := hi_fixed t p h
  rw [insert_erased (every_index a b)] at f g
  exact ⟨f,g⟩
def reflected (d : Word) (x : Nat) (w : Word) : Nat :=
  lo d x (w.erase x) + hi d x (w.erase x) - w.idxOf x
def mirror (d : Word) (x : Nat) (w : Word) : Word :=
  (w.erase x).insertIdx (reflected d x w) x
theorem reflection (t : Topological d) (a : w ∈ orders d) (b : x < d.length) :
    mirror d x w ∈ orders d ∧ mirror d x (mirror d x w) = w ∧
    pos w x + pos (mirror d x w) x = (lo d x w : Int) + ((hi d x w : Int)+1) := by
  obtain ⟨p,l,r⟩ := erase_properties t a b
  have h : Window d x (w.erase x) (reflected d x w) := by
    unfold reflected Window;omega
  have z : (mirror d x w).erase x = w.erase x ∧ (mirror d x w).idxOf x = reflected d x w :=
    inserted p.fresh h.len
  refine ⟨p.full t h,?_,?_⟩
  · change ((mirror d x w).erase x).insertIdx
      (lo d x ((mirror d x w).erase x) + hi d x ((mirror d x w).erase x) -
        (mirror d x w).idxOf x) x = w
    rw [z.1,z.2,show lo d x (w.erase x)+hi d x (w.erase x)-reflected d x w =
        w.idxOf x by unfold reflected;omega]
    exact insert_erased (every_index a b)
  · obtain ⟨m,n⟩ := ends t a b
    rw [pos,pos,z.2,reflected,m,n]
    omega
theorem reflect_perm (t : Topological d) (b : x < d.length) :
    ((orders d).map (mirror d x)).Perm (orders d) := by
  refine same (map_unique (nodup_orders d) ?_) (nodup_orders d) ?_
  · intro a h c k l
    have e := congrArg (mirror d x) l
    rwa [(reflection t h b).2.1,(reflection t k b).2.1] at e
  · intro w
    rw [List.mem_map]
    exact ⟨by rintro ⟨_,m,rfl⟩;exact (reflection t m b).1,
      fun m => ⟨_,(reflection t m b).1,(reflection t m b).2.1⟩⟩
theorem perm_total {α : Type} {s t : List α} (e : s.Perm t) (f : α → Int) :
    total s f = total t f := by
  rw [← mass_map,← mass_map]
  exact mass_perm (e.map f)
theorem mean_identity (t : Topological d) (b : x < d.length) :
    total (orders d) (fun w => pos w x + pos w x) =
    total (orders d) (fun w => (lo d x w : Int) + ((hi d x w : Int)+1)) := by
  have e := perm_total (reflect_perm t b) (fun w => pos w x)
  rw [← mass_map,List.map_map,mass_map] at e
  simp only [Function.comp_def] at e
  rw [total_add]
  have z : total (orders d) (fun w => pos w x + pos (mirror d x w) x) =
      total (orders d) (fun w => (lo d x w : Int) + ((hi d x w : Int)+1)) :=
    sum_eq _ (fun _ m => (reflection t m b).2.2)
  rwa [total_add,e] at z
end Slots
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
variable {d w : Word} {s : Scene} {i : Nat}
theorem earlier_eq (h : s.fits d) (a : i < s.codes.length) :
    s.earlier i = (s.ambient d).getD i 0 := by
  have b := s.first h
  have g : i < (s.ambient d).length := Nat.lt_of_lt_of_le a (Scene.long_enough h)
  have f : s.codes[i] = (s.ambient d)[i] := by
    have q := congrArg (fun l : Word => l[i]?) b
    simpa [List.getElem?_take,a,List.getElem?_eq_getElem g] using q.symm
  simp [Scene.earlier,List.getD,List.getElem?_eq_getElem a,List.getElem?_eq_getElem g,f]
theorem finish_pred (t : Topological d) (h : s.fits d) (a : i < s.codes.length)
    (m : w ∈ orders (s.ambient d)) :
    finish s.codes.length (s.earlier i) w = (lo (s.ambient d) i w : Int) := by
  have v := Scene.long_enough h
  have g := Nat.lt_of_lt_of_le a v
  have q : s.earlier i < 2 ^ s.codes.length := by
    rw [earlier_eq h a,List.getD,List.getElem?_eq_getElem g,Option.getD_some]
    exact Nat.lt_of_lt_of_le ((s.order t).earlier i g)
      (Nat.pow_le_pow_right (by decide : 2>0) (Nat.le_of_lt a))
  rw [finish_eq m v q,earlier_eq h a]
  rfl
theorem succ_first (h : s.fits d) (b : s.after i ≠ [])
    (m : w ∈ orders (s.ambient d)) :
    (hi (s.ambient d) i w : Int) + 1 ≤ arrival s.codes.length (s.after i) w := by
  have g (j) (y : j ∈ s.after i) : j < s.codes.length :=
    List.mem_range.mp (List.mem_filter.mp y).1
  rw [arrival_eq m (Scene.long_enough h) g b]
  have z : hi (s.ambient d) i w ≤ w.findIdx (anyOf (s.after i)) := by
    apply List.findIdx_le_findIdx
    intro x _ v
    have k : x ∈ s.after i := by simpa [anyOf] using v
    have f := (List.mem_filter.mp k).2
    rw [earlier_eq h (g _ k)] at f
    exact f
  omega
theorem successor (t : Topological d) (h : s.fits d) (i : Nat) :
    s.bound d (.successor i) := by
  intro valid
  have a : i < s.codes.length := by
    simp only [Scene.available,Scene.eligible,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.2
  have b : s.after i ≠ [] := by
    intro f
    simp [Scene.available,f] at valid
  have key := mean_identity (s.order t) (Nat.lt_of_lt_of_le a (Scene.long_enough h))
  have p := total_le (orders (s.ambient d)) (g := arrival s.codes.length (s.after i))
    (fun w m => succ_first h b (w:=w) m)
  have z := sum_eq (orders (s.ambient d))
    (f:=finish s.codes.length (s.earlier i))
    (g:=fun w => (lo (s.ambient d) i w : Int)) (fun w m => finish_pred t h a m)
  rw [total_add,total_add,← z] at key
  simp only [Scene.ordinary,Scene.value,Scene.error,Scene.waitTime,total_mul,total_sub,total_add]
  omega
end Slots
end

section
namespace Slots
open Insert Cover Tercio Insert.Census
structure Seven (d : Word) : Prop where
  height : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i, s.bound d (.height i)
  gap : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.gap i j)
  nested : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.nested i j)
  both : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.both i j)
  wait : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j k, s.bound d (.wait i j k)
  slope : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ i j, s.bound d (.slope i j)
  late : ∀ s : Scene, s.live = true → s.stem.length ≤ 12 → s.fits d → ∀ c j, s.bound d (.late c j)
theorem complete {d : Word} (t : Topological d) (p : Seven d) : RankBounds d :=
  ⟨p.height,fun _ _ _ h i => successor t h i,p.gap,p.nested,p.both,p.wait,p.slope,p.late⟩
def Bounds : Prop := ∀ d : Word, Topological d → Gap.Rare d → 4 ≤ d.length →
  Gap.Early (Balance.raiseBy 100 d) ∧ Seven (Balance.raiseBy 100 d)
theorem sufficient (b : Bounds) : Balance.Estimates := by
  intro d t q h
  exact ⟨(b d t q h).1,complete (Balance.raise_rare t q 100).1 (b d t q h).2⟩
open Balance
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
theorem one_third (ok : Insert.Census.Exhaustion) (b : Bounds)
    (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length ≤ 3 * Balance.count W x y ∧ 3 * Balance.count W x y ≤ 2 * W.length :=
  Balance.one_third ok (sufficient b) s u n
theorem equality (ok : Insert.Census.Exhaustion) (b : Bounds)
    (s : Strict r) (u : Uniform r p W) :
    (¬∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length < 3 * Balance.count W x y ∧ 3 * Balance.count W x y < 2 * W.length) ↔
      Special r p :=
  Balance.equality ok (sufficient b) s u
end Slots
end

section
namespace Balance
open Cover Tercio Insert
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {xs : List α} {W : List (List α)} {d : Word} {x y : α}
def lowQ (W : List (List α)) (x y : α) : Prop :=
  300000000 * count W y x ≤ 100000003 * W.length
def center (W : List (List α)) (x : α) : Int :=
  total W (fun w => (w.idxOf x:Int)+1)
def Direction : Prop := ∀ d : Word, Topological d →
  ∀ i j, i < d.length → j < d.length → i ≠ j →
  300000000 * (orders d).countP (vote i j) ≤ 100000003 * (orders d).length →
    center (orders d) i < center (orders d) j
def QPair (xs : List α) (W : List (List α)) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧
    100000003 * W.length < 300000000 * count W x y ∧
    100000003 * W.length < 300000000 * count W y x
def QOrdered (r : α → α → Prop) (xs : List α) (W : List (List α)) : Prop :=
  Uniform r xs W ∧ Top r xs ∧ xs.Pairwise (lowQ W)
theorem Chart.qorder (g : Chart r xs d) (u : Uniform r xs W) :
    xs.Pairwise (lowQ W) ↔ Gap.Rare d := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro p i j lt e
    rw [g.length] at e
    have a := Nat.lt_trans lt e
    rw [g.mass u,g.votes u a e]
    exact p i j a e lt
  · intro p i j a b lt
    have j' : j < d.length := by rw [g.length];exact b
    have f := p i j lt j'
    rwa [g.mass u,g.votes u a b] at f
theorem Chart.center_eq (g : Chart r xs d) (u : Uniform r xs W) (a : x ∈ xs) :
    center (orders d) (xs.idxOf x) = center W x := by
  unfold center
  rw [← mass_map, ← mass_perm ((g.identify u).map _),List.map_map,← mass_map W]
  apply congrArg Tercio.mass
  apply List.map_congr_left
  intro w m
  simp only [Function.comp_apply,number_pos (u.perm m).subset a]
theorem Uniform.mean_order (u : Uniform r xs W) (s : Strict r) (z : Direction)
    (a : x ∈ xs) (b : y ∈ xs) (k : x ≠ y) (l : lowQ W x y) :
    center W x < center W y := by
  obtain ⟨p,e,t⟩ := exists_ext s u.points
  obtain ⟨d,g⟩ := chart_exists r p
  have v := u.replace e
  have nx := e.symm.subset a
  have ny := e.symm.subset b
  have i := List.idxOf_lt_length_iff.mpr nx
  have j := List.idxOf_lt_length_iff.mpr ny
  rw [← g.center_eq v nx,← g.center_eq v ny]
  apply z d (g.good s v.points t) _ _ (by rwa [g.length]) (by rwa [g.length]) (distinct_index nx ny k)
  rw [g.mass v,g.votes v i j,List.getElem_idxOf i,List.getElem_idxOf j]
  exact l
theorem Uniform.arrangeQ (u : Uniform r xs W) (s : Strict r) (z : Direction)
    (no : ¬QPair xs W) : ∃ p : List α, p.Perm xs ∧ QOrdered r p W := by
  obtain ⟨p,e,g⟩ := sorted (p:=fun x y => center W x ≤ center W y) xs
    (fun _ _ _ _ _ _ => Int.le_trans) (fun _ _ _ _ => Int.le_total _ _)
  have f : p.Pairwise (lowQ W) := by
    refine List.Pairwise.imp_of_mem ?_ g
    intro x y a b rxy
    have a' := e.subset a
    have b' := e.subset b
    by_cases xy : x = y
    · subst y
      have c : ¬0 < count W x x := by
        intro h
        obtain ⟨_,_,m⟩ := List.countP_pos_iff.mp h
        simp [before] at m
      unfold lowQ
      omega
    apply Classical.byContradiction
    intro h
    have l : lowQ W y x := Nat.le_of_not_lt (fun large =>
      no ⟨x,a',y,b',xy,large,Nat.lt_of_not_ge h⟩)
    exact Int.not_lt_of_ge rxy (u.mean_order s z b' a' (Ne.symm xy) l)
  refine ⟨p,e,u.replace e,?_,f⟩
  apply (top_iff s (e.nodup_iff.mpr u.points)).mpr
  apply List.Pairwise.imp_of_mem _ f
  intro a b x y k j
  have neq : b ≠ a := by rintro rfl;exact s.irrefl _ j
  have a1 := u.flip (e.subset y) (e.subset x) neq
  have a2 := u.zero (e.subset y) (e.subset x) j
  have a3 := u.pos s
  unfold lowQ at k
  omega
end Balance
end

section
namespace Balance
open Cover
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {a b c : α} {W U V : List (List α)} {p q : List α}
namespace Factor
variable (f : Factor r p q U V W)
include f
theorem lowQ_left (x : a ∈ p) (y : b ∈ p) : lowQ W a b ↔ lowQ U a b := by
  unfold lowQ
  rw [f.left y x,f.length,← Nat.mul_assoc,← Nat.mul_assoc (100000003:Nat)]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (f.v.pos f.s),fun h => Nat.mul_le_mul_right _ h⟩
theorem lowQ_right (x : a ∈ q) (y : b ∈ q) : lowQ W a b ↔ lowQ V a b := by
  unfold lowQ
  rw [f.right y x,f.length,Nat.mul_left_comm,Nat.mul_left_comm (100000003:Nat)]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (f.u.pos f.s),fun h => Nat.mul_le_mul_left _ h⟩
theorem qsplit (t : Top r (p++q)) (m : (p++q).Pairwise (lowQ W)) :
    QOrdered r p U ∧ QOrdered r q V := by
  have h := f.split_top t
  have k := List.pairwise_append.mp m
  exact ⟨⟨f.u,h.1,List.Pairwise.imp_of_mem (fun x y => (f.lowQ_left x y).mp) k.1⟩,
    ⟨f.v,h.2,List.Pairwise.imp_of_mem (fun x y => (f.lowQ_right x y).mp) k.2.1⟩⟩
end Factor
theorem gapbad2 : ¬ Gap.Rare [0,0] := by
  intro t
  exact (by decide : ¬(300000000*(orders [0,0]).countP (vote 0 1) ≤ 100000003*(orders [0,0]).length))
    (t 0 1 (by decide) (by decide))
theorem gapbad000 : ¬ Gap.Rare [0,0,0] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem gapbad002 : ¬ Gap.Rare [0,0,2] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem gapbad003 : ¬ Gap.Rare [0,0,3] := by
  intro t
  have h := t 0 1 (by decide) (by decide)
  revert h;decide
theorem gapbad010 : ¬ Gap.Rare [0,1,0] := by
  intro t
  have h := t 1 2 (by decide) (by decide)
  revert h;decide
theorem pair_goodQ (s : Strict r) (u : QOrdered r [a,b] W) : r a b := by
  obtain ⟨d,g⟩ := chart_exists r [a,b]
  have z := g.length
  have h := g.good s u.1.points u.2.1
  have t := (g.qorder u.1).mp u.2.2
  obtain ⟨i,j,rfl⟩ : ∃ i j, d = [i,j] := by
    match d with
    | [i,j] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at z
  have x : i < 1 := h.earlier 0 (by simp)
  have y : j < 2 := h.earlier 1 (by simp)
  have e : i = 0 := by omega
  subst i
  have f : j = 0 ∨ j = 1 := by omega
  rcases f with rfl|rfl
  · exact False.elim (gapbad2 t)
  exact (g.edge 0 1 (by simp) (by simp)).mp (by decide)
theorem first_threeQ (s : Strict r) (u : QOrdered r [a,b,c] W) :
    Cut r [a] [b,c] ∨ Triple r a b c := by
  obtain ⟨d,g⟩ := chart_exists r [a,b,c]
  have t := g.good s u.1.points u.2.1
  have q := (g.qorder u.1).mp u.2.2
  obtain ⟨i,j,rfl,x,y⟩ := triple_codes t g.length
  have ab : i.testBit 0 = true ↔ r a b := g.edge 0 1 (by simp) (by simp)
  have ac : j.testBit 0 = true ↔ r a c := g.edge 0 2 (by simp) (by simp)
  have bc : j.testBit 1 = true ↔ r b c := g.edge 1 2 (by simp) (by simp)
  have back := (top_iff s u.1.points).mp u.2.1
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at back
  have f : i=0 ∨ i=1 := by omega
  rcases f with rfl|rfl
  · have e : j=1 := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (gapbad000 q)
      · rfl
      · exact False.elim (gapbad002 q)
      · exact False.elim (gapbad003 q)
    subst j
    right
    exact ⟨ac.mp (by decide),fun r => (by decide : ¬(0:Nat).testBit 0 = true) (ab.mpr r),
      back.1 b (.inl rfl),fun r => (by decide : ¬(1:Nat).testBit 1 = true) (bc.mpr r),
      back.2.1 c rfl⟩
  · have ab' := ab.mp (by decide)
    have ac' : r a c := by
      have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases k with rfl|rfl|rfl|rfl
      · exact False.elim (gapbad010 q)
      · exact ac.mp (by decide)
      · exact s.trans ab' (bc.mp (by decide))
      · exact ac.mp (by decide)
    left
    intro x h z l
    obtain rfl := List.mem_singleton.mp h
    rcases List.mem_cons.mp l with rfl|m
    · exact ab'
    obtain rfl := List.mem_singleton.mp m
    exact ac'
theorem qstart (s : Strict r) (ker : GapFree) (u : QOrdered r (a::b::c::p) W) :
    Cut r [a] (b::c::p) ∨ (Triple r a b c ∧ Cut r [a,b,c] p) := by
  obtain ⟨d,g⟩ := chart_exists r (a::b::c::p)
  have f := ker d (g.good s u.1.points u.2.1) ((g.qorder u.1).mp u.2.2)
  by_cases hit : Cover.Crosses d 1
  · have e := Chart.cross (p:=[a,b,c]) (q:=p) g (f hit)
    obtain ⟨U,V,v⟩ := factor s e u.1
    rcases first_threeQ s (v.qsplit u.2.1 u.2.2).1 with l|m
    · left
      intro x i y j
      have j' : y ∈ [b,c]++p := j
      rcases List.mem_append.mp j' with k|k
      · exact l x i y k
      · exact e x (by simpa using Or.inl (List.mem_singleton.mp i) : x ∈ [a,b,c]) y k
    exact .inr ⟨m,e⟩
  exact .inl (Chart.cross (p:=[a]) (q:=b::c::p) g hit)
theorem qdecompose (s : Strict r) (ker : GapFree) (u : QOrdered r p W) :
    Blocks r p := by
  induction n : p.length using Nat.strongRecOn generalizing W p with
  | ind n ih =>
    match p with
    | [] => exact .nil
    | [a] => exact .one (by simp [Cut]) .nil
    | [a,b] =>
      have f := pair_goodQ s u
      exact .one (by simpa [Cut] using f) (.one (by simp [Cut]) .nil)
    | a::b::c::p =>
      rcases qstart s ker u with l|⟨t,m⟩
      · obtain ⟨U,V,f⟩ := factor s l u.1
        apply Blocks.one l
        exact ih _ (by simp at n; simp;omega) (f.qsplit u.2.1 u.2.2).2 rfl
      · obtain ⟨U,V,f⟩ := factor s m u.1
        apply Blocks.three t m
        exact ih _ (by simp at n;omega) (f.qsplit u.2.1 u.2.2).2 rfl
end Balance
end

section
namespace Brightwell
open Balance Insert.Census Insert
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
theorem split (ok : Insert.Census.Exhaustion) (order : Direction) (b : Slots.Bounds)
    (s : Strict r) (u : Uniform r p W) : ¬QPair p W ↔ Special r p := by
  constructor
  · intro no
    obtain ⟨q,e,v⟩ := u.arrangeQ s order no
    exact ⟨q,e,qdecompose s (no_core ok (Slots.sufficient b)) v⟩
  · intro k
    obtain ⟨q,e,t⟩ := k
    have low := low_no_strict (t.votes s (u.replace e)).1
    rintro ⟨x,a,y,c,xy,m,n⟩
    exact low ⟨x,e.symm.subset a,y,e.symm.subset c,xy,
      by simp only [Bool.toNat_true];omega⟩
theorem gap (ok : Insert.Census.Exhaustion) (order : Direction) (b : Slots.Bounds)
    (s : Strict r) (u : Uniform r p W) (other : ¬ Special r p) :
    ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      100000003 * W.length < 300000000 * Balance.count W x y ∧
      300000000 * Balance.count W x y < 199999997 * W.length := by
  have yes : QPair p W := Classical.byContradiction
    (fun no => other ((split ok order b s u).mp no))
  obtain ⟨x,a,y,c,xy,m,n⟩ := yes
  have v := u.flip a c xy
  exact ⟨x,a,y,c,xy,m,by omega⟩
theorem dichotomy (ok : Insert.Census.Exhaustion) (order : Direction) (b : Slots.Bounds)
    (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    (∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ W.length ≤ 3 * Balance.count W x y ∧
       3 * Balance.count W x y ≤ 2 * W.length) ∧
    ((¬QPair p W) ↔ Special r p) ∧
    ((¬∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ W.length < 3 * Balance.count W x y ∧
       3 * Balance.count W x y < 2 * W.length) ↔ Special r p) :=
  ⟨Slots.one_third ok b s u n,split ok order b s u,Slots.equality ok b s u⟩
end Brightwell
end

section
namespace Rank
open Cover Insert Tercio Slots
def N (d : Word) : Int := (orders d).length
def H (d : Word) (i : Nat) : Int := total (orders d) (fun w => pos w i)
def M (d : Word) (c : Nat) : Int := total (orders d) (fun w => (last c.testBit w : Int))
def W (d : Word) (i : Nat) : Int := H d i - M d (d.getD i 0)
def V (d : Word) (i j : Nat) : Int := ((orders d).countP (vote i j) : Int)
def between (d : Word) (i j : Nat) : Nat :=
  (List.range i).countP (fun k => (d.getD i 0).testBit k &&
    decide ((d.getD j 0) &&& (d.getD k 0) = d.getD j 0))
def Parallel (d : Word) (i j : Nat) : Prop :=
  i < j ∧ j < d.length ∧ (d.getD j 0).testBit i = false
def wt (n c : Nat) := (List.range n).countP c.testBit
def lost (n c : Nat) (w : Word) :=
  decide (w.findIdx (fun i => decide (n-1 ≤ i)) < last c.testBit w)
def B (d : Word) (n c : Nat) : Int := ((orders d).countP (lost n c) : Int)
def factor (n c j : Nat) : Int :=
  let v := j - wt n c
  if v < 3 then 0 else 5 * ((v : Int)+3)
def Late (d : Word) (n c j : Nat) : Prop :=
  1000000*(6*27345*H d (j-1)) ≤ 1000000*(6*(20000*(j:Int)+60948)*N d +
    6*7345*M d c + 27345*factor n c j*B d n c) + 3*6*27345*N d
structure Pairs (d : Word) : Prop where
  distance : ∀ i j, i < j → j < d.length →
    3*12500000*(H d j-H d i) + 3*((j-i:Nat):Int)*N d ≥ 2*12500000*((j-i:Nat):Int)*N d ∧
    12*12500000*(H d j-H d i)+12*((j-i:Nat):Int)*N d ≥ 12500000*(9*((j-i:Nat):Int)-2)*N d
  nested : ∀ i j, Parallel d i j → InMask (d.getD j 0) (d.getD i 0) →
    i < 12 → 12*1000000*(H d j-H d i)+12*N d ≥
      1000000*(4*N d + 3*(H d i-M d (d.getD j 0)+(between d i j:Int)*N d))
  two : ∀ i j, Parallel d i j →
    2000*(H d j-H d i) ≥ 774*N d + 147*(W d i+W d j)
  one : ∀ i j, Parallel d i j → ∀ k, k=i ∨ k=j →
    5000*(H d j-H d i) ≥ 2265*N d + 469*W d k
  slope : ∀ i j, Parallel d i j → 
    100000000*(3*(H d j-H d i) + 15*V d i j) + 3*N d ≥ 700000000*N d
def Tight (d : Word) :=
  ∀ i, i < d.length → -211*N d ≤ 125*(H d i-((i:Int)+1)*N d) ∧
    125*(H d i-((i:Int)+1)*N d) ≤ 211*N d
structure Facts (d : Word) : Prop where
  close : Tight d
  first : d.count 0 = 2 → 200000000*H d 0 ≤ 300000006*N d
  early : Gap.Early d
  pair : Pairs d
  late : ∀ n c j, 1 ≤ j → j ≤ n → c < 2^(n-1) → c ∈ d.drop n → n ≤ 12 → Late d n c j
def Inputs : Prop := ∀ d : Word, Topological d → Gap.Rare d → 4 ≤ d.length →
  Facts (Balance.raiseBy 100 d)
theorem mass_pos {d : Word} (t : Topological d) : 0 < N d :=
  by have h := List.length_pos_iff.mpr (orders_nonempty t);unfold N;omega
theorem M_nonneg (d : Word) (c : Nat) : 0 ≤ M d c :=
  total_nonneg _ (fun _ => Int.natCast_nonneg _)
theorem M_zero (d : Word) : M d 0 = 0 := by
  apply total_zero
  intro w
  have e : w.any (Nat.testBit 0) = false := List.any_eq_false.mpr
    (by intro i _;simp)
  simp [last_zero e]
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census Balance
variable {d : Word} {s : Scene}
theorem pad_crown (d : Word) : pad (crown d) = crown (pad d) := by
  have u : raiseCode (2^d.length-1) = 2^(d.length+1)-1 := by
    have := Nat.two_pow_pos d.length
    rw [raiseCode,Nat.pow_succ]
    omega
  simp [crown,pad,u]
theorem pad_raise (n : Nat) (d : Word) : pad (raiseBy n d) = raiseBy n (pad d) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [raiseBy,pad_crown,ih]
theorem pad_rare (q : Gap.Rare d) : Gap.Rare (pad d) := by
  intro i j h b
  rw [padded_length] at b
  cases j with
  | zero => omega
  | succ j =>
    rw [← (pad_orders d).length_eq,← (pad_orders d).countP_eq,List.length_map,List.countP_map]
    cases i with
    | zero =>
      have f : (orders d).countP (vote 0 (j+1) ∘ shift) = 0 := by
        apply List.countP_eq_zero.mpr
        intro w _; simp [vote,shift]
      simp [f]
    | succ i =>
      have e : vote (i+1) (j+1) ∘ shift = vote i j := by
        funext w
        exact shift_vote w i j
      rw [e]
      exact q i j (by omega) (by omega)
theorem both_sides (u : Inputs) (t : Topological d) (q : Gap.Rare d) (l : 4 ≤ d.length) :
    Facts (raiseBy 100 d) ∧ Facts (pad (raiseBy 100 d)) := by
  refine ⟨u d t q l,?_⟩
  rw [pad_raise]
  exact u _ (pad_order t) (pad_rare q) (by simp;omega)
theorem ambient_facts (s : Scene) (u : Facts d) (v : Facts (pad d)) : Facts (s.ambient d) := by
  cases e : s.aug <;> simp only [Scene.ambient,e,Bool.false_eq_true,ite_true,ite_false] <;> assumption
theorem pending (h : s.fits d) {c : Nat} (a : c ∈ s.request.need) :
    c ∈ d.drop s.stem.length := by
  obtain ⟨l,rfl,_,_,p⟩ := h
  simpa using p c a
theorem two_only (h : s.fits d) (a : s.live = true) (b : s.aug = false)
    (e : s.stem.count 0 = 2) : d.count 0 = 2 := by
  have k : 0 ∈ s.request.ban := by simpa [Scene.live,b] using a
  obtain ⟨l,rfl,_,g,_⟩ := h
  rw [List.count_append,List.count_eq_zero.mpr (g 0 k),e]
theorem ppair (h : s.fits d) {i j : Nat} (x : s.parallel i j = true) :
    Parallel (s.ambient d) i j ∧ i < s.codes.length ∧ j < s.codes.length := by
  have a := Scene.long_enough h
  simp only [Scene.parallel,Scene.pair,Scene.eligible,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at x
  have v : j < s.codes.length := by omega
  have g : (s.earlier j).testBit i = false := by exact x.2
  rw [earlier_eq h v] at g
  exact ⟨⟨by omega,by omega,g⟩,by omega,v⟩
theorem wait_sum (t : Topological d) (h : s.fits d) {i : Nat} (a : i < s.codes.length) :
    total (orders (s.ambient d)) (s.waitTime i) = W (s.ambient d) i := by
  unfold Scene.waitTime W H M
  rw [total_sub]
  congr 1
  apply sum_eq
  intro w m
  rw [finish_pred t h a m]
  rfl
theorem shorten (p : Nat → Bool) {i n : Nat} (a : i ≤ n)
    (e : ∀ k, i ≤ k → p k = false) : (List.range n).countP p = (List.range i).countP p := by
  induction n with
  | zero =>
    have u : i=0 := by omega
    rw [u]
  | succ n ih =>
    by_cases h : i ≤ n
    · simp [List.range_succ,List.countP_append,e n h,ih h]
    · have u : i=n+1 := by omega
      rw [u]
theorem between_eq (t : Topological d) (h : s.fits d) {i j : Nat}
    (a : i < s.codes.length) (b : j < s.codes.length) :
    s.between i j = between (s.ambient d) i j := by
  have u := Scene.long_enough h
  unfold Scene.between between
  rw [earlier_eq h a,earlier_eq h b,shorten _ (Nat.le_of_lt a)]
  · apply List.countP_congr
    intro k x
    have e := Nat.lt_trans (List.mem_range.mp x) a
    simp [earlier_eq h e,sub,Cover.included]
  · intro k x
    have z : ((s.ambient d).getD i 0).testBit k = false := by
      have g := Nat.lt_of_lt_of_le a u
      rw [List.getD,List.getElem?_eq_getElem g,Option.getD_some]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ((s.order t).earlier i g)
        (Nat.pow_le_pow_right (by decide : 2>0) x))
    rw [z];rfl
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census Balance
variable {d : Word} {s : Scene}
theorem combined (u : Facts d) (i j : Nat) (a : i < j) (b : j < d.length) :
    10000*(Scene.spacing (j-i) * N d) ≤ 300000000*(H d j-H d i) + 24*((j-i:Nat):Int)*N d := by
  have ai : 0 ≤ ((j-i:Nat):Int)*N d := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [Int.natCast_sub (Nat.le_of_lt a),Int.sub_mul] at ai
  obtain ⟨p,q⟩ := u.pair.distance _ _ a b
  have x := (u.close i (by omega)).2
  have y := (u.close j b).1
  unfold Scene.spacing
  simp only [Int.natCast_sub (Nat.le_of_lt a),Int.sub_mul,Int.add_mul,Int.one_mul,
    Int.mul_assoc] at p q x y ⊢
  simp only [Int.max_def]
  split <;> split <;> simp only [Int.sub_mul,Int.mul_assoc] <;> omega
theorem gap (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.gap i j) := by
  intro v
  have a := s.long_enough h
  simp only [Scene.available,Scene.pair,Scene.eligible,Bool.and_eq_true,decide_eq_true_eq] at v
  have q := combined u i j (by omega) (by omega)
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const]
  simp only [Int.mul_assoc] at q ⊢
  unfold N H at q
  omega
theorem both (t : Topological d) (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.both i j) := by
  intro v
  obtain ⟨p,a,b⟩ := ppair h (i:=i) (j:=j) v
  have q := u.pair.two _ _ p
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const,
    wait_sum t h a,wait_sum t h b]
  unfold H N at q
  omega
theorem wait (t : Topological d) (h : s.fits d) (u : Facts (s.ambient d)) (i j k : Nat) :
    s.bound d (.wait i j k) := by
  intro v
  simp only [Scene.available,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at v
  obtain ⟨p,a,b⟩ := ppair h v.1
  have q := u.pair.one _ _ p k v.2
  have e : k < s.codes.length := by omega
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const,wait_sum t h e]
  unfold H N at q
  omega
theorem slope (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.slope i j) := by
  intro v
  have q := u.pair.slope i j (ppair h (i:=i) (j:=j) v).1
  simp only [Scene.ordinary,Scene.value,Scene.error,inversion,total_add,total_sub,total_mul,hits,total_const]
  unfold H N V at q
  omega
theorem nested (size : s.stem.length ≤ 12) (t : Topological d) (h : s.fits d) (u : Facts (s.ambient d)) (i j : Nat) :
    s.bound d (.nested i j) := by
  intro v
  simp only [Scene.available,Bool.and_eq_true,sub_true] at v
  obtain ⟨p,a,b⟩ := ppair h v.1
  rw [earlier_eq h a,earlier_eq h b] at v
  have size' : s.codes.length ≤ 13 := by unfold Scene.codes;split <;> first | omega | rw [padded_length];omega
  have q := u.pair.nested _ _ p v.2 (by have := p.1;omega)
  have e : total (orders (s.ambient d)) (finish s.codes.length (s.earlier j)) =
      M (s.ambient d) ((s.ambient d).getD j 0) := by
    exact sum_eq _ (fun _ m => finish_pred t h b m)
  simp only [Scene.ordinary,Scene.value,Scene.error,total_add,total_mul,total_sub,total_const,e,between_eq t h a b]
  unfold H N at q
  omega
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census
variable {d w : Word} {s : Scene} {n i c j : Nat}
theorem first_high (n : Nat) (w : Word) :
    (front n w).takeWhile (fun i => i != n-1) =
      w.take (w.findIdx (fun i => decide (n-1 ≤ i))) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold front at *
    rw [List.takeWhile_cons,List.findIdx_cons]
    by_cases v : i < n
    · simp only [decide_eq_true v,ite_true,List.takeWhile_cons,bne_iff_ne,decide_eq_true_eq]
      split
      · next h => simp [show ¬n-1 ≤ i by omega,ih]
      · next h => simp [show n-1 ≤ i by omega]
    · simp [v,show n-1 ≤ i by omega]
theorem carried (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^n) (k : Nat) :
    sub c (carry 0 (w.take k)) = true ↔ last (Nat.testBit c) w ≤ k := by
  have nd := (orders_ok m).1
  have inside (i) (p : c.testBit i = true) : i ∈ w := by
    apply every_index m
    apply Classical.byContradiction
    intro x
    have q := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide : 2>0) (by omega : n ≤ i)))
    exact Bool.noConfusion (q.symm.trans p)
  have link (i) (p : c.testBit i = true) :
      (carry 0 (w.take k)).testBit i = true ↔ w.idxOf i < k := by
    rw [bit_carry,in_take nd (inside i p)]
    simp
  rw [sub_true,last_le nd]
  exact ⟨fun h i _ e => (link i e).mp (h i e),
    fun h i e => (link i e).mpr (h i (inside i e) e)⟩
theorem late_event (m : w ∈ orders d) (len : n ≤ d.length) (b : c < 2^(n-1)) :
    failBlock n c (front n w) = true ↔ lost n c w = true := by
  rw [failBlock,first_high,lost,Bool.not_eq_true',← Bool.not_eq_true,carried m (by omega : n-1 ≤ d.length) b,
    decide_eq_true_eq]
  omega
theorem B_zero (d : Word) (n : Nat) : B d n 0 = 0 := by
  unfold B
  rw [List.countP_eq_zero.mpr]
  · rfl
  intro w _
  have e : w.any (Nat.testBit 0) = false := List.any_eq_false.mpr
    (by intro i _;simp)
  simp [lost,last_zero e]
theorem penalty_eq (l : s.codes.length ≤ d.length) (b : c < 2^(s.codes.length-1)) (j : Nat) :
    total (orders d) (fun w => s.penalty c j (front s.codes.length w)) =
      5000*factor s.codes.length c j * B d s.codes.length c := by
  have e : s.multiplicity c j = 5000*factor s.codes.length c j := by
    let z := j - wt s.codes.length c
    change (if z < 3 then 0 else 25000*((z:Int)+3)) = 5000*(if z<3 then 0 else 5*((z:Int)+3))
    split <;> omega
  unfold Scene.penalty B
  rw [hits,e]
  congr 2
  exact List.countP_congr (fun _ m => late_event m l b)
theorem integer_late (e : Late d n c j) :
    10000*(30000*H d (j-1) - 8059*M d c - 5000*factor n c j * B d n c -
      Scene.offset j * N d) ≤ 900*N d := by
  have p := ceiling_product (30000 * (20000*(j:Int)+60948)) 27345 (by decide)
  have a : 0 ≤ N d := Int.natCast_nonneg _
  have r := Int.mul_le_mul_of_nonneg_right p a
  change _ ≤ Scene.offset j * 27345 * N d at r
  rw [Int.mul_comm (Scene.offset j) 27345] at r
  unfold Late at e
  have f := M_nonneg d c
  simp only [Int.mul_assoc] at e r ⊢
  omega
theorem late (size : s.stem.length ≤ 12) (h : s.fits d) (u : Facts d) (c j : Nat) :
    s.bound d (.late c j) := by
  intro v
  have l := s.long_enough h
  simp only [Scene.available,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem,
    decide_eq_true_eq] at v
  have a := v.1.1
  simp only [Scene.ambient,a,Bool.false_eq_true,ite_false] at l ⊢
  have m := pending h v.1.2
  have e : s.codes = s.stem := by simp [Scene.codes,a]
  rw [← e] at m
  obtain ⟨_,b,f,g⟩ := v.2
  have q := integer_late (u.late _ _ _ f g b m (by rwa [e]))
  have r : c < 2^s.codes.length := Nat.lt_of_lt_of_le b
    (Nat.pow_le_pow_right (by decide : 2>0) (by omega))
  have p : total (orders d) (finish s.codes.length c) = M d c :=
    sum_eq _ (fun _ w => finish_eq w l r)
  simp only [Scene.ordinary,Scene.error,total_sub,total_mul,p,penalty_eq l b,total_const]
  exact q
end Rank
end

section
namespace Rank
open Cover Insert Tercio Slots Insert.Census Balance
variable {d : Word} {s : Scene} {i : Nat}
theorem shift_N (d : Word) : N (pad d) = N d := by
  unfold N
  rw [← (pad_orders d).length_eq,List.length_map]
theorem shift_H (d : Word) (i : Nat) : H (pad d) (i+1) = H d i + N d := by
  unfold H
  rw [pad_total]
  have v : (fun w => pos w (i+1)) ∘ shift = fun w => pos w i + 1 := by
    funext w
    simp [pos,shift_pos]
  rw [v,total_add,total_const,Int.one_mul,N]
theorem direct (u : Facts d) (a : i < d.length) :
    30000*H d i ≤ (30000*((i+1:Nat):Int)+50640)*N d := by
  have x := (u.close _ a).2
  simp only [Int.add_mul,Int.natCast_succ,Int.one_mul,Int.mul_assoc] at x ⊢
  omega
theorem empty_late (size : s.stem.length ≤ 12) (u : Facts d) (h : s.fits d) (a : s.aug = true) (b : i < s.stem.length) :
    10000*(30000*H d i - Scene.offset (i+1)*N d) ≤ 900*N d := by
  have p := pending h (c:=0) (List.contains_iff_mem.mp a)
  have x := integer_late (u.late _ _ (i+1) (by omega) (by omega) (Nat.two_pow_pos _) p size)
  rw [B_zero,M_zero,Int.mul_zero,Int.mul_zero,Nat.add_sub_cancel] at x
  omega
theorem short_height (x y : ℤ) (p : 200000000*x ≤ 300000006*y) :
    10000*(30000*x-45000*y) ≤ 3*3*y := by omega
theorem plain_height (x y a : ℤ) (p : 30000*x ≤ a*y) :
    10000*(30000*x-a*y) ≤ 3*0*y := by omega
theorem long_height (x y a b : ℤ) (nn : 0 ≤ y) (p : 30000*x ≤ a*y)
    (q : 10000*(30000*x-b*y) ≤ 900*y) :
    10000*(30000*(x+y)-(30000+min a b)*y) ≤ 3*300*y := by
  rw [Int.add_mul,Int.min_def]
  split <;> omega
theorem value_height (s : Scene) (d : Word) (i : ℕ) :
    total (orders d) (fun w => s.ordinary w (.height i)) =
    30000*H d i - s.heightCap i*N d := by
  rw [show (fun w => s.ordinary w (.height i)) = (fun w => 30000*pos w i - s.heightCap i) from rfl]
  rw [total_sub,total_mul,total_const]
  rfl

theorem short_cap (b : s.aug = false) (i : ℕ) :
    s.heightCap i = if s.stem.count 0 = 2 ∧ i = 0 then 45000
      else 30000*((i+1:ℕ):ℤ)+50640 := by
  simp only [Scene.heightCap,Scene.extra,b,Bool.false_eq_true,ite_false,Nat.sub_zero]

theorem short_err (b : s.aug = false) (i : ℕ) :
    s.error (.height i) = if s.stem.count 0 = 2 ∧ i = 0 then 3 else 0 := by
  simp only [Scene.error,b,Bool.false_eq_true,ite_false]

theorem long_cap (b : s.aug = true) (i : ℕ) :
    s.heightCap (i+1) = 30000 + min (30000*((i+1:ℕ):ℤ)+50640) (Scene.offset (i+1)) := by
  have e : i+1+1-s.extra = i+1 := by rw [Scene.extra,if_pos b,Nat.add_sub_cancel]
  unfold Scene.heightCap
  dsimp only
  rw [if_pos b]
  exact congrArg (fun k : ℕ => 30000 + min (30000*(k:ℤ)+50640) (Scene.offset k)) e

theorem long_err (b : s.aug = true) (i : ℕ) : s.error (.height i) = 300 := by
  simp only [Scene.error,b,ite_true]

theorem height_padded (size : s.stem.length ≤ 12) (u : Facts d)
    (h : s.fits d) (b : s.aug = true) (i : ℕ) (t : i < s.stem.length) (z : i < d.length) :
    10000*(30000*H (pad d) (i+1)-s.heightCap (i+1)*N (pad d)) ≤
      3*s.error (.height (i+1))*N (pad d) := by
  rw [shift_H,shift_N,long_cap b,long_err b]
  exact long_height _ _ _ _ (Int.natCast_nonneg _) (direct u z) (empty_late size u h b t)

theorem height_base (u : Facts d) (v : s.live = true) (h : s.fits d)
    (b : s.aug = false) (i : ℕ) (z : i < d.length) :
    10000*(30000*H d i - s.heightCap i*N d) ≤ 3*s.error (.height i)*N d := by
  rw [short_cap b,short_err b]
  by_cases e : s.stem.count 0 = 2 ∧ i = 0
  · rw [if_pos e,if_pos e,e.2]
    exact short_height _ _ (u.first (two_only h v b e.1))
  rw [if_neg e,if_neg e]
  exact plain_height _ _ _ (direct u z)

theorem height (size : s.stem.length ≤ 12) (u : Facts d) (v : s.live = true) (h : s.fits d) (i : Nat) :
    s.bound d (.height i) := by
  intro valid
  rw [value_height]
  have a := s.long_enough h
  simp only [Scene.available,Scene.eligible,decide_eq_true_eq] at valid
  cases b : s.aug with
  | false =>
    have e : s.ambient d = d := by simp [Scene.ambient,b]
    rw [e] at a ⊢
    exact height_base u v h b i (lt_of_lt_of_le valid.2 a)
  | true =>
    have e : s.ambient d = pad d := by simp [Scene.ambient,b]
    rw [e] at a ⊢
    rw [padded_length] at a
    simp only [Scene.extra,Scene.codes,b,ite_true,padded_length] at valid a
    cases i with
    | zero => omega
    | succ i => exact height_padded size u h b i (by omega) (by omega)
theorem seven {d : Word} (t : Topological d) (u : Facts d) (v : Facts (pad d)) : Seven d :=
  ⟨fun _ a b h => height b u a h,
   fun s _ _ h => gap h (ambient_facts s u v),
   fun s _ b h => nested b t h (ambient_facts s u v),
   fun s _ _ h => both t h (ambient_facts s u v),
   fun s _ _ h => wait t h (ambient_facts s u v),
   fun s _ _ h => slope h (ambient_facts s u v),
   fun _ _ b h => late b h u⟩
theorem sufficient (u : Inputs) : Slots.Bounds := by
  intro d t q h
  obtain ⟨a,b⟩ := both_sides u t q h
  exact ⟨a.early,seven (raise_rare t q 100).1 a b⟩
variable {α : Type} [DecidableEq α] {r : α → α → Prop}
    {p : List α} {W : List (List α)}
theorem one_third (ok : Insert.Census.Exhaustion) (b : Inputs)
    (s : Strict r) (u : Uniform r p W) (n : Nonchain r p) :
    ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length ≤ 3 * Balance.count W x y ∧ 3 * Balance.count W x y ≤ 2 * W.length :=
  Slots.one_third ok (sufficient b) s u n
theorem equality (ok : Insert.Census.Exhaustion) (b : Inputs)
    (s : Strict r) (u : Uniform r p W) :
    (¬∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧
      W.length < 3 * Balance.count W x y ∧ 3 * Balance.count W x y < 2 * W.length) ↔
      Special r p :=
  Slots.equality ok (sufficient b) s u
end Rank
end
namespace Averages
open Insert Tercio Cover Rank
def lastSlot (c:ℕ) : List ℕ → ℕ :=
  List.rec (motive:=fun _ => ℕ) 0 (fun i v n => if (i::v).any c.testBit then n+1 else 0)

def inequalities (d : List ℕ) (s : List (List ℕ)) : Prop :=
let L:=List ℕ
let N:ℤ:=s.length
let p i:=d.getD i 0
let h i:=(s.map fun w=>(w.idxOf i:ℤ)+1).sum
let r := lastSlot
let m c:ℤ:=(s.map fun w=>Int.ofNat (r c w)).sum
((∀i,i<d.length→let b:=125*(h i-((i:ℤ)+1)*N); -211*N≤b∧b≤211*N∧(p i<8→h i≤37*N))∧
(d.count 0=2→200000000*h 0≤300000006*N)∧
∀i j,i<j→j<d.length→let x:ℤ:=(j-i:ℕ)
let y:=h j-h i
let u k:=h k-m (p k)
3*12500000*y+3*x*N≥25000000*x*N∧12*12500000*y+12*x*N≥12500000*(9*x-2)*N∧
((p j).testBit i=false→2000*y≥774*N+147*(u i+u j)∧(∀k,k=i∨k=j→5000*y≥2265*N+469*u k)∧
100000000*(3*y+15*(s.countP (fun w=>decide (w.idxOf j<w.idxOf i)):ℤ))+3*N≥700000000*N))∧((∀i j,i<j→j<d.length→(p j).testBit i=false→(∀k,(p j).testBit k=true→(p i).testBit k=true)→i<12→
12000000*(h j-h i)+12*N≥1000000*(4*N+3*(h i-m (p j)+(((List.range i).countP fun k=>(p i).testBit k&&decide (p j&&&p k=p j)):ℤ)*N)))∧
∀(n c j:ℕ),1≤j→j≤n→c<2^(n-1)→c∈d.drop n→n≤12→
let w:=j-(List.range n).countP c.testBit
1000000*(6*27345*h (j-1))≤1000000*(6*(20000*(j:ℤ)+60948)*N+6*7345*m c+27345*(if w<3 then 0 else 5*((w:ℤ)+3))*(s.countP (fun e=>decide (e.findIdx (fun i=>decide (n-1 ≤ i)) < r c e)):ℤ))+3*6*27345*N)
theorem lastSlot_eq (c : ℕ) (w : List ℕ) : lastSlot c w = Slots.last c.testBit w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    change (if (a::l).any c.testBit then lastSlot c l + 1 else 0) = _
    rw [ih,Slots.last]

theorem totalEq (s : List (List ℕ)) (f : List ℕ → ℤ) : (s.map f).sum = total s f := by
  induction s with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.sum_cons,total,ih]

set_option maxHeartbeats 2000000 in
theorem translate {d : List ℕ} {s : List (List ℕ)} (perm : s.Perm (orders d)) :
    inequalities d s ↔ Facts d := by
  unfold inequalities
  dsimp only
  simp only [lastSlot_eq, totalEq, Slots.perm_total perm, perm.length_eq, perm.countP_eq]
  constructor
  · rintro ⟨⟨a,b,f⟩,z,y⟩
    refine ⟨fun i p => ⟨(a i p).1,(a i p).2.1⟩,b,?_,⟨?_,?_,?_,?_,?_⟩,y⟩
    · intro j p u
      exact (a j p).2.2 (by simpa [List.getD,List.getElem?_eq_getElem p] using u)
    · intro i j p q
      exact ⟨(f i j p q).1,(f i j p q).2.1⟩
    · exact fun i j l => z i j l.1 l.2.1 l.2.2
    · exact fun i j l => ((f i j l.1 l.2.1).2.2 l.2.2).1
    · exact fun i j l => ((f i j l.1 l.2.1).2.2 l.2.2).2.1
    · exact fun i j l => ((f i j l.1 l.2.1).2.2 l.2.2).2.2
  · intro u
    refine ⟨⟨?_,u.first,?_⟩,?_,u.late⟩
    · intro i p
      refine ⟨(u.close i p).1,(u.close i p).2,fun h => u.early i p ?_⟩
      simpa [List.getD,List.getElem?_eq_getElem p] using h
    · intro i j p q
      obtain ⟨a,b⟩ := u.pair.distance i j p q
      refine ⟨a,b,fun e => ?_⟩
      have h : Parallel d i j := ⟨p,q,e⟩
      exact ⟨u.pair.two i j h,u.pair.one i j h,u.pair.slope i j h⟩
    · exact fun i j p q e => u.pair.nested i j ⟨p,q,e⟩
end Averages

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
def Wins (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (cap : ℤ) :=
  ∀ w, List.Pairwise A.increasing w → cap ≤ A.run w x
def SafeOutside (D : A.Potential) (x : Vec (Fin (m+1))) (k h : Fin (m+1)) :=
  ∀ j, A.active k j = true → A.active h j = false → D.Safe x j
def Support (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :=
  ∀ j, A.active k j = false → x.u j = 0 ∧ x.v j = 0
def removed (A : Table.System (m+1)) (h : Fin (m+1)) (x : Vec (Fin (m+1))) :
    Vec (Fin (m+1)) :=
  ⟨fun j => if A.active h j then 0 else x.u j, fun j => if A.active h j then 0 else x.v j⟩
theorem ready_removed (f : SafeOutside D x k h) : D.Ready k (removed A h x) := by
  intro j a
  cases b : A.active h j with
  | true => simp [Table.Potential.Safe,removed,b]
  | false => simpa [Table.Potential.Safe,removed,b] using f j a b
theorem restore (A : Table.System (m+1)) (h : Fin (m+1)) (x : Vec (Fin (m+1))) :
    (A.E h x).add (removed A h x) = x := by
  apply Vec.ext <;> funext j <;> cases b : A.active h j <;> simp [Table.E,removed,Vec.add,b]
theorem crossing (a : A.Later k h) :
    A.N k (A.E h x) = A.N h x ∧ A.T k (A.E h x) = A.T h x := by
  have act (j) (b : A.active h j = true) := a j b
  have cost (i j) : A.score k (A.E h x) i j = A.score h x i j := by
    cases b : A.active h j <;> simp [Table.score,Table.E,b,act]
  have count (i j) : A.count k (A.E h x) i j = A.count h x i j := by
    cases b : A.active h j <;> simp [Table.count,Table.E,b,act]
  have diag (i) : A.diag k (A.E h x) i = A.diag h x i := by
    cases b : A.active h i <;> simp [Table.diag,Table.E,b,act]
  have n : A.N k (A.E h x) = A.N h x := by
    apply Vec.ext <;> funext i
    · exact total_congr _ (count i)
    · exact congrArg₂ (· + ·) (diag i) (total_congr _ (cost i))
  refine ⟨n,?_⟩
  rw [Table.T,n,Table.T]
  have q : A.E k (A.E h x) = A.E h x := by
    apply Vec.ext <;> funext i <;> cases b : A.active h i <;> simp [Table.E,b,act]
  rw [q]
def Succeeds (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (cap : ℤ)
    (k : Fin (m+1)) : Prop :=
  Wins A (A.N k x) 0 ∨ Wins A (A.T k x) cap
theorem lower (a : A.Later k h) (f : SafeOutside D x k h) (win : Succeeds A x cap h) :
    Succeeds A x cap k := by
  obtain ⟨n,t⟩ := crossing (x:=x) a
  have r := ready_removed f
  rcases win with g|g
  · left
    intro w b
    have e : A.N k x = (A.N h x).add (A.N k (removed A h x)) := by
      conv => lhs;rw [← restore A h x,A.N_add,n]
    rw [e,A.run_add]
    exact add_nonneg (g w b) (D.safe_run (D.safe_N r) w)
  · right
    intro w b
    have e : A.T k x = (A.T h x).add (A.T k (removed A h x)) := by
      conv => lhs;rw [← restore A h x,A.T_add,t]
    rw [e,A.run_add]
    exact le_add_of_le_of_nonneg (g w b) (D.safe_run (D.safe_T r) w)
theorem wins (a : A.Increasing) (v : cap ≤ x.v A.top)
    (g : ∀ k, Succeeds A x cap k) : Wins A x cap := by
  intro w
  induction w with
  | nil => exact fun _ => v
  | cons k ks ih =>
    intro s
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp s
    rcases g k with r|r
    · have l : ∀ j ∈ ks, A.Later k j := by
        intro j b i t
        exact a.mono _ _ _ (head j b).1 t
      rw [A.run_cons _ _ _ l]
      exact le_add_of_le_of_nonneg (ih tail) (r ks tail)
    · exact r ks tail
theorem cold (a : A.Increasing) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :
    Support A (A.N k x) k ∧ Support A (A.T k x) k := by
  refine ⟨fun _ h => a.cold h x,?_⟩
  intro i h
  obtain ⟨b,c⟩ := a.cold h x
  simp only [Table.T,Vec.add,Table.E,h,b,c]
  simp
end Bulk
end

section
namespace Bulk
def span : Nat := 576
def scale : Nat := 2^176
def lift : Nat := 2^60
def word : Nat := scale * scale
def guard : Nat := 2^174
structure Row where
  height : Nat
  mat : Nat
  mask : Nat
  children : List Nat
  succ : List Nat
  r : Nat
  pay : Nat
def blank : Row := ⟨0,0,0,[],[],0,0⟩
structure Program where
  rows : List Row
  flat : Nat
  hints : Nat
def Program.atR (p : Program) (i : Nat) : Row := p.rows.getD i blank
def field (x : Nat) := x % scale
def credit (x : Nat) := x / scale % scale
def Program.overflow (p : Program) (x : Nat) : Bool :=
  x &&& (p.flat * ((2^77-1)+(2^142-1)*scale)) != x
def Program.bad (p : Program) (x : Nat) : Nat :=
  let slots := p.flat * (scale-1)
  let high := p.flat * guard
  let debit := (x &&& slots) * lift
  let gain := (x &&& (slots * scale)) >>> 176
  high - ((high + gain - debit) &&& high)
def Program.sum (p : Program) (x : Nat) : List Nat → Nat
  | [] => 0
  | i :: js =>
    let r := p.atR i
    ((x >>> r.height) % word)*r.mat + p.sum x js
def Program.delta (p : Program) (x : Nat) (r : Row) : Nat :=
  p.sum x r.children &&& (p.flat * (word-1))
def Program.shift (p : Program) (x : Nat) (r : Row) (full : Bool) : Nat :=
  if full then p.delta x r + (x &&& ((r.mask >>> 174) * (word-1))) else p.delta x r
def last (x c : Nat) (r : Row) : Bool :=
  let cell := x >>> r.height
  let v := field cell
  let deficit := v*lift - (credit cell + r.pay*v)
  let b := v*r.r
  let n := (deficit+b-1)/b
  (deficit == 0) || (decide (0 < b) &&
    decide (n*deficit ≤ c+(n*(n-1)/2)*b))
def bypass (m : Nat) : List Nat → Bool
  | [] => false
  | a::l => (m &&& a == m) || bypass m l
def Program.pick (p : Program) (i : Nat) : Bool := ((p.hints >>> i) % 2) == 1
abbrev Again := List Nat → Nat → Nat → Nat → Nat
def Program.visit (p : Program) (descend : Again) (x cap m c : Nat) : List Nat → Nat → Nat
  | [], t => t
  | i :: js, t =>
    let r := p.atR i
    let bad := m &&& r.mask
    let res :=
      if bad == 0 || bypass bad r.succ then t
      else if r.succ.isEmpty then (if last x c r then t else 0)
      else
        let full := p.pick t
        descend r.children (p.shift x r full) (if full then cap else 0) (t+1)
    if res == 0 then 0 else p.visit descend x cap m c js res
def Program.run (p : Program) : Nat → Again
  | 0 => fun _ _ _ _ => 0
  | h+1 => fun ks x cap t =>
    let goal := field x * lift + cap
    if p.overflow x || decide (credit x < goal) then 0
    else
      let m := p.bad x
      if m == 0 then t
      else p.visit (p.run h) x cap m (credit x - goal) ks t
def Program.valid (p : Program) (fuel x : Nat) : Bool :=
  0 < p.run fuel (List.range p.rows.length) x 1 1
end Bulk
end

section
namespace Bulk
def radix : ℕ := 2^span
def pack {α : Type} : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | a::l, f => f a + radix * pack l f
variable {α : Type} {s : List α} {f g : α → ℕ}
theorem radix_pos : 0 < radix := by decide +kernel
theorem pack_congr (e : ∀ i ∈ s, f i = g i) : pack s f = pack s g := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [pack,pack,e a (by simp),ih (fun i h => e i (by simp [h]))]
theorem pack_zero (s : List α) : pack s (fun _ => 0) = 0 := by
  induction s <;> simp [pack, *]
theorem pack_add (s : List α) (f g : α → ℕ) :
    pack s f + pack s g = pack s (fun i => f i + g i) := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [pack,pack,pack,← ih];ring
theorem pack_sub (h : ∀ i ∈ s, g i ≤ f i) :
    pack s f - pack s g = pack s (fun i => f i - g i) := by
  have a : pack s (fun i => f i - g i) + pack s g = pack s f := by
    rw [pack_add];exact pack_congr (fun i h' => Nat.sub_add_cancel (h i h'))
  omega
theorem pack_mul (s : List α) (f : α → ℕ) (b : ℕ) :
    pack s f * b = pack s (fun i => f i * b) := by
  induction s with
  | nil => simp [pack]
  | cons a l ih =>
    rw [pack,pack,← ih];ring
theorem mul_pack (b : ℕ) (s : List α) (f : α → ℕ) :
    b * pack s f = pack s (fun i => b * f i) := by
  rw [Nat.mul_comm,pack_mul]
  exact pack_congr (fun _ _ => Nat.mul_comm _ _)
theorem pack_bits {x y a b : ℕ} (u : a < radix) (v : b < radix) :
    ((a + radix*x) &&& (b + radix*y)) = (a &&& b) + radix*(x &&& y) := by
  have dx : (a + radix*x)/radix = x := by rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt u,zero_add]
  have dy : (b + radix*y)/radix = y := by rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt v,zero_add]
  symm
  refine ((Nat.div_mod_unique (a:=(a+radix*x) &&& (b+radix*y))
    (d:=x &&& y) (c:=a &&& b) radix_pos).mp ?_).1
  constructor
  · unfold radix at dx dy ⊢
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,dx,dy]
  · change _ % 2^span = _
    rw [Nat.and_mod_two_pow]
    change ((a+radix*x)%radix &&& (b+radix*y)%radix) = _
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v]
theorem pack_and (u : ∀ i ∈ s, f i < radix) (v : ∀ i ∈ s, g i < radix) :
    (pack s f &&& pack s g) = pack s (fun i => f i &&& g i) := by
  induction s with
  | nil => simp [pack]
  | cons a l ih =>
    rw [pack,pack,pack,pack_bits (u a (by simp)) (v a (by simp))]
    rw [ih (fun i h => u _ (by simp [h])) (fun i h => v _ (by simp [h]))]
theorem lane (u : ∀ i ∈ s, f i < radix) {j : ℕ} (h : j < s.length) :
    (pack s f >>> (span * j)) % radix = f s[j] := by
  induction s generalizing j with
  | nil => simp at h
  | cons a l ih =>
    have w := u a (by simp)
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.shiftRight_zero,pack,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt w,List.getElem_cons_zero]
    | succ j =>
      have p : j < l.length := by simpa using h
      rw [List.getElem_cons_succ,← ih (fun i b => u _ (by simp [b])) p]
      rw [Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add]
      have z : pack (a::l) f >>> span = pack l f := by
        rw [Nat.shiftRight_eq_div_pow]
        change (f a + radix*pack l f)/radix = _
        rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt w,zero_add]
      rw [z]
abbrev Axis (m : ℕ) := Fin (m+1)
def slots (m : ℕ) := (List.finRange (m+1)).reverse
def offset {m : ℕ} (i : Axis m) := span * (m-i.val)
theorem every {m : ℕ} (i : Axis m) : i ∈ slots m := by simp [slots]
theorem arrived {m} {f : Axis m → ℕ} (u : ∀ i, f i < radix) (j : Axis m) :
    (pack (slots m) f >>> offset j) % radix = f j := by
  have p : m-j.val < (slots m).length := by simp [slots]
  rw [offset,lane (fun i _ => u i) p]
  apply congrArg f
  apply Fin.ext
  simp only [slots,List.getElem_reverse,List.getElem_finRange, Fin.val_cast,List.length_finRange]
  omega
end Bulk
end

section
namespace Bulk
def pair (u v : ℕ) := u + scale*v
theorem scale_pos : 0 < scale := by decide +kernel
theorem guard_pos : 0 < guard := by decide +kernel
theorem guard_scale : guard < scale := by decide +kernel
theorem word_fit : word < radix := by decide +kernel
theorem scale_fit : scale < radix := by decide +kernel
theorem guard_fit : guard < radix := guard_scale.trans scale_fit
def tight : ℕ := pair (2^77-1) (2^142-1)
theorem low_ok : 2^77 ≤ scale := by decide +kernel
theorem high_ok : 2^142 ≤ scale := by decide +kernel
theorem tight_fit : tight < radix := by decide +kernel
theorem split_and {r : ℕ} {x y a b : ℕ} (u : a < (2^r)) (v : b < (2^r)) :
    ((a + (2^r)*x) &&& (b + (2^r)*y)) = (a &&& b) + (2^r)*(x &&& y) := by
  have dx : (a + (2^r)*x)/(2^r) = x := by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt u,zero_add]
  have dy : (b + (2^r)*y)/(2^r) = y := by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt v,zero_add]
  symm
  refine ((Nat.div_mod_unique (a:=(a+(2^r)*x) &&& (b+(2^r)*y))
    (d:=x &&& y) (c:=a &&& b) (Nat.two_pow_pos _)).mp ?_).1
  constructor
  · rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,dx,dy]
  · rw [Nat.and_mod_two_pow]
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v]
variable {u v a b x y : ℕ}
theorem pair_spec (a : u < scale) :
    pair u v % scale = u ∧ pair u v / scale = v := by
  rw [pair,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ scale_pos,
    Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,zero_add]
  exact ⟨rfl,rfl⟩
theorem pair_small (a : u < scale) (b : v < scale) : pair u v < word := by
  apply (Nat.div_lt_iff_lt_mul scale_pos).mp
  rw [(pair_spec a).2]
  exact b
theorem pair_bound (a : u < scale) (b : v < scale) : pair u v < radix :=
  (pair_small a b).trans word_fit
theorem pair_and (a : u < scale) (b : x < scale) :
    (pair u v &&& pair x y) = pair (u &&& x) (v &&& y) :=
  split_and a b
theorem fst_and (a : u < scale) : (pair u v &&& (scale-1)) = u := by
  rw [show (scale-1) = pair (scale-1) 0 by simp [pair],
    pair_and a (Nat.sub_lt scale_pos (by decide)),Nat.and_zero]
  have e : (u &&& (scale-1)) = u := by
    unfold scale
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt a
  rw [e];simp [pair]
theorem snd_and (a : u < scale) (b : v < scale) :
    (pair u v &&& ((scale-1)*scale)) = v*scale := by
  rw [show (scale-1)*scale = pair 0 (scale-1) by simp [pair,Nat.mul_comm],
      pair_and a scale_pos,Nat.and_zero]
  have e : (v &&& (scale-1)) = v := by
    unfold scale
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt b
  rw [e];simp [pair,Nat.mul_comm]
theorem fit_pair (a : u < scale) (e : (pair u v &&& tight) = pair u v) :
    u < 2^77 ∧ v < 2^142 := by
  have g : 2^77-1 < scale := by decide +kernel
  rw [tight,pair_and a g] at e
  have q : u &&& (2^77-1) < scale := Nat.lt_of_le_of_lt Nat.and_le_left a
  have f := congrArg (· % scale) e
  have r := congrArg (· / scale) e
  rw [(pair_spec q).1,(pair_spec a).1] at f
  rw [(pair_spec q).2,(pair_spec a).2] at r
  constructor
  · rw [← f]
    exact lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
  · rw [← r]
    exact lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
def indicator (u v : ℕ) := if v < u * lift then guard else 0
theorem flag (a : u*lift < guard) (b : v < guard) :
    guard - ((guard+v-u*lift) &&& guard) = indicator u v := by
  unfold indicator
  by_cases q : v < u*lift
  · have g : guard+v-u*lift < guard := by omega
    rw [if_pos q]
    have w : (guard+v-u*lift) &&& guard = 0 := by
      have t := split_and (r:=174) (x:=0) (y:=1) g guard_pos
      simpa [guard] using t
    rw [w,Nat.sub_zero]
  · have g : v-u*lift < guard := Nat.lt_of_le_of_lt (Nat.sub_le _ _) b
    rw [if_neg q,show guard+v-u*lift = v-u*lift + guard*1 by omega]
    have w := split_and (r:=174) (x:=1) (y:=1) g guard_pos
    have e : (v-u*lift + guard*1) &&& guard = guard := by
      simpa [guard,Nat.and_self] using w
    rw [e,Nat.sub_self]
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {i j : Axis m}
def unitLine (m : ℕ) : ℕ := pack (slots m) (fun _ => 1)
structure Batch (m : ℕ) where
  u : Axis m → ℕ
  q : Axis m → ℕ
namespace Batch
variable {z : Batch m}
def laneAt (z : Batch m) (j : Axis m) := pair (z.u j) (z.q j)
def raw (z : Batch m) := pack (slots m) z.laneAt
def Small (z : Batch m) := ∀ j, z.u j < scale ∧ z.q j < scale
def Tight (z : Batch m) := ∀ j, z.u j < 2^77 ∧ z.q j < 2^142
theorem Tight.small (h : z.Tight) : z.Small :=
  fun i => ⟨lt_of_lt_of_le (h i).1 low_ok,lt_of_lt_of_le (h i).2 high_ok⟩
theorem Small.lo (h : z.Small) (i : Axis m) : z.laneAt i < word :=
  pair_small (h i).1 (h i).2
theorem Small.fit (h : z.Small) (i : Axis m) : z.laneAt i < radix :=
  (h.lo i).trans word_fit
theorem Small.digit (h : z.Small) (i : Axis m) : (z.raw >>> offset i) % word = z.laneAt i := by
  have d : word ∣ radix := ⟨2^224,by decide +kernel⟩
  rw [← Nat.mod_mod_of_dvd _ d,raw,arrived h.fit,Nat.mod_eq_of_lt (h.lo i)]
theorem Small.read (h : z.Small) (i : Axis m) :
    field (z.raw >>> offset i) = z.u i ∧ credit (z.raw >>> offset i) = z.q i := by
  have a := h.digit i
  have s := pair_spec (v:=z.q i) (h i).1
  unfold field credit
  unfold word at a
  exact ⟨by rw [← Nat.mod_mul_right_mod _ _ scale,a];exact s.1,
     by rw [← Nat.mod_mul_right_div_self _ _ scale,a]; exact s.2⟩
theorem Small.tighten (h : z.Small) (e : p.flat = unitLine m)
    (ok : p.overflow z.raw = false) : z.Tight := by
  have w : (z.raw &&& (p.flat * tight)) = z.raw := by
    simpa [Program.overflow,tight,pair,Nat.mul_comm] using ok
  rw [e,unitLine,pack_mul,raw] at w
  simp only [one_mul] at w
  rw [pack_and (fun j _ => h.fit j) (fun _ _ => tight_fit)] at w
  intro i
  have u := congrArg (fun x => (x >>> offset i) % radix) w
  have g : ∀ j, z.laneAt j &&& tight < radix :=
    fun j => Nat.lt_of_le_of_lt Nat.and_le_left (h.fit j)
  rw [arrived g,arrived h.fit] at u
  exact fit_pair (h i).1 u
theorem Tight.debit (a : z.Tight) (j : Axis m) : z.u j * lift < guard :=
  (Nat.mul_le_mul_right lift (a j).1.le).trans_lt (by decide +kernel)
theorem Tight.credit (a : z.Tight) (j : Axis m) : z.q j < guard :=
  (a j).2.trans_le (by decide +kernel)
theorem Tight.bad (a : z.Tight) (e : p.flat = unitLine m) :
    p.bad z.raw = pack (slots m) (fun j => indicator (z.u j) (z.q j)) := by
  let slotsN := p.flat * (scale-1)
  have ss : slotsN = pack (slots m) (fun _ => scale-1) := by
    unfold slotsN
    rw [e,unitLine,pack_mul]
    simp
  have d : (z.raw &&& slotsN) * lift = pack (slots m) (fun j => z.u j * lift) := by
    rw [ss,raw,pack_and (fun j _ => a.small.fit j) (fun _ _ => by exact (Nat.sub_le _ _).trans_lt scale_fit),pack_mul]
    apply pack_congr
    intro i _
    rw [laneAt,fst_and (a.small i).1]
  have v : (z.raw &&& (slotsN*scale)) >>> 176 = pack (slots m) z.q := by
    rw [ss,pack_mul,raw,pack_and (fun j _ => a.small.fit j) (fun _ _ => by decide +kernel)]
    have w : pack (slots m) (fun i => z.laneAt i &&& ((scale-1)*scale)) =
        pack (slots m) z.q * scale := by
      rw [pack_mul]
      exact pack_congr (fun i _ => snd_and (a.small i).1 (a.small i).2)
    rw [w,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ scale_pos
  have g : p.flat * guard = pack (slots m) (fun _ => guard) := by
    rw [e,unitLine,pack_mul]
    simp
  unfold Program.bad
  dsimp only
  rw [v,d,g,pack_add,pack_sub (fun i _ => (a.debit i).le.trans (Nat.le_add_right _ _))]
  have bound (i : Axis m) : guard + z.q i - z.u i*lift < radix := by
    refine (Nat.sub_le _ _).trans_lt ?_
    exact (Nat.add_lt_add_left (a.credit i) _).trans_le (by decide +kernel)
  rw [pack_and (fun i _ => bound i) (fun _ _ => guard_fit),pack_sub (fun _ _ => Nat.and_le_right)]
  exact pack_congr (fun i _ => flag (a.debit i) (a.credit i))
end Batch
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {i j : Axis m}
def accum {α : Type} : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | i::s, f => f i + accum s f
theorem accum_bound {s : List (Axis m)} {f : Axis m → ℕ} {a : ℕ}
    (h : ∀ j ∈ s, f j ≤ a) : accum s f ≤ s.length * a := by
  induction s with
  | nil => simp [accum]
  | cons j l ih =>
    rw [accum,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i h' => h i (by simp [h']))) (h j (by simp))
theorem accum_int {s : List (Axis m)} {f : Axis m → ℕ} {g : Axis m → ℤ}
    (h : ∀ j ∈ s, (f j:ℤ) = g j) : (accum s f:ℤ) = total s g := by
  induction s with
  | nil => rfl
  | cons j l ih =>
    rw [accum,total,Int.natCast_add,h j (by simp),ih (fun i h' => h i (by simp [h']))]
abbrev Matrix (m : ℕ) := Axis m → Batch m
def dot (a : Matrix m) (z : Batch m) (s : List (Axis m)) : Batch m :=
  ⟨fun i => accum s (fun j => z.u j * (a j).u i),
   fun i => accum s (fun j => z.u j * (a j).q i + z.q j * (a j).u i)⟩
def spill (a : Matrix m) (z : Batch m) (s : List (Axis m)) (i : Axis m) :=
  accum s (fun j => z.q j * (a j).q i)
def wide (a : Matrix m) (z : Batch m) (s : List (Axis m)) (i : Axis m) :=
  (dot a z s).laneAt i + word * spill a z s i
structure Window (p : Program) (a : Matrix m) (s : List (Axis m)) : Prop where
  loc : ∀ j ∈ s, (p.atR j.val).height = offset j
  op : ∀ j ∈ s, (p.atR j.val).mat = (a j).raw
  size : s.length ≤ 128
  counts : ∀ j ∈ s, ∀ i, (a j).u i ≤ 2^20
  costs : ∀ j ∈ s, ∀ i, (a j).q i ≤ 2^70
namespace Window
variable {a : Matrix m} {z : Batch m} {s : List (Axis m)}
variable (w : Window p a s)
include w
theorem safe (b : z.Tight) (i : Axis m) :
    (dot a z s).u i < 2^171 ∧ (dot a z s).q i < 2^171 ∧ wide a z s i < radix := by
  have u : (dot a z s).u i ≤ 128*(2^77*2^20) :=
    (accum_bound (f:=fun j => z.u j*(a j).u i) (s:=s)
      (fun j h => Nat.mul_le_mul (b j).1.le (w.counts j h i))).trans
        (Nat.mul_le_mul_right _ w.size)
  have q : (dot a z s).q i ≤ 128*(2^77*2^70+2^142*2^20) :=
    (accum_bound (f:=fun j => z.u j*(a j).q i+z.q j*(a j).u i) (s:=s)
      (fun j h => Nat.add_le_add (Nat.mul_le_mul (b j).1.le (w.costs j h i))
        (Nat.mul_le_mul (b j).2.le (w.counts j h i)))).trans (Nat.mul_le_mul_right _ w.size)
  have r : spill a z s i ≤ 128*(2^142*2^70) :=
    (accum_bound (f:=fun j => z.q j*(a j).q i) (s:=s)
      (fun j h => Nat.mul_le_mul (b j).2.le (w.costs j h i))).trans
        (Nat.mul_le_mul_right _ w.size)
  exact ⟨u.trans_lt (by decide +kernel),q.trans_lt (by decide +kernel),
    (Nat.add_le_add (Nat.add_le_add u (Nat.mul_le_mul_left scale q))
       (Nat.mul_le_mul_left word r)).trans_lt (by decide +kernel)⟩
theorem short (b : z.Tight) : (dot a z s).Small := by
  have e : 2^171 < scale := by decide +kernel
  exact fun j => ⟨(w.safe b j).1.trans e,(w.safe b j).2.1.trans e⟩
theorem sum (b : z.Small) :
    p.sum z.raw (s.map Fin.val) = pack (slots m) (wide a z s) := by
  induction s with
  | nil =>
    rw [List.map_nil,Program.sum,← pack_zero (slots m)]
    exact pack_congr (fun i _ => by simp [wide,spill,dot,accum,Batch.laneAt,pair])
  | cons j s ih =>
    have t : Window p a s :=
      ⟨fun i h => w.loc _ (by simp [h]),fun i h => w.op _ (by simp [h]),
        (Nat.le_succ _).trans w.size,fun i h => w.counts _ (by simp [h]),
        fun i h => w.costs _ (by simp [h])⟩
    rw [List.map_cons,Program.sum,w.loc j (by simp),w.op j (by simp),b.digit,ih t,
      Batch.raw,mul_pack,pack_add]
    apply pack_congr
    intro i _
    simp only [wide,dot,spill,accum,Batch.laneAt,pair,word]
    ring
theorem delta (b : z.Tight) (u : p.flat = unitLine m) (r : Row)
    (v : r.children = s.map Fin.val) : p.delta z.raw r = (dot a z s).raw := by
  rw [Program.delta,v,w.sum b.small,u,unitLine,pack_mul]
  simp only [one_mul]
  rw [pack_and (fun i _ => (w.safe b i).2.2) (fun _ _ => (Nat.sub_le _ _).trans_lt word_fit)]
  apply pack_congr
  intro i _
  have g : ∀ t, t &&& (word-1) = t % word := by
    intro t
    rw [show word = 2^352 by decide +kernel,Nat.and_two_pow_sub_one_eq_mod]
  rw [g,wide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((w.short b).lo i)]
end Window
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {i j : Axis m}
def marker (f : Axis m → Bool) : ℕ := pack (slots m) (fun j => if f j then guard else 0)
def dotAt (i : Axis m) (x : ℕ) := (x >>> offset i) % radix
theorem dotAt_and (i : Axis m) (x y : ℕ) :
    dotAt i (x &&& y) = (dotAt i x &&& dotAt i y) := by
  simp only [dotAt,radix,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
theorem dotAt_zero (i : Axis m) : dotAt i 0 = 0 := by simp [dotAt]
theorem dotAt_mark (i : Axis m) (f : Axis m → Bool) :
    dotAt i (marker f) = if f i then guard else 0 := by
  unfold dotAt marker
  exact arrived (fun _ => by split; exact guard_fit; exact radix_pos) _
theorem dotAt_bad {z : Batch m} (t : z.Tight) (e : p.flat = unitLine m) (j : Axis m) :
    dotAt j (p.bad z.raw) = indicator (z.u j) (z.q j) := by
  rw [t.bad e,dotAt]
  exact arrived (fun _ => by unfold indicator;split;exact guard_fit;exact radix_pos) j
variable {f g : Axis m → Bool} {z : Batch m}
theorem clear_bad (t : z.Tight) (e : p.flat = unitLine m) (m0 : p.bad z.raw = 0) :
    ∀ j, z.u j * lift ≤ z.q j := by
  intro j
  have v := dotAt_bad t e j
  rw [m0,dotAt_zero,indicator] at v
  by_contra q
  exact guard_pos.ne (by rwa [if_pos (not_le.mp q)] at v)
theorem clear_mark (t : z.Tight) (e : p.flat = unitLine m)
    (m0 : (p.bad z.raw &&& marker f) = 0) :
    ∀ j, f j = true → z.u j * lift ≤ z.q j := by
  intro j b
  have v := congrArg (dotAt j) m0
  rw [dotAt_zero,dotAt_and,dotAt_mark,dotAt_bad t e,indicator,b,if_pos rfl] at v
  by_contra q
  rw [if_pos (not_le.mp q),Nat.and_self] at v
  exact guard_pos.ne' v
theorem clear_diff (t : z.Tight) (e : p.flat = unitLine m)
    (m0 : ((p.bad z.raw &&& marker f) &&& marker g) = (p.bad z.raw &&& marker f)) :
    ∀ j, f j = true → g j = false → z.u j * lift ≤ z.q j := by
  intro j b h
  have v := congrArg (dotAt j) m0
  simp only [dotAt_and,dotAt_mark,dotAt_bad t e,b,h,ite_true,
    Bool.false_eq_true,ite_false,Nat.and_zero] at v
  by_contra q
  rw [indicator,if_pos (not_le.mp q),Nat.and_self] at v
  exact guard_pos.ne v
def part (z : Batch m) (f : Axis m → Bool) : Batch m :=
  ⟨fun i => if f i then z.u i else 0,fun i => if f i then z.q i else 0⟩
theorem portion (a : z.Small) (f : Axis m → Bool) :
    (z.raw &&& ((marker f >>> 174)*(word-1))) = (part z f).raw := by
  have w : (marker f >>> 174) = pack (slots m) (fun i => if f i then 1 else 0) := by
    have d : marker f = pack (slots m) (fun i => if f i then 1 else 0)*guard := by
      rw [marker,pack_mul]
      exact pack_congr (fun _ _ => by split <;> simp)
    rw [d,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ guard_pos
  rw [w,pack_mul,Batch.raw,pack_and (fun i _ => a.fit i)
      (fun i _ => by split <;> simp only [one_mul,zero_mul]
                     · exact (Nat.sub_le _ _).trans_lt word_fit
                     · exact radix_pos)]
  apply pack_congr
  intro i _
  cases b : f i with
  | false => simp [part,Batch.laneAt,pair,b]
  | true =>
    have v : ∀ t, t &&& (word-1) = t % word := by
      intro t
      rw [show word = 2^352 by decide +kernel,Nat.and_two_pow_sub_one_eq_mod]
    simp only [ite_true,one_mul,v,Nat.mod_eq_of_lt (a.lo i)]
    simp [part,Batch.laneAt,b]
def overlaid (a : Matrix m) (z : Batch m) (s : List (Axis m)) (f : Axis m → Bool)
    (full : Bool) : Batch m :=
  if full then
    ⟨fun i => (dot a z s).u i + (part z f).u i,fun i => (dot a z s).q i + (part z f).q i⟩
  else dot a z s
namespace Window
variable {a : Matrix m} {s : List (Axis m)}
variable (w : Window p a s)
include w
theorem padding (b : z.Tight) (f : Axis m → Bool) (x : Bool) :
    (overlaid a z s f x).Small := by
  cases x with
  | false => exact w.short b
  | true =>
    intro i
    have r := w.safe b i
    have c := b i
    have u : (part z f).u i < 2^77 := by
      rw [part];dsimp;split;exact c.1;decide
    have v : (part z f).q i < 2^142 := by
      rw [part];dsimp;split;exact c.2;decide
    exact ⟨(Nat.add_lt_add r.1 u).trans_le (by decide +kernel),
     (Nat.add_lt_add r.2.1 v).trans_le (by decide +kernel)⟩
theorem overlay (b : z.Tight) (u : p.flat = unitLine m) (r : Row)
    (v : r.children = s.map Fin.val) (e : r.mask = marker f) (full : Bool) :
    p.shift z.raw r full = (overlaid a z s f full).raw := by
  rw [Program.shift,w.delta b u r v,e,portion b.small]
  cases full with
  | false => rfl
  | true =>
    simp only [ite_true,overlaid,Batch.raw,pack_add]
    apply pack_congr
    intro i _
    simp only [Batch.laneAt,pair]
    ring
end Window
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
def Catches (D : A.Potential) (x : Vec (Fin (m+1))) (ks : List (Fin (m+1))) :=
  ∀ k, D.Ready k x ∨ ∃ h ∈ ks, A.Later k h ∧ SafeOutside D x k h
def Justified (D : A.Potential) (x : Vec (Fin (m+1))) (cap : ℤ)
    (ks : List (Fin (m+1))) (k : Fin (m+1)) :=
  D.Ready k x ∨ Succeeds A x cap k ∨ ∃ h ∈ ks, k.val < h.val ∧ A.Later k h ∧ SafeOutside D x k h
theorem descent (a : ∀ k ∈ ks, Justified D x cap ks k) (k) (u : k ∈ ks) :
    Succeeds A x cap k := by
  rcases a k u with p|p|⟨h,f,l,r,v⟩
  · exact .inl (fun w _ => D.safe_run (D.safe_N p) w)
  · exact p
  exact lower r v (descent a h f)
termination_by m - k.val
decreasing_by omega
theorem reduce (a : A.Increasing) (b : cap ≤ x.v A.top)
    (g : ∀ k ∈ ks, Justified D x cap ks k) (q : Catches D x ks) : Wins A x cap := by
  apply wins a b
  intro k
  rcases q k with t | ⟨h,r,f,w⟩
  · exact .inl (fun z _ => D.safe_run (D.safe_N t) z)
  exact lower f w (descent g h r)
open Insert Insert.Census Cover
variable {P : Plan m}
theorem unionLegal {d : Word} {u v : ℕ} (a : Legal d u) (b : Legal d v) :
    Legal d (u ||| v) := by
  refine ⟨?_,?_⟩
  · apply Nat.or_lt_two_pow a.1 b.1
  intro i hi hu j hj
  rw [Nat.testBit_or,Bool.or_eq_true] at hu
  rw [Nat.testBit_or,Bool.or_eq_true]
  rcases hu with h|h
  · exact ⟨(a.2 i hi h j hj).1,.inl (a.2 i hi h j hj).2⟩
  exact ⟨(b.2 i hi h j hj).1,.inr (b.2 i hi h j hj).2⟩
theorem union_key (a : P.Valid) (legal : ∀ j, Legal P.codes (P.mask j))
    (k h : State m) :
    ∃ t, ∀ j, P.table.active t j = true ↔ P.table.active k j = true ∧ P.table.active h j = true := by
  obtain ⟨t,e⟩ := a.present _ (legal_mem (unionLegal (legal k) (legal h)))
      (.inr ⟨k,fun i b => by simp [Nat.testBit_or,b]⟩)
  refine ⟨t,fun j => ?_⟩
  rw [a.enabled,a.enabled,a.enabled,e]
  simp only [InMask,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun f => ⟨fun i b => f i (.inl b),fun i b => f i (.inr b)⟩,
    fun f i z => z.elim (f.1 i) (f.2 i)⟩
theorem active_last (a : P.Valid) {j : State m} (v : P.table.active P.table.top j = true) :
    j = P.table.top :=
  a.unique _ _ (InMask.antisymm (a.bounded j) ((a.enabled _ _).mp v))
theorem catch_all {D : P.table.Potential} (a : P.Valid)
    (has : ∀ k, k ≠ P.table.top → k ∈ ks) (s : D.Safe x P.table.top) : Catches D x ks := by
  intro k
  by_cases b : k = P.table.top
  · subst k
    exact .inl (fun j u => by rw [active_last a u]; exact s)
  exact .inr ⟨k,has k b,P.table.later_refl k,fun j t e => by rw [t] at e;contradiction⟩
theorem catch_above {D : P.table.Potential} (a : P.Valid) (legal : ∀ j, Legal P.codes (P.mask j))
    (has : ∀ h, P.table.active k h = true → h ≠ P.table.top → h ∈ ks)
    (supp : Support P.table x k) (s : D.Safe x P.table.top) : Catches D x ks := by
  intro h
  obtain ⟨t,g⟩ := union_key a legal k h
  have cold (j) (b : P.table.active k j = false) : D.Safe x j := by
    obtain ⟨u,v⟩ := supp j b
    simp [Table.Potential.Safe,u,v]
  by_cases e : t = P.table.top
  · subst t
    left
    intro j q
    cases b : P.table.active k j with
    | false => exact cold j b
    | true =>
      rw [active_last a ((g j).mpr ⟨b,q⟩)]
      exact s
  right
  have rt : P.table.active t t = true := (a.enabled _ _).mpr (InMask.refl _)
  refine ⟨t,has t ((g t).mp rt).1 e,fun j u => ((g j).mp u).2,?_⟩
  intro j u v
  apply cold
  cases b : P.table.active k j with
  | false => rfl
  | true => rw [(g j).mpr ⟨b,u⟩] at v; contradiction
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
structure Tip (A : Table.System (m+1)) (k : Fin (m+1)) : Prop where
  inc : A.Increasing
  fin : A.Terminal
  nd : A.states.Nodup
  proper : k ≠ A.top
  self : A.active k k = true
  above : ∀ j, A.active k j = true → j = k ∨ j = A.top
  edge : A.up k A.top = true
  count : A.e k A.top = 1
theorem single {α : Type} {s : List α} {k : α} (d : s.Nodup) (b : k ∈ s)
    (f : α → ℤ) (g : ∀ j, j ≠ k → f j = 0) : total s f = f k := by
  induction s with
  | nil => contradiction
  | cons j l ih =>
    rw [List.nodup_cons] at d
    rw [total]
    by_cases h : j = k
    · subst j
      have u : ∀ i ∈ l, f i = 0 := fun i m => g i (fun r => d.1 (r ▸ m))
      suffices v : total l f = 0 by rw [v,add_zero]
      clear b d ih
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [total,u i (by simp),zero_add,ih (fun t h => u _ (by simp [h]))]
    rw [g j h,zero_add]
    exact ih d.2 ((List.mem_cons.mp b).resolve_left (Ne.symm h))
def Isolated (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :=
  ∀ j, j ≠ k → j ≠ A.top → x.u j = 0 ∧ x.v j = 0
def gain (A : Table.System (m+1)) (x : Vec (Fin (m+1))) (k : Fin (m+1)) :=
  x.v k + (A.rate k + A.cost k A.top)*x.u k
namespace Tip
variable (f : Tip A k)
include f
theorem zero_off (s : Isolated A x k) (h j : Fin (m+1)) (p : j ≠ A.top) :
    (A.T h x).u j = (A.E h x).u j ∧
    (A.T h x).v j = (A.E h x).v j + A.diag h x j := by
  have cold (i) : A.count h x j i = 0 ∧ A.score h x j i = 0 := by
    by_cases u : i = A.top
    · subst i
      simp [Table.count,Table.score,f.fin.last]
    by_cases v : i = k
    · subst i
      have q : A.up k j = false := by
        cases b : A.up k j with
        | false => rfl
        | true =>
          have a := (f.above j (f.inc.move k j b)).resolve_right p
          rw [a] at b
          exact (Nat.lt_irrefl _ (A.rise k k b)).elim
      simp [Table.count,Table.score,q]
    obtain ⟨a,b⟩ := s i v u
    simp [Table.count,Table.score,a,b]
  have z := total_zero A.states (fun i => (cold i).1)
  have w := total_zero A.states (fun i => (cold i).2)
  simp [Table.T,Vec.add,Table.N,z,w]
theorem keep (s : Isolated A x k) (h : Fin (m+1)) : Isolated A (A.T h x) k := by
  intro j u v
  obtain ⟨a,b⟩ := f.zero_off s h j v
  obtain ⟨c,d⟩ := s j u v
  rw [a,b]
  simp [Table.E,Table.diag,c,d]
theorem final_step (s : Isolated A x k) (h : Fin (m+1)) :
    (A.T h x).v A.top = x.v A.top + (if A.active h k then gain A x k else 0) := by
  have only : ∀ i, i ≠ k → A.score h x A.top i = 0 := by
    intro i p
    by_cases b : i = A.top
    · subst i
      simp [Table.score,f.fin.last]
    obtain ⟨a,c⟩ := s i p b
    simp [Table.score,a,c]
  have q := single f.nd (f.inc.has k) _ only
  simp only [Table.T,Vec.add,Table.E,Table.N,Table.diag,A.top_active,ite_true,f.fin.free,
    zero_mul,zero_add,q,Table.score,f.edge,Bool.and_true,gain]
  cases A.active h k <;> simp [f.count,add_mul,add_assoc]
theorem eval (s : Isolated A x k) (w : List (Fin (m+1))) :
    ∃ t : ℕ, 2 * A.run w x = 2*x.v A.top +
      2*(t:ℤ)*gain A x k + (t:ℤ)*(t-1)*(A.rate k*x.u k) := by
  induction w generalizing x with
  | nil =>
    exact ⟨0,by simp [Table.run]⟩
  | cons i w ih =>
    obtain ⟨t,a⟩ := ih (f.keep s i)
    obtain ⟨u,v⟩ := f.zero_off s i k f.proper
    rw [f.final_step s] at a
    simp only [gain,u,v,Table.E,Table.diag] at a
    rw [Table.run,a]
    cases h : A.active i k with
    | false => exact ⟨0,by simp⟩
    | true =>
      refine ⟨t+1,?_⟩
      simp only [ite_true,Int.natCast_add,Int.natCast_one,gain]
      ring
theorem sufficient (g : ∀ t : ℕ, 2*cap ≤ 2*x.v A.top +
      2*(t:ℤ)*gain A x k + (t:ℤ)*(t-1)*(A.rate k*x.u k)) : Succeeds A x cap k := by
  right
  intro w _
  have s : Isolated A (A.E k x) k := by
    intro j a b
    have r : A.active k j = false := by
      cases c : A.active k j with
      | false => rfl
      | true => exact (b ((f.above _ c).resolve_left a)).elim
    simp [Table.E,r]
  obtain ⟨t,u⟩ := f.eval s (k::w)
  rw [Table.run,A.T_proj k k (A.later_refl k)] at u
  simp only [gain,Table.E,A.top_active,ite_true,f.self] at u
  have v := g t
  unfold gain at v
  omega
end Tip
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {A : Table.System (m+1)} {D : A.Potential}
variable {x : Vec (Fin (m+1))} {cap : ℤ} {k h : Fin (m+1)}
variable {ks : List (Fin (m+1))}
theorem best_n {n b d : ℕ} (p : 0 < b) (e : n = (d+b-1)/b) (t : ℕ) :
    2*(t:ℤ)*d - (t:ℤ)*(t-1)*b ≤ 2*(n:ℤ)*d - (n:ℤ)*(n-1)*b := by
  have l : d ≤ n*b := by
    have q : d+b-1 < (n+1)*b := by
      rw [e]
      exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul] at q
    omega
  have r : n*b ≤ d+b := by
    rw [e]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have f : (n:ℤ)*b ≤ (d:ℤ)+b := by exact_mod_cast r
  have g : (d:ℤ) ≤ (n:ℤ)*b := by exact_mod_cast l
  rcases Nat.lt_trichotomy t n with v|v|v
  · have j : ((t:ℤ)+n-1)*b ≤ 2*(d:ℤ) := by
      have u : (t:ℤ)+n-1 ≤ 2*n-2 := by omega
      linarith only [f,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg b)]
    have u : 0 ≤ (n:ℤ)-t := by omega
    linarith only [mul_le_mul_of_nonneg_left j u]
  · rw [v]
  · have j : 2*(d:ℤ) ≤ ((t:ℤ)+n-1)*b := by
      have u : 2*(n:ℤ) ≤ (t:ℤ)+n-1 := by omega
      linarith only [g,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg b)]
    have u : 0 ≤ (t:ℤ)-n := by omega
    linarith only [mul_le_mul_of_nonneg_left j u]
theorem win_vertex {b d c n : ℕ} (g : d = 0 ∨
    0 < b ∧ n*d ≤ c+n*(n-1)/2*b) (e : n = (d+b-1)/b) (t : ℕ) :
    2*(t:ℤ)*d - (t:ℤ)*(t-1)*b ≤ 2*(c:ℤ) := by
  rcases g with r | ⟨p,h⟩
  · rw [r,Nat.cast_zero,mul_zero,zero_sub]
    cases t with
    | zero => simp
    | succ t =>
      have q : 0 ≤ (↑(t+1):ℤ) * (↑(t+1)-1)*b := by
        apply mul_nonneg _ (Int.natCast_nonneg _)
        apply mul_nonneg (Int.natCast_nonneg _) (by omega)
      omega
  refine (best_n p e t).trans ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one] at h
    have f : (n+1)*d*2 ≤ c*2+(n+1)*n*b := by
      refine (Nat.mul_le_mul_right _ h).trans ?_
      rw [Nat.add_mul]
      apply Nat.add_le_add_left
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have r : ((n:ℤ)+1)*d*2 ≤ (c:ℤ)*2+(n+1)*n*b := by exact_mod_cast f
    push_cast
    linarith only [r]
theorem tip_last (t : Tip A k) {u c a b : ℕ} (slack : (c:ℤ) = x.v A.top - cap)
    (low : -(a:ℤ) ≤ gain A x k) (slope : (b:ℤ) = A.rate k*x.u k)
    (f : a = 0 ∨ 0 < b ∧ u*a ≤ c+u*(u-1)/2*b) (e : u = (a+b-1)/b) :
    Succeeds A x cap k := by
  apply t.sufficient
  intro v
  have k := win_vertex f e v
  rw [← slope]
  linarith only [k,slack,mul_le_mul_of_nonneg_left low (Int.natCast_nonneg v)]
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {A : Table.System (m+1)} {D : A.Potential}
variable {a : Matrix m} {k i j : Axis m} {x : Vec (Axis m)} {z : Batch m} {c : ℕ}
structure Matches (D : A.Potential) (z : Batch m) (x : Vec (Axis m)) : Prop where
  count : ∀ i, (z.u i:ℤ) = x.u i
  credit : ∀ i, (z.q i:ℤ) = x.v i + ((lift:ℤ)+D.L i)*x.u i
def qty (A : Table.System (m+1)) (j i : Axis m) : ℤ :=
  if A.up j i then A.e j i else 0
def payment (D : A.Potential) (j i : Axis m) : ℤ :=
  (if j = i then A.rate j else 0) +
  if A.up j i then A.e j i*(A.rate j+D.L i-D.L j) + A.cost j i else 0
structure KernelOK (D : A.Potential) (a : Matrix m) : Prop where
  terminal : A.Terminal
  nd : A.states.Nodup
  total : ∀ i, i ∈ A.states
  qty_ok : ∀ j, j ≠ A.top → ∀ i, ((a j).u i:ℤ) = qty A j i
  pay_ok : ∀ j, j ≠ A.top → ∀ i, ((a j).q i:ℤ) = payment D j i
def charge (A : Table.System (m+1)) (k : Axis m) (x : Vec (Axis m)) (i j : Axis m) : ℤ :=
  if j = i then A.diag k x i else 0
theorem portion_sum {f : Axis m → ℕ} {g : Axis m → ℤ}
    (h : ∀ j, j ≠ A.top → A.active k j = true → (f j:ℤ) = g j)
    (u : ∀ j, A.active k j = false → g j = 0)
    (v : g A.top = 0) : (accum (A.remain k) f:ℤ) = total A.states g := by
  unfold Table.remain Table.used
  induction A.states with
  | nil => rfl
  | cons j l ih =>
    rw [List.filter_cons,total]
    cases t : A.active k j with
    | false =>
      rw [if_neg (by decide),u j t,zero_add]
      exact ih
    | true =>
      rw [if_pos rfl,List.filter_cons]
      by_cases q : j = A.top
      · rw [if_neg (by exact fun b => (bne_iff_ne.mp b) q),q,v,zero_add]
        exact ih
      rw [if_pos (bne_iff_ne.mpr q),accum,Int.natCast_add,h j q t,ih]
namespace Matches
variable (h : Matches D z x)
include h
theorem nonnegative (i) : 0 ≤ x.u i := by rw [← h.count];omega
theorem safe (b : z.u i*lift ≤ z.q i) : D.Safe x i := by
  have v : (z.u i:ℤ)*lift ≤ z.q i := by exact_mod_cast b
  rw [h.count,h.credit] at v
  exact ⟨h.nonnegative i,by linarith only [v]⟩
omit h in
theorem tip (t : A.top = Fin.last m) (q : z.Small) :
    field z.raw = z.u A.top ∧ Bulk.credit z.raw = z.q A.top := by
  have w := q.read A.top
  rw [t] at w ⊢
  simpa only [offset,Fin.val_last,Nat.sub_self,Nat.mul_zero,Nat.shiftRight_zero] using w
theorem budget (t : A.top = Fin.last m) (q : z.Small)
    (g : field z.raw * lift + c ≤ Bulk.credit z.raw) :
    (c:ℤ) ≤ x.v A.top ∧ (↑(Bulk.credit z.raw - (field z.raw * lift+c)):ℤ) = x.v A.top - c := by
  have r : (↑(field z.raw):ℤ)*lift+c ≤ Bulk.credit z.raw := by exact_mod_cast g
  obtain ⟨b,e⟩ := tip t q
  rw [b,e,h.credit,h.count,D.top_zero] at r
  rw [Nat.cast_sub g,Nat.cast_add,Nat.cast_mul,b,e,h.credit,h.count,D.top_zero]
  constructor <;> linarith only [r]
variable (w : KernelOK D a)
include w
theorem u_next (k i : Axis m) :
    ((dot a z (A.remain k)).u i:ℤ) = (A.N k x).u i := by
  apply portion_sum
  · intro j f v
    rw [Int.natCast_mul,h.count,w.qty_ok j f,qty,Table.count,v,Bool.true_and]
    split <;> ring
  · intro j f
    simp [Table.count,f]
  simp [Table.count,w.terminal.last]
theorem q_next (k i : Axis m) :
    ((dot a z (A.remain k)).q i:ℤ) = (A.N k x).v i + ((lift:ℤ)+D.L i)*(A.N k x).u i := by
  have r : total A.states (charge A k x i) = A.diag k x i := by
    rw [single w.nd (w.total i) _ (fun j u => by simp [charge,u])]
    simp [charge]
  change _ = A.diag k x i + total A.states (A.score k x i) +
      ((lift:ℤ)+D.L i)*total A.states (A.count k x i)
  rw [← r,← total_mul,← total_add,← total_add]
  apply portion_sum
  · intro j f v
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,h.count,h.credit,w.qty_ok j f,w.pay_ok j f]
    simp only [charge,qty,payment,Table.count,Table.score,v,Bool.true_and]
    by_cases q : j = i
    · subst j
      simp only [Table.diag,v,ite_true]
      split <;> ring
    simp only [if_neg q]
    split <;> ring
  · intro j f
    by_cases q : j = i
    · subst j
      simp [charge,Table.diag,Table.score,Table.count,f]
    simp [charge,Table.score,Table.count,f,q]
  by_cases q : A.top = i
  · subst i
    simp [charge,Table.diag,Table.score,Table.count,w.terminal.free,w.terminal.last]
  simp [charge,Table.score,Table.count,q,w.terminal.last]
theorem next (k : Axis m) (full : Bool) :
    Matches D (overlaid a z (A.remain k) (A.active k) full)
      (if full then A.T k x else A.N k x) := by
  cases full with
  | false => exact ⟨h.u_next w k,h.q_next w k⟩
  | true =>
    constructor
    · intro i
      simp only [overlaid,ite_true,part,Int.natCast_add,h.u_next w,Table.T,Vec.add,Table.E]
      cases A.active k i <;> simp [h.count,add_comm]
    intro i
    simp only [overlaid,ite_true,part,Int.natCast_add,h.q_next w,Table.T,Vec.add,Table.E]
    cases A.active k i <;> simp [h.credit]
    ring
end Matches
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {A : Table.System (m+1)} {D : A.Potential}
variable {a : Matrix m} {k i j : Axis m} {x : Vec (Axis m)} {z : Batch m} {c : ℕ}
structure Script (p : Program) (D : A.Potential) (a : Matrix m) : Prop where
  top : A.top = Fin.last m
  flat : p.flat = unitLine m
  inc : A.Increasing
  kernel : KernelOK D a
  col : ∀ j, j ≠ A.top → Window p a (A.remain j)
  height : ∀ j, j ≠ A.top → (p.atR j.val).height = offset j
  mask : ∀ j, j ≠ A.top → (p.atR j.val).mask = marker (A.active j)
  above : ∀ j, j ≠ A.top → (p.atR j.val).children = (A.remain j).map Fin.val
  peers : ∀ j, j ≠ A.top → ∀ w ∈ (p.atR j.val).succ,
    ∃ k, k ≠ A.top ∧ j.val < k.val ∧ A.active j k = true ∧ w = marker (A.active k)
  tip : ∀ j, j ≠ A.top → (p.atR j.val).succ = [] → Tip A j
  cost : ∀ j, j ≠ A.top → ((p.atR j.val).pay:ℤ) = payment D j A.top
  rate : ∀ j, j ≠ A.top → ((p.atR j.val).r:ℤ) = A.rate j
  catches : ∀ {y : Vec (Axis m)} {k}, Support A y k → D.Safe y A.top → Catches D y (A.remain k)
def Family (A : Table.System (m+1)) (l : List (Axis m)) : Prop :=
  (∀ k ∈ l, k ≠ A.top) ∧ ∀ j ∈ l, ∀ k, k ≠ A.top → A.active j k = true → k ∈ l
theorem upperFamily (b : A.Increasing) (i : Axis m) : Family A (A.remain i) := by
  simp only [Family,Table.remain,Table.used,List.mem_filter,bne_iff_ne]
  exact ⟨fun _ h => h.2,fun j h k a c => ⟨⟨b.has k,b.mono i j k h.1.2 c⟩,a⟩⟩
theorem bypass_true {d : ℕ} {l : List ℕ} (h : bypass d l = true) :
    ∃ w ∈ l, d &&& w = d := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [bypass,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with q|q
    · exact ⟨a,by simp,q⟩
    obtain ⟨w,u,g⟩ := ih q
    exact ⟨w,by simp [u],g⟩
def Fired (p : Program) (f : Again) (x cap m c : ℕ) (r : Row) : Prop :=
  m &&& r.mask = 0 ∨
  (∃ w ∈ r.succ, (m &&& r.mask) &&& w = (m &&& r.mask)) ∨
  (r.succ = [] ∧ last x c r = true) ∨
  ∃ full t, 0 < f r.children (p.shift x r full) (if full then cap else 0) t
theorem keep_visiting {r : ℕ} {u : ℕ → ℕ} (a : 0 < if r == 0 then 0 else u r) :
    r ≠ 0 ∧ 0 < u r := by
  split at a
  · omega
  next b => exact ⟨mt beq_iff_eq.mpr b,a⟩
theorem seen {f : Again} {x cap d c t : ℕ} {l : List ℕ}
    (b : 0 < p.visit f x cap d c l t) (i : ℕ) (u : i ∈ l) :
    Fired p f x cap d c (p.atR i) := by
  induction l generalizing t with
  | nil => contradiction
  | cons j l ih =>
    rw [Program.visit] at b
    dsimp only at b
    obtain ⟨v,e⟩ := keep_visiting (u:=p.visit f x cap d c l) b
    rcases List.mem_cons.mp u with rfl|a
    · unfold Fired
      split at v
      · next w =>
        rw [Bool.or_eq_true,beq_iff_eq] at w
        exact w.imp_right (fun k => .inl (bypass_true k))
      · split at v
        · next a =>
          split at v
          · next z => exact .inr (.inr (.inl ⟨List.isEmpty_iff.mp a,z⟩))
          contradiction
        · exact .inr (.inr (.inr ⟨p.pick t,t+1,Nat.zero_lt_of_ne_zero v⟩))
    exact ih e a
theorem last_sound (h : Script p D a) (q : Matches D z x) (t : z.Small)
    (u : k ≠ A.top) (emp : (p.atR k.val).succ = [])
    (slack : field z.raw * lift + c ≤ credit z.raw)
    (b : last z.raw (credit z.raw - (field z.raw*lift+c)) (p.atR k.val) = true) :
    Succeeds A x c k := by
  have f := h.tip k u emp
  obtain ⟨l,r⟩ := t.read k
  simp only [last,h.height _ u,l,r,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,
    decide_eq_true_eq] at b
  apply tip_last f (q.budget h.top t slack).2 _ _ b rfl
  · have g := h.cost k u
    simp only [payment,u,ite_false,f.edge,ite_true,f.count,D.top_zero] at g
    apply neg_le.mpr
    have le : ((z.u k * lift:ℕ):ℤ) - (↑(z.q k + (p.atR k.val).pay * z.u k):ℤ) ≤
        (↑(z.u k * lift - (z.q k + (p.atR k.val).pay * z.u k)):ℤ) := by omega
    apply le_trans _ le
    rw [gain,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,q.count,q.credit,g]
    exact le_of_eq (by ring)
  · rw [Nat.cast_mul,q.count,h.rate k u,mul_comm]
end Bulk
end

section
namespace Bulk
open Tercio
variable {m : ℕ} {p : Program} {A : Table.System (m+1)} {D : A.Potential}
variable {a : Matrix m} {k i j : Axis m} {x : Vec (Axis m)} {z : Batch m} {c : ℕ}
def ValidAt (f : Again) (D : A.Potential) := ∀ {s z x c t},
  Family A s → Matches D z x → z.Small → (D.Safe x A.top → Catches D x s) →
  0 < f (s.map Fin.val) z.raw c t → Wins A x c
namespace Script
variable (h : Script p D a)
include h
theorem descent_ok {f : Again} (ih : ValidAt f D)
    (q : Matches D z x) (t : z.Tight) (u : k ≠ A.top)
    {full : Bool} {v : ℕ}
    (b : 0 < f (p.atR k.val).children (p.shift z.raw (p.atR k.val) full)
          (if full then c else 0) v) : Succeeds A x c k := by
  have v0 := h.above k u
  rw [v0,(h.col k u).overlay t h.flat _ v0 (h.mask k u)] at b
  have g := ih (upperFamily h.inc k) (q.next h.kernel k full)
      ((h.col k u).padding t _ full) (h.catches (by
        cases full with
        | true => exact (cold h.inc _ k).2
        | false => exact (cold h.inc _ k).1)) b
  cases full with
  | false => exact .inl g
  | true => exact .inr g
theorem justified {s : List (Axis m)} {f : Again} (ih : ValidAt f D)
    (l : Family A s) (q : Matches D z x) (t : z.Tight) (u : k ∈ s)
    (slack : field z.raw * lift + c ≤ credit z.raw)
    (use : Fired p f z.raw c (p.bad z.raw) (credit z.raw - (field z.raw*lift+c))
              (p.atR k.val)) : Justified D x c s k := by
  have ne := l.1 k u
  rcases use with clear | ⟨w,a0,e⟩ | ⟨emp,g⟩ | ⟨full,a1,b⟩
  · rw [h.mask k ne] at clear
    exact .inl (fun j a => q.safe (clear_mark t h.flat clear j a))
  · obtain ⟨j,f,b,r,rfl⟩ := h.peers k ne w a0
    rw [h.mask k ne] at e
    refine .inr (.inr ⟨j,l.2 k u j f r,b,fun i h' => h.inc.mono _ _ _ r h',?_⟩)
    exact fun i x y => q.safe (clear_diff t h.flat e i x y)
  · exact .inr (.inl (last_sound h q t.small ne emp slack g))
  · exact .inr (.inl (h.descent_ok ih q t ne b))
theorem check (fuel : ℕ) : ValidAt (p.run fuel) D := by
  induction fuel with
  | zero =>
    intro s z x c t _ _ _ _ b
    simp only [Program.run,lt_self_iff_false] at b
  | succ n ih =>
    intro s z x c t family match0 small catches b
    rw [Program.run] at b
    dsimp only at b
    split at b
    · omega
    next test =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Bool.not_eq_true,not_lt] at test
      have tight := small.tighten h.flat test.1
      have target := (match0.budget h.top small test.2).1
      have good : D.Safe x A.top := by
        refine ⟨match0.nonnegative _,?_⟩
        rw [D.top_zero,zero_mul,add_zero]
        exact (Int.natCast_nonneg c).trans target
      refine reduce h.inc target ?_ (catches good)
      intro k u
      split at b
      · next a =>
        have clean := clear_bad tight h.flat (beq_iff_eq.mp a)
        exact .inl (fun j _ => match0.safe (clean j))
      · have g := seen b k.val (List.mem_map.mpr ⟨k,u,rfl⟩)
        exact h.justified ih family match0 tight u test.2 g
end Script
open Insert Insert.Census Cover
theorem sound {P : Plan m} {D : P.table.Potential} (pv : P.Valid)
    (h : Script p D a) (n : p.rows.length = m)
    (q : Matches D z P.begin) (u : z.Small)
    {fuel : ℕ} (f : p.valid fuel z.raw = true) : Wins P.table P.begin 1 := by
  let ks := Plan.keys (m:=m)
  have has : ∀ k, k ≠ P.table.top → k ∈ ks := fun j b =>
    List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr b⟩
  have fam : Family P.table ks := ⟨fun _ w => bne_iff_ne.mp (List.mem_filter.mp w).2,
    fun _ _ i b _ => has i b⟩
  have shape : ks.map Fin.val = List.range m := by
    change ((List.finRange (m+1)).filter (· != Fin.last m)).map Fin.val = _
    rw [List.finRange_succ_last]
    simp
    rw [List.filter_eq_self.mpr]
    · apply List.ext_getElem
      · simp
      · intro i h0 h1
        simp
    intro i ui
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ui
    apply bne_iff_ne.mpr
    intro w
    have e := congrArg Fin.val w
    simp at e
    omega
  rw [Program.valid,n,decide_eq_true_eq,← shape] at f
  exact h.check fuel fam q u (catch_all pv has) f
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
def select (d : Word) (p : ℕ) :=
  (List.range d.length).filter (fun i => !p.testBit i && sub (d.getD i 0) p)
def firm {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)
theorem firm_eq {α : Type} (f : ℕ → α) (p : ℕ) : firm f p = f p := by cases p <;> rfl
structure MapSet (m : ℕ) where
  d : Word
  ids : Word
  pot : ℕ
namespace MapSet
variable {m : ℕ} (S : MapSet m)
def mask (i : Axis m) : ℕ := S.ids.getD i.val 0
def tag (p : ℕ) := (S.pot >>> (64*(m-S.ids.idxOf p))) % 2^64
def token (p : ℕ) : ℕ :=
  let i := S.ids.idxOf p
  if i ≤ m then 1 <<< (span*(m-i)) else 0
def L (i : Axis m) : ℤ := (S.tag (S.mask i):ℤ) - lift
end MapSet
structure Trace where
  count : ℕ
  value : ℕ
  ok : Bool
def rangeOK (m k x : ℕ) : Bool := x &&& (unitLine m * (2^k-1)) == x
def Trace.trim (m : ℕ) (u v : ℕ) (b : Bool) : Trace :=
  ⟨u,v,b && rangeOK m 20 u && rangeOK m 112 v⟩
structure Scheme (m : ℕ) where
  S : MapSet m
  advance : ℕ
  tip : ℕ → ℕ
  step : ℕ → ℕ → ℤ
namespace Scheme
variable {m : ℕ} (a : Scheme m)
def inc (p i : ℕ) : ℤ := a.step p i + a.advance
def start (p n : ℕ) := a.tip p + n * a.advance
def checks (p : ℕ) (g : ℕ → Trace) (l : Word) : Bool :=
  l.all fun i => (g (put p i)).ok && decide (0 ≤ a.inc p i) && decide (a.inc p i ≤ 2^81)
def join (p n : ℕ) (g : ℕ → Trace) (l : Word) : Trace :=
  let u := a.S.token p
  let v := a.start p n
  let e := fun i => g (put p i)
  Trace.trim m
    (u + accum l (fun i => (e i).count))
    (u*v + accum l (fun i => (e i).value + (e i).count * (a.inc p i).toNat))
    (decide (l.length ≤ 128) && decide (v ≤ 2^112) && a.checks p g l)
def walk : ℕ → ℕ → Trace
  | 0 => firm fun p =>
    let u := a.S.token p
    Trace.trim m u (u*a.start p 0) ((select a.S.d p).isEmpty && decide (a.start p 0 ≤ 2^112))
  | n+1 => firm fun p => a.join p (n+1) (walk n) (select a.S.d p)
end Scheme
def toll : ℕ := 2^80
namespace MapSet
variable {m : ℕ} (S : MapSet m)
def left (p : ℕ) := (List.range S.d.length).countP (fun i => !p.testBit i)
def costs (f : Tariff) : Scheme m :=
  ⟨S,toll,S.tag,fun p i => f.rate p + f.edge p i⟩
def late (c : ℕ) : Scheme m :=
  ⟨S,0,fun _ => 0,fun p i => if i == S.d.length-1 && !sub c p then 1 else 0⟩
def table (f : Tariff) (p : ℕ) := (S.costs f).walk (S.left p) p
def inc (j i : Axis m) : Bool := sub (S.mask j) (S.mask i)
def up (j : Axis m) : List (Axis m) := (Plan.keys (m:=m)).filter (S.inc j)
def covers (j : Axis m) := (S.up j).filter fun i =>
  let bits := S.mask j ^^^ S.mask i
  decide (j.val < i.val) && (bits &&& (bits-1) == 0)
def lhs (f : Tariff) (p : ℕ) : ℕ :=
  (S.table f p).value + (f.rate p).toNat * (S.table f p).count
def rhs (f : Tariff) (p : ℕ) : ℕ :=
  (S.tag p + S.left p * toll) * (S.table f p).count
def pay (f : Tariff) (p : ℕ) := S.lhs f p - S.rhs f p
def row (f : Tariff) (j : Axis m) : Row :=
  let p := S.mask j
  let v := S.pay f p
  { height := offset j
    mat := ((S.table f p).count - S.token p) + scale*v
    mask := marker (S.inc j)
    children := (S.up j).map Fin.val
    succ := (S.covers j).map fun i => marker (S.inc i)
    r := (f.rate p).toNat
    pay := v % radix }
def program (f : Tariff) (hints : ℕ) : Program :=
  ⟨Plan.keys.map (S.row f),unitLine m,hints⟩
def test (f : Tariff) (j : Axis m) : Bool :=
  let p := S.mask j
  let v := S.pay f p
  (S.table f p).ok && decide (0 ≤ f.rate p) && decide (f.rate p ≤ 2^70) &&
    rangeOK m 70 v && (v + S.rhs f p == S.lhs f p) &&
    (! (S.covers j).isEmpty || (S.up j == [j] && (S.table f p).count % radix == 1))
end MapSet
end Bulk
end

section
namespace Bulk
variable {α : Type} {m k x y : ℕ}
theorem parcel [DecidableEq α] {l : List α} (d : l.Nodup) {x b : ℕ} (a : b < radix) :
    ∃ f : α → ℕ, (∀ i, f i ≤ b) ∧
      x &&& pack l (fun _ => b) = pack l f := by
  induction l generalizing x with
  | nil => exact ⟨fun _ => 0, fun _ => Nat.zero_le _,by simp [pack]⟩
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp d
    obtain ⟨g,bg,sg⟩ := ih nd (x:=x/radix)
    let v := x%radix &&& b
    refine ⟨fun j => if j = i then v else g j, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact Nat.and_le_right
      exact bg j
    rw [pack,pack,if_pos rfl]
    have cc : pack l (fun j => if j = i then v else g j) = pack l g := by
      exact pack_congr (fun j h => if_neg (fun e : j = i => ne (e ▸ h)))
    rw [cc,← sg]
    have t := pack_bits (x:=x/radix) (y:=pack l (fun _ => b)) (Nat.mod_lt x radix_pos) a
    rw [Nat.mod_add_div] at t
    exact t
theorem extract {f : Axis m → ℕ} (u : ∀ i, f i < radix) (e : x = pack (slots m) f)
    (j : Axis m) : dotAt j x = f j := by rw [e,dotAt,arrived u]
theorem ranged (h : rangeOK m k x = true) (b : 2^k ≤ radix) :
    x = pack (slots m) (fun i => dotAt i x) ∧ ∀ i : Axis m, dotAt i x < 2^k := by
  have sm : 2^k-1 < radix := by have := Nat.two_pow_pos k; omega
  have nd : (slots m).Nodup := (List.nodup_finRange (m+1)).reverse.imp Ne.symm
  obtain ⟨f,w,g⟩ := parcel (x:=x) nd sm
  simp only [rangeOK,beq_iff_eq,unitLine,pack_mul,one_mul] at h
  have a := h.symm.trans g
  have e := extract (fun i => lt_of_le_of_lt (w i) sm) a
  refine ⟨a.trans (pack_congr (fun i _ => (e i).symm)), fun i => ?_⟩
  rw [e]
  have := w i
  have := Nat.two_pow_pos k
  omega
theorem accumPack {l : List α} {x : α → ℕ} {f : α → Axis m → ℕ}
    (b : ∀ i ∈ l, x i = pack (slots m) (f i)) :
    accum l x = pack (slots m) (fun j => accum l (fun i => f i j)) := by
  induction l with
  | nil => exact (pack_zero _).symm
  | cons i l ih =>
    simp only [accum,b i (by simp),ih (fun u h => b u (by simp [h])),pack_add]
theorem accumMax {l : List α} {f : α → ℕ} {a : ℕ}
    (h : ∀ j ∈ l, f j ≤ a) : accum l f ≤ l.length * a := by
  induction l with
  | nil => simp [accum]
  | cons j l ih =>
    rw [accum,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i h' => h i (by simp [h']))) (h j (by simp))
theorem cnt20 : 2^20 ≤ radix := by decide +kernel
theorem amt70 : 2^70 ≤ radix := by decide +kernel
theorem amt112 : 2^112 ≤ radix := by decide +kernel
structure Good (m : ℕ) (u : Trace) : Prop where
  cnt : u.count = pack (slots m) (fun i => dotAt i u.count)
  val : u.value = pack (slots m) (fun i => dotAt i u.value)
  small : ∀ i : Axis m, dotAt i u.count < 2^20
  fits : ∀ i : Axis m, dotAt i u.value < 2^112
theorem trimmed {g : Trace} (c : rangeOK m 20 g.count = true)
    (v : rangeOK m 112 g.value = true) : Good m g :=
  ⟨(ranged c cnt20).1,(ranged v amt112).1,(ranged c cnt20).2,(ranged v amt112).2⟩
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {α : Type} {m : ℕ}
theorem beacon [DecidableEq α] {l : List α} {i : α} (d : l.Nodup) (h : i ∈ l) :
    pack l (fun j => if j = i then 1 else 0) = radix ^ l.idxOf i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp d
    simp only [pack,idxOf_cons_eq]
    by_cases e : j = i
    · subst j
      have s : pack l (fun j => if j = i then 1 else 0) = 0 := by
        apply Eq.trans _ (pack_zero l)
        exact pack_congr (fun a b => if_neg (fun v : a = i => nm (v ▸ b)))
      simp [s]
    simp only [e,ite_false,zero_add,ih nd ((List.mem_cons.mp h).resolve_left (Ne.symm e)),
      pow_succ,Nat.mul_comm]
theorem slot_index (i : Axis m) : (slots m).idxOf i = m-i.val := by
  have nd : (slots m).Nodup := (List.nodup_finRange (m+1)).reverse.imp Ne.symm
  have a : m-i.val < (slots m).length := by simp [slots]
  have t : (slots m)[m-i.val] = i := by
    apply Fin.ext
    simp only [slots,List.getElem_reverse,List.getElem_finRange, Fin.val_cast,List.length_finRange]
    omega
  have u := nd.idxOf_getElem _ a
  rwa [t] at u
namespace MapSet
variable {S : MapSet m}
structure ListOK (S : MapSet m) : Prop where
  len : S.ids.length = m+1
  nd : S.ids.Nodup
def single (S : MapSet m) (p : ℕ) (j : Axis m) : ℕ := if S.mask j = p then 1 else 0
theorem single_le (S : MapSet m) (p : ℕ) (i : Axis m) : S.single p i ≤ 1 := by
  unfold single;split <;> omega
namespace ListOK
variable (h : S.ListOK)
include h
theorem lt (j : Axis m) : j.val < S.ids.length := by rw [h.len];exact j.isLt
theorem get (j : Axis m) : S.mask j = S.ids[j.val]'(h.lt j) := by
  simp [mask,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (h.lt j)]
theorem pos (j : Axis m) : S.ids.idxOf (S.mask j) = j.val := by
  rw [h.get,h.nd.idxOf_getElem]
theorem uniq {j i : Axis m} (e : S.mask j = S.mask i) : j = i := by
  apply Fin.ext
  rw [← h.pos j,← h.pos i,e]
theorem rep (p : ℕ) : S.token p = pack (slots m) (S.single p) := by
  unfold token
  dsimp only
  split
  next b =>
    let j : Axis m := ⟨S.ids.idxOf p,by omega⟩
    have e : S.mask j = p := by
      rw [h.get j]
      exact List.getElem_idxOf (h.lt j)
    have u : S.single p = fun i => if i = j then 1 else 0 := by
      funext i
      unfold single
      simp only [← e,show (S.mask i = S.mask j) = (i = j) from propext ⟨h.uniq,fun r => congrArg S.mask r⟩]
    have nd : (slots m).Nodup := (List.nodup_finRange (m+1)).reverse.imp Ne.symm
    rw [u,beacon nd (every j),slot_index,Nat.shiftLeft_eq,one_mul,Nat.pow_mul]
    rfl
  next b =>
    symm
    apply Eq.trans _ (pack_zero (slots m))
    apply pack_congr
    intro i _
    unfold single
    apply if_neg
    intro e
    rw [← e,h.pos] at b
    omega
end ListOK
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace Scheme
variable {m n p : ℕ} {a : Scheme m}
theorem halt (ok : (a.walk 0 p).ok = true) : select a.S.d p = [] := by
  simp only [walk,firm_eq,Trace.trim,Bool.and_eq_true] at ok
  exact List.isEmpty_iff.mp ok.1.1.1
theorem expand (ok : (a.walk n p).ok = true) :
    a.walk n p = a.join p n (a.walk (n-1)) (select a.S.d p) := by
  cases n with
  | zero =>
    rw [halt ok,walk,firm_eq,join]
    simp [accum,checks,halt ok]
  | succ n => rw [walk,firm_eq,Nat.add_sub_cancel]
theorem good (ok : (a.walk n p).ok = true) : Good m (a.walk n p) := by
  rw [expand ok] at *
  simp only [join,Trace.trim,Bool.and_eq_true] at ok
  exact trimmed ok.1.2 ok.2
theorem conditions (ok : (a.walk n p).ok = true) :
    (select a.S.d p).length ≤ 128 ∧ a.start p n ≤ 2^112 ∧
    ∀ i ∈ select a.S.d p, (a.walk (n-1) (put p i)).ok = true ∧
      0 ≤ a.inc p i ∧ a.inc p i ≤ 2^81 := by
  rw [expand ok] at ok
  simp only [join,checks,Trace.trim,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,fun i h =>
    let t := ok.1.1.2 i h
    ⟨t.1.1,t.1.2,t.2⟩⟩
def u (a : Scheme m) (n p : ℕ) (j : Axis m) := dotAt j (a.walk n p).count
def v (a : Scheme m) (n p : ℕ) (j : Axis m) := dotAt j (a.walk n p).value
theorem split_u (list : a.S.ListOK) (ok : (a.walk n p).ok = true) (j : Axis m) :
    a.u n p j = a.S.single p j +
      accum (select a.S.d p) (fun i => a.u (n-1) (put p i) j) := by
  obtain ⟨len,_,q⟩ := conditions ok
  have fit (i) (h : i ∈ select a.S.d p) := good (q i h).1
  unfold u
  rw [expand ok]
  apply extract
  · intro l
    have d := accumMax (l:=select a.S.d p) (a:=2^20)
      (f:=fun i => dotAt l (a.walk (n-1) (put p i)).count)
      (fun i h => ((fit i h).small l).le)
    have := a.S.single_le p l
    have := show 1+128*2^20 < radix by decide +kernel
    omega
  · simp only [join,Trace.trim,list.rep]
    rw [accumPack (f:=fun i j => a.u (n-1) (put p i) j)
        (fun i h => (fit i h).cnt),pack_add]
    rfl
theorem split_v (list : a.S.ListOK) (ok : (a.walk n p).ok = true) (j : Axis m) :
    a.v n p j = a.S.single p j * a.start p n +
      accum (select a.S.d p) (fun i =>
        a.v (n-1) (put p i) j + a.u (n-1) (put p i) j * (a.inc p i).toNat) := by
  obtain ⟨len,startOK,q⟩ := conditions ok
  have fit (i) (h : i ∈ select a.S.d p) := good (q i h).1
  let f (i) (k) := a.v (n-1) (put p i) k + a.u (n-1) (put p i) k * (a.inc p i).toNat
  change dotAt j (a.walk n p).value = _
  rw [expand ok]
  apply extract
  · intro l
    have d := accumMax (l:=select a.S.d p) (a:=2^112+2^20*2^81)
      (f:=fun i => f i l) (fun i h => Nat.add_le_add ((fit i h).fits l).le
        (Nat.mul_le_mul ((fit i h).small l).le (by have := (q i h).2.2;omega)))
    have e := Nat.mul_le_mul (a.S.single_le p l) startOK
    have := show 2^112+128*(2^112+2^20*2^81) < radix by decide +kernel
    dsimp only [f] at d
    omega
  · simp only [join,Trace.trim,list.rep,pack_mul]
    rw [accumPack (f:=f) (fun i h => ?_),pack_add]
    rw [(fit i h).val,(fit i h).cnt,pack_mul,pack_add]
    rfl
end Scheme
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {d w : Word} {m n p q i : ℕ}
theorem mem_select : i ∈ select d p ↔
    ∃ h : i < d.length, p.testBit i = false ∧ d[i] &&& p = d[i] := by
  simp only [select,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.not_eq_true',
    sub,beq_iff_eq]
  constructor
  · rintro ⟨h,u,v⟩
    exact ⟨h,u,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using v⟩
  rintro ⟨h,u,v⟩
  exact ⟨h,u,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using v⟩
def kids (d : Word) (p q i : ℕ) :=
  (blocks d d.length (put p i) q).map (i :: ·)
theorem split_blocks (d : Word) (p q : ℕ) :
    (blocks d d.length p q).Perm
      ((if q = p then [[]] else []) ++ (select d p).flatMap (kids d p q)) := by
  have nodup : ((select d p).flatMap (kids d p q)).Nodup := by
    refine flat_unique (List.nodup_range.filter _) (fun i _ =>
      nodup_map_cons i (nodup_blocks _ _ _ _)) ?_
    intro i _ j _ a h k
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨v,_,e⟩ := List.mem_map.mp k
    exact (List.cons.inj e).1.symm
  have empty : [] ∉ (select d p).flatMap (kids d p q) := by
    simp [List.mem_flatMap,kids]
  apply same (nodup_blocks _ _ _ _) _
  · intro l
    rw [mem_blocks,List.mem_append]
    cases l with
    | nil =>
      apply Iff.intro
      · intro t
        left
        simp [show q = p from t.2.2.symm]
      intro t
      have u := t.resolve_right empty
      split at u
      next e => simp [Block,WordOK,Named,carry,e]
      contradiction
    | cons i w =>
      have eq : i::w ∉ (if q = p then ([[]]:List Word) else []) := by split <;> simp
      simp only [eq, false_or,List.mem_flatMap,kids,List.mem_map]
      constructor
      · rintro ⟨h,a,c⟩
        obtain ⟨v,b,t,r⟩ := legal_cons.mp a
        exact ⟨i,mem_select.mpr ⟨v,b,t⟩,w,mem_blocks.mpr ⟨fun j u => h j (by simp [u]),r,c⟩,rfl⟩
      rintro ⟨j,g,w',h,e⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      obtain ⟨u,off,v⟩ := mem_select.mp g
      obtain ⟨b,t,r⟩ := mem_blocks.mp h
      exact ⟨fun k x => (List.mem_cons.mp x).elim (fun z => z.symm ▸ u) (b k),
        legal_cons.mpr ⟨u,off,v,t⟩,r⟩
  · split
    · exact List.nodup_cons.mpr ⟨empty,nodup⟩
    exact nodup
namespace Scheme
variable (a : Scheme m)
def score (p : ℕ) : Word → ℤ
  | [] => 0
  | i::w => a.step p i + score (put p i) w
def invoice (p q : ℕ) := (blocks a.S.d a.S.d.length p q).map (a.score p)
theorem split_scores (p q : ℕ) :
    (a.invoice p q).Perm
      ((if q = p then [0] else []) ++
        (select a.S.d p).flatMap (fun i => Tercio.charge (a.step p i) (a.invoice (put p i) q))) := by
  have h := (split_blocks a.S.d p q).map (a.score p)
  apply h.trans
  apply List.Perm.of_eq
  rw [List.map_append,List.map_flatMap]
  congr 1
  · split <;> rfl
  · apply flat_eq
    intro i _
    simp only [kids,invoice,Tercio.charge,List.map_map,Function.comp_def,score]
    simp [Int.add_comm]
theorem spread (p : ℕ) (j : Axis m) :
    size (a.invoice p (a.S.mask j)) = a.S.single p j +
      total (select a.S.d p) (fun i => size (a.invoice (put p i) (a.S.mask j))) ∧
    mass (a.invoice p (a.S.mask j)) =
      total (select a.S.d p) (fun i => mass (a.invoice (put p i) (a.S.mask j)) +
        a.step p i * size (a.invoice (put p i) (a.S.mask j))) := by
  have h := a.split_scores p (a.S.mask j)
  constructor
  · have eq {xs ys : List ℤ} (e : xs.Perm ys) : size xs = size ys := congrArg Int.ofNat e.length_eq
    rw [eq h,size_append,size_flat]
    simp only [size_charge]
    unfold MapSet.single
    split <;> simp
  · rw [mass_perm h,mass_append,mass_flat]
    simp only [mass_charge]
    split <;> simp
end Scheme
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
theorem to_total {α : Type} {s : List α} {f : α → ℕ} {g : α → ℤ}
    (h : ∀ j ∈ s, (f j:ℤ) = g j) : (accum s f:ℤ) = total s g := by
  induction s with
  | nil => rfl
  | cons j l ih =>
    rw [accum,total,Int.natCast_add,h j (by simp),ih (fun i h' => h i (by simp [h']))]
namespace Scheme
variable {m n p : ℕ} {a : Scheme m}
theorem receipt (list : a.S.ListOK) (ok : (a.walk n p).ok = true) (j : Axis m) :
    (a.u n p j:ℤ) = size (a.invoice p (a.S.mask j)) ∧
    (a.v n p j:ℤ) = mass (a.invoice p (a.S.mask j)) +
      a.start (a.S.mask j) n * size (a.invoice p (a.S.mask j)) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    let q := a.S.mask j
    have e := (conditions ok).2.2
    have less (i) (h : i ∈ select a.S.d p) : n-1 < n := by
      cases n with
      | zero => rw [halt ok] at h; contradiction
      | succ => omega
    have subcases (i) (h : i ∈ select a.S.d p) :=
      ih (n-1) (less i h) (e i h).1
    obtain ⟨len,price⟩ := a.spread p j
    constructor
    · rw [split_u list ok,Int.natCast_add,len]
      exact congrArg (_+·) (to_total fun i h => (subcases i h).1)
    rw [split_v list ok,Int.natCast_add,Int.natCast_mul,len,price]
    have at0 : (a.S.single p j:ℤ) * a.start p n = a.start q n * (a.S.single p j:ℤ) := by
      unfold MapSet.single
      split
      · next t => simp [q,t]
      simp
    rw [at0,Int.mul_add,← total_mul,← Int.add_assoc,Int.add_comm _ ((a.start q n:ℤ)*_),
      Int.add_assoc,← total_add]
    congr 1
    apply to_total
    intro i hi
    have u := subcases i hi
    have raised : ((a.start q n):ℤ) = a.start q (n-1) + (a.advance:ℤ) := by
      have := less i hi
      have h : n = n-1+1 := by omega
      conv => lhs;rw [h,start,Nat.add_mul,one_mul]
      simp [start,add_assoc]
    rw [Int.natCast_add,Int.natCast_mul,u.2,u.1,Int.toNat_of_nonneg (e i hi).2.1]
    change _ = _ + (a.start q n:ℤ) * _
    rw [raised,inc]
    dsimp only [q]
    ring
end Scheme
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
def fee (s : Scene) (w : Weights) : Tariff :=
  .join (.base (s.discount w) (fun _ => 0)) (.mix s.rateRow w)
def base (s : Scene) : Word :=
  let ids := ideals s.codes
  let allowed := ids.filter fun p => !(s.bans.contains p)
  ids.filter (fun p => !(s.bans.contains p) || allowed.any (fun i => sub i p))
def sheet (s : Scene) (pot : ℕ) : MapSet ((base s).length-1) := ⟨s.codes,base s,pot⟩
namespace MapSet
variable {m : ℕ} (S : MapSet m) (s : Scene)
def plan (w : Weights) : Plan m := ⟨S.d,s.bans,fee s w,S.mask⟩
def lateSum (c : ℕ) : Trace := (S.late c).walk S.d.length 0
def fix (c j : ℕ) (i : Axis m) : ℤ :=
  let p := S.mask i
  let k := s.multiplicity c j
  if k = 0 then 0 else
  if !sub c p then k else
  if !p.testBit (s.codes.length-1) then 0 else
  let g := S.lateSum c
  Scene.ceiling (k*(dotAt i g.value:ℤ)) (dotAt i g.count)
def mark (i : Axis m) : Weights → ℤ
  | [] => 0
  | (n,a)::l =>
    (match a with
    | .late c j => (n:ℤ) * (-S.fix s c j i)
    | _ => 0) + mark i l
def met : Atom → Bool
  | .late c j => s.multiplicity c j == 0 || (S.lateSum c).ok
  | _ => true
def point (w : Weights) (i : Axis m) : ℤ :=
  let f := fee s w
  let t := S.table f 0
  (dotAt i t.value:ℤ) +
    (f.fixed + S.mark s i w - (↑(S.left 0*toll):ℤ)) * (dotAt i t.count:ℤ)
def first (w : Weights) : Batch m :=
  ⟨fun i => dotAt i (S.table (fee s w) 0).count, fun i => (S.point s w i).toNat⟩
def starts (w : Weights) : Bool :=
  (S.table (fee s w) 0).ok && w.all (fun e => S.met s e.2) &&
    (List.finRange (m+1)).all (fun i => decide (0 ≤ S.point s w i) && decide (S.point s w i < scale))
def ready (w : Weights) : Bool :=
  let f := fee s w
  let p := S.mask (Fin.last m)
  decide (m+1 ≤ 128) && (S.ids.length == m+1) && (p == 2^S.d.length-1) && (S.tag p == lift) &&
    (f.rate p == 0) && Plan.keys.all (S.test f)
def check (w : Weights) (hints fuel : ℕ) : Bool :=
  S.ready s w && S.starts s w && (S.program (fee s w) hints).valid fuel (S.first s w).raw
end MapSet
structure Query where
  s : Scene
  w : Weights
  pot : ℕ
  hints : ℕ
  fuel : ℕ
def Query.check (x : Query) : Bool :=
  x.s.valid x.w && (sheet x.s x.pot).check x.s x.w x.hints x.fuel
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {d : Word} {m p k : ℕ}
theorem bit_small (a : p < 2 ^ k) {i : ℕ} (u : p.testBit i = true) : i < k := by
  by_contra e
  have t := a.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt e))
  rw [Nat.testBit_lt_two_pow t] at u
  contradiction
theorem mem_legal (h : p ∈ ideals d) : Legal d p := by
  induction d using rev_ind generalizing p with
  | z =>
    simp [ideals] at h
    subst p
    simp [Legal,PrefixClosed]
  | s d x ih =>
    rw [grow_ideals,List.mem_append] at h
    have len : (d ++ [x]).length = d.length+1 := by simp
    rcases h with old | new
    · obtain ⟨le,t⟩ := ih old
      refine ⟨by rw [len,pow_succ];omega,?_⟩
      intro i _ u j v
      have l := bit_small le u
      rw [List.getElem_append_left l] at v
      exact t i l u j v
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp new
    obtain ⟨a,b⟩ := List.mem_filter.mp hy
    obtain ⟨le,t⟩ := ih a
    have s := included.mp (beq_iff_eq.mp b)
    refine ⟨by rw [len,pow_succ,Nat.or_two_pow_eq_add_of_lt le];omega,?_⟩
    intro i hi u j v
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at u ⊢
    rcases u with f|e
    · have l := bit_small le f
      rw [List.getElem_append_left l] at v
      exact ⟨(t i l f j v).1,.inl (t i l f j v).2⟩
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)] at v
    simp only [Nat.sub_self,List.getElem_cons_zero] at v
    exact ⟨bit_small le (s j v),.inl (s j v)⟩
theorem ordered (d : Word) : (ideals d).Pairwise (· < ·) := by
  induction d using rev_ind with
  | z => simp [ideals]
  | s d x ih =>
    let l := (ideals d).filter fun v => x &&& v == x
    have eq : l.map (fun v => v ||| 2 ^ d.length) = l.map (fun v => v + 2 ^ d.length) :=
      List.map_congr_left fun _ h => Nat.or_two_pow_eq_add_of_lt (mem_legal (List.mem_filter.mp h).1).1
    rw [grow_ideals,eq,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · rw [List.pairwise_map]
      exact (ih.filter _).imp (fun h => Nat.add_lt_add_right h _)
    · intro a ha b hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact lt_of_lt_of_le (mem_legal ha).1 (Nat.le_add_left _ _)
namespace MapSet
variable {S : MapSet m} {s : Scene} {w : Weights}
structure Layout (S : MapSet m) (s : Scene) : Prop where
  codes : S.d = s.codes
  entries : S.ids = base s
theorem sheet_layout (s : Scene) (pot : ℕ) : (sheet s pot).Layout s := ⟨rfl,rfl⟩
namespace Layout
variable (h : S.Layout s)
include h
theorem sorted : S.ids.Pairwise (· < ·) := by
  rw [h.entries]
  exact (ordered s.codes).filter _
theorem layout (len : S.ids.length = m+1) : S.ListOK :=
  ⟨len,h.sorted.imp (fun a => Nat.ne_of_lt a)⟩
theorem belongs (j : Axis m) (f : S.ListOK) : S.mask j ∈ ideals S.d := by
  have e : S.mask j ∈ S.ids := by rw [f.get j];exact List.getElem_mem _
  rw [h.entries] at e
  rw [h.codes]
  exact (List.mem_filter.mp e).1
theorem valid (w : Weights) (f : S.ListOK) (top : S.mask (Fin.last m) = 2^S.d.length-1) :
    (S.plan s w).Valid := by
  refine ⟨top,?_,?_,?_⟩
  · intro j i b
    change (S.mask j).testBit i = true at b
    change (S.mask (Fin.last m)).testBit i = true
    rw [top,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact bit_small (mem_legal (h.belongs j f)).1 b
  · intro i j subij
    have le : S.mask i ≤ S.mask j := by
      have k : S.mask i &&& S.mask j = S.mask i := included.mpr subij
      exact k ▸ (show S.mask i &&& S.mask j ≤ S.mask j from Nat.and_le_right)
    by_contra z
    have t := List.pairwise_iff_getElem.mp h.sorted _ _ (f.lt j) (f.lt i)
      (Nat.lt_of_not_ge z)
    rw [← f.get,← f.get] at t
    omega
  · intro p a c
    change p ∈ ideals S.d at a
    rw [h.codes] at a
    have z : p ∈ S.ids := by
      rw [h.entries]
      refine List.mem_filter.mpr ⟨a,?_⟩
      rw [Bool.or_eq_true]
      have K {v} (b : v ∉ s.bans) : (!s.bans.contains v) = true := by simp [b]
      rcases c with b|⟨j,g⟩
      · exact .inl (K b)
      have t : S.mask j ∈ S.ids := by rw [f.get j];exact List.getElem_mem _
      rw [h.entries] at t
      obtain ⟨u,b⟩ := List.mem_filter.mp t
      right
      apply List.any_eq_true.mpr
      rw [Bool.or_eq_true] at b
      rcases b with r|r
      · exact ⟨_,List.mem_filter.mpr ⟨u,r⟩,(sub_true _ _).mpr g⟩
      obtain ⟨y,jy,v⟩ := List.any_eq_true.mp r
      exact ⟨y,jy,(sub_true _ _).mpr fun i l => g i ((sub_true _ _).mp v i l)⟩
    have b := List.idxOf_lt_length_iff.mpr z
    let j : Axis m := ⟨S.ids.idxOf p,by rw [← f.len];exact b⟩
    exact ⟨j,(f.get j).trans (List.getElem_idxOf b)⟩
end Layout
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
theorem tally {α : Type} {l : List α} {f : α → ℤ} {b : α → Bool}
    (h : ∀ a ∈ l, f a = if b a then 1 else 0) : mass (l.map f) = (l.countP b:ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,mass_cons,List.countP_cons,h a (by simp),ih (fun u g => h u (by simp [g]))]
    cases b a <;> simp [add_comm]
namespace MapSet
variable {m p c j : ℕ} {S : MapSet m} {s : Scene} {u : Word}
theorem score_zero (c : ℕ) (p : ℕ) (h : S.d.length-1 ∉ u) :
    (S.late c).score p u = 0 := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    simp only [List.mem_cons,not_or] at h
    obtain ⟨e,g⟩ := h
    rw [Scheme.score,ih _ g]
    simp [late,Ne.symm e]
def wrong (d : Word) (c p : ℕ) (u : Word) : Bool :=
  !sub c (carry p (u.takeWhile (fun i => i != d.length-1)))
theorem score_late (S : MapSet m) (c : ℕ) (p : ℕ)
    (h : S.d.length-1 ∈ u) (nd : u.Nodup) :
    (S.late c).score p u = if wrong S.d c p u then 1 else 0 := by
  induction u generalizing p with
  | nil => contradiction
  | cons i u ih =>
    obtain ⟨nm,d⟩ := List.nodup_cons.mp nd
    rw [Scheme.score]
    by_cases e : i = S.d.length-1
    · subst i
      rw [score_zero _ _ nm]
      simp only [late,wrong,List.takeWhile_cons,beq_self_eq_true,Bool.true_and,
        bne_self_eq_false,Bool.false_eq_true,ite_false,carry,add_zero]
    · have a := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rw [ih _ a d]
      simp [late,wrong,e,carry]
theorem lateExact (list : S.ListOK) (i : Axis m)
    (last : (S.mask i).testBit (S.d.length-1) = true) (b : (S.lateSum c).ok = true) :
    let l := blocks S.d S.d.length 0 (S.mask i)
    (dotAt i (S.lateSum c).count:ℤ) = l.length ∧
    (dotAt i (S.lateSum c).value:ℤ) = l.countP (wrong S.d c 0) := by
  obtain ⟨q,v⟩ := Scheme.receipt (a:=S.late c) list b i
  constructor
  · rw [Scheme.invoice,size,List.length_map] at q
    exact q
  · apply Eq.trans v
    rw [show (S.late c).start ((S.late c).S.mask i) S.d.length = 0 by simp [late,Scheme.start],
      Nat.cast_zero,zero_mul,add_zero,Scheme.invoice]
    apply tally
    intro w t
    obtain ⟨_,r,h⟩ := mem_blocks.mp t
    apply S.score_late _ _ _ r.1
    have e := (bit_carry 0 w (S.d.length-1)).mp (by rw [h];exact last)
    simpa using e
theorem fixed (lay : S.Layout s) (list : S.ListOK) (i : Axis m)
    (b : S.met s (.late c j) = true) :
    S.fix s c j i = s.correction c j (S.mask i) := by
  simp only [met,Bool.or_eq_true,beq_iff_eq] at b
  simp only [fix,Scene.correction]
  split
  · rfl
  next e =>
    split
    · rfl
    split
    · rfl
    next t =>
      have lt : (S.mask i).testBit (S.d.length-1) = true := by
        rw [lay.codes]
        simpa using t
      obtain ⟨q,v⟩ := lateExact list i lt (b.resolve_left e)
      rw [v,q,lay.codes]
      rfl
theorem marks (lay : S.Layout s) (list : S.ListOK) (i : Axis m)
    {w : Weights} (b : w.all (fun e => S.met s e.2) = true) :
    S.mark s i w = (fee s w).mark (S.mask i) := by
  suffices S.mark s i w = (Tariff.mix s.rateRow w).mark (S.mask i) by
    simpa [fee,Tariff.join,Tariff.base] using this
  induction w with
  | nil => rfl
  | cons term w ih =>
    obtain ⟨n,a⟩ := term
    rw [List.all_cons,Bool.and_eq_true] at b
    simp only [mark,Tariff.mix,Tariff.join,Tariff.mul,ih b.2]
    cases a with
    | late c j =>
      simp only [Scene.rateRow,fixed lay list i (show S.met s (.late c j) = true from b.1)]
    | _ =>
      simp [Scene.rateRow,Tariff.join,Tariff.mul,Scene.voteFee,Tariff.base]
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace MapSet
variable {m p : ℕ} {S : MapSet m} {s : Scene} {f : Tariff} {u : Word} {w : Weights}
def ledger (S : MapSet m) (f : Tariff) (p q : ℕ) :=
  (blocks S.d S.d.length p q).map (f.fees S.d.length p)
theorem scored (f : Tariff) (h : Named S.d.length u) (p : ℕ) :
    (S.costs f).score p u = f.fees S.d.length p u := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    rw [Scheme.score,Tariff.fees,if_pos (h i (by simp)),ih (fun l g => h l (by simp [g]))]
    rfl
theorem sales (list : S.ListOK) (ok : (S.table f p).ok = true) (i : Axis m) :
    let l := S.ledger f p (S.mask i)
    (dotAt i (S.table f p).count:ℤ) = size l ∧
    (dotAt i (S.table f p).value:ℤ) = mass l + (↑(S.tag (S.mask i)+S.left p*toll):ℤ)*size l := by
  have t := Scheme.receipt (a:=S.costs f) list ok i
  have eq : (S.costs f).invoice p ((S.costs f).S.mask i) = S.ledger f p (S.mask i) := by
    exact List.map_congr_left (fun _ h => scored f (mem_blocks.mp h).1 _)
  rw [eq] at t
  exact t
theorem takeFull {n : ℕ} (a : Named n u) :
    u.takeWhile (fun i => decide (i < n)) = u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.takeWhile_cons,if_pos (decide_eq_true (a i (by simp)))]
    rw [ih (fun j h => a j (by simp [h]))]
theorem billed (S : MapSet m) (f : Tariff) (q : ℕ) :
    (blocks S.d S.d.length 0 q).map (f.bill S.d.length) =
      Tercio.charge (f.fixed + f.mark q) (S.ledger f 0 q) := by
  rw [ledger,Tercio.charge,List.map_map]
  apply List.map_congr_left
  intro u h
  obtain ⟨nm,_,eq⟩ := mem_blocks.mp h
  rw [Tariff.bill,takeFull nm,eq,Function.comp_apply]
  omega
theorem begin_count (S : MapSet m) (s : Scene) (w : Weights) (i : Axis m) :
    (S.plan s w).begin.u i = size (S.ledger (fee s w) 0 (S.mask i)) ∧
    (S.plan s w).begin.v i = mass (S.ledger (fee s w) 0 (S.mask i)) +
      ((fee s w).fixed + (fee s w).mark (S.mask i))*size (S.ledger (fee s w) 0 (S.mask i)) := by
  rw [(S.plan s w).begin_exact (d:=S.d) (n:=S.d.length) (List.take_length) rfl]
  simp only [plan,collect,S.billed,size_charge,mass_charge,true_and]
theorem start_valid (lay : S.Layout s) (list : S.ListOK) (b : S.starts s w = true)
    (D : (S.plan s w).table.Potential) (t : D.L = S.L) :
    Matches D (S.first s w) (S.plan s w).begin ∧ (S.first s w).Small := by
  simp only [starts,Bool.and_eq_true] at b
  have h := b.2
  simp only [List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,Bool.and_eq_true] at h
  have cnt (i : Axis m) := (sales list b.1.1 i).1
  refine ⟨⟨fun i => (cnt i).trans (S.begin_count s w i).1.symm,?_⟩,?_⟩
  · intro i
    change ((S.point s w i).toNat:ℤ) = _
    rw [Int.toNat_of_nonneg (h i).1,t,(S.begin_count s w i).1,(S.begin_count s w i).2,
         point]
    simp only [marks lay list i b.1.2,cnt i,(sales list b.1.1 i).2,L,Int.natCast_add]
    ring
  · intro i
    have e := (Scheme.good (a:=S.costs (fee s w)) b.1.1).small i
    change dotAt i (S.table (fee s w) 0).count < 2^20 at e
    change dotAt i (S.table (fee s w) 0).count < scale ∧ (S.point s w i).toNat < scale
    have g := h i
    exact ⟨e.trans_le (by decide +kernel),by omega⟩
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace MapSet
variable {m : ℕ} {S : MapSet m} {f : Tariff} {j : Axis m}
def line (S : MapSet m) (f : Tariff) (j : Axis m) : Batch m :=
  ⟨fun i => dotAt i (S.table f (S.mask j)).count - S.single (S.mask j) i,
   fun i => dotAt i (S.pay f (S.mask j))⟩
structure Paid (S : MapSet m) (f : Tariff) (j : Axis m) : Prop where
  ok : (S.table f (S.mask j)).ok = true
  rate : 0 ≤ f.rate (S.mask j)
  upper : f.rate (S.mask j) ≤ 2^70
  range : rangeOK m 70 (S.pay f (S.mask j)) = true
  equation : S.pay f (S.mask j) + S.rhs f (S.mask j) = S.lhs f (S.mask j)
  last : S.covers j = [] → S.up j = [j] ∧ (S.table f (S.mask j)).count % radix = 1
theorem paid (a : S.test f j = true) : S.Paid f j := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,Bool.not_eq_true'] at a
  refine ⟨a.1.1.1.1.1,a.1.1.1.1.2,a.1.1.1.2,a.1.1.2,a.1.2,fun b => ?_⟩
  exact a.2.resolve_left (by simp [b])
namespace Paid
variable (h : S.Paid f j)
include h
theorem fit : Good m (S.table f (S.mask j)) := Scheme.good (a:=S.costs f) h.ok
theorem limits (i : Axis m) : (S.line f j).u i ≤ 2^20 ∧ (S.line f j).q i ≤ 2^70 :=
  ⟨(Nat.sub_le _ _).trans (h.fit.small i).le,((ranged h.range amt70).2 i).le⟩
theorem equationAt (i : Axis m) :
    let p := S.mask j
    let u := dotAt i (S.table f p).count
    dotAt i (S.pay f p) + (S.tag p + S.left p * toll)*u =
      dotAt i (S.table f p).value + (f.rate p).toNat * u := by
  let p := S.mask j
  let a := S.tag p + S.left p * toll
  let b := (f.rate p).toNat
  have t := (Scheme.conditions (a:=S.costs f) h.ok).2.1
  change a ≤ 2^112 at t
  have v : b ≤ 2^70 := by dsimp [b,p];have := h.upper;omega
  obtain ⟨d,r⟩ := ranged h.range amt70
  have lt (i : Axis m) :
      dotAt i (S.pay f p) + a*dotAt i (S.table f p).count < radix := by
    have := Nat.add_le_add (r i).le (Nat.mul_le_mul t (h.fit.small i).le)
    exact lt_of_le_of_lt this (by decide +kernel)
  have st (i : Axis m) :
      dotAt i (S.table f p).value + b*dotAt i (S.table f p).count < radix := by
    have := Nat.add_le_add (h.fit.fits i).le (Nat.mul_le_mul v (h.fit.small i).le)
    exact lt_of_le_of_lt this (by decide +kernel)
  have e := h.equation
  unfold rhs lhs at e
  rw [h.fit.val,h.fit.cnt,d,mul_pack,mul_pack,pack_add,pack_add] at e
  exact (extract lt e.symm i).symm.trans (extract st rfl i)
theorem due (list : S.ListOK) (i : Axis m) :
    let p := S.mask j
    let l := S.ledger f p (S.mask i)
    ((S.line f j).q i:ℤ) = size l * (f.rate p + S.L i - S.L j) + mass l := by
  have e := congrArg Int.ofNat (h.equationAt i)
  obtain ⟨u,v⟩ := sales list h.ok i
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg h.rate,u] at e
  simp only [Int.natCast_add,Int.natCast_mul] at v
  rw [v] at e
  dsimp only [line,L]
  linarith only [e]
end Paid
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
theorem self_ledger {m : ℕ} (S : MapSet m) (f : Tariff) (p : ℕ) :
    S.ledger f p p = [0] := by
  have t : (blocks S.d S.d.length p p).Perm [[]] := by
    refine same (nodup_blocks _ _ _ _) (by simp) ?_
    intro u
    rw [mem_blocks,List.mem_singleton]
    exact ⟨block_same,fun e => by subst u;simp [Block,WordOK,Named,carry]⟩
  have := List.perm_singleton.mp t
  rw [MapSet.ledger,this]
  rfl
theorem empty_ledger {m : ℕ} (S : MapSet m) (f : Tariff) {p q : ℕ} (h : ¬InMask p q) :
    S.ledger f p q = [] := by
  have a : blocks S.d S.d.length p q = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w b
    apply h
    rw [← (mem_blocks.mp b).2.2]
    exact fun i u => (bit_carry p w i).mpr (.inl u)
  rw [MapSet.ledger,a,List.map_nil]
namespace MapSet
variable {m : ℕ} {S : MapSet m} {s : Scene} {w : Weights} {i j : Axis m}
theorem rate_eq (S : MapSet m) (s : Scene) (w : Weights) (j : Axis m) :
    (S.plan s w).table.rate j = (fee s w).rate (S.mask j) := by
  simp only [Plan.table,Plan.assemble,cache_eq,plan]
theorem entry (S : MapSet m) (s : Scene) (w : Weights) (j i : Axis m) :
    let l := S.ledger (fee s w) (S.mask j) (S.mask i)
    (S.plan s w).table.e j i = size l ∧
    (S.plan s w).table.cost j i = mass l := by
  have t := (S.plan s w).edges_exact (d:=S.d) (n:=S.d.length) List.take_length rfl j i
  exact ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩
structure Ready (S : MapSet m) (s : Scene) (w : Weights) : Prop where
  lay : S.Layout s
  list : S.ListOK
  sizeOK : m+1 ≤ 128
  ok : (S.plan s w).Valid
  zero : S.L (Fin.last m) = 0
  stop : (S.plan s w).table.Terminal
  all : ∀ j, j ≠ Fin.last m → S.Paid (fee s w) j
theorem ready_ok (h : S.Layout s) (b : S.ready s w = true) : S.Ready s w := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at b
  have f := h.layout b.1.1.1.1.2
  refine ⟨h,f,b.1.1.1.1.1,h.valid _ f b.1.1.1.2,?_,⟨rfl,?_⟩,?_⟩
  · rw [L,b.1.1.2,sub_self]
  · rw [rate_eq]
    exact b.1.2
  · intro j ne
    exact paid (b.2 j (List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr ne⟩))
namespace Ready
variable (h : S.Ready s w)
include h
theorem e_rate {j : Axis m} (ne : j ≠ Fin.last m) (i : Axis m) :
    ((S.line (fee s w) j).q i:ℤ) =
      (S.plan s w).table.e j i * ((S.plan s w).table.rate j + S.L i - S.L j)
      + (S.plan s w).table.cost j i := by
  obtain ⟨a,b⟩ := S.entry s w j i
  rw [a,b,rate_eq]
  exact (h.all _ ne).due h.list i
def potential (h : S.Ready s w) : (S.plan s w).table.Potential where
  L := S.L
  top_zero := h.zero
  pos_e := fun j i _ => by rw [(S.entry s w j i).1];exact Int.natCast_nonneg _
  pos_rate := fun _ j _ => by
    by_cases u : j = (S.plan s w).table.top
    · rw [u,h.stop.free]
    rw [rate_eq]
    exact (h.all _ u).rate
  local_bound := fun _ j i _ up => by
    have ne : j ≠ (S.plan s w).table.top := by
      intro v
      rw [v,h.stop.last] at up
      contradiction
    rw [← h.e_rate ne i]
    exact Int.natCast_nonneg _
theorem quantity {j : Axis m} (ne : j ≠ Fin.last m) (i : Axis m) :
    ((S.line (fee s w) j).u i:ℤ) = qty (S.plan s w).table j i := by
  have a := (sales h.list (h.all _ ne).ok i).1
  simp only [qty,line,single]
  by_cases e : i = j
  · subst i
    rw [self_ledger] at a
    simp [size] at a
    simp [a,h.ok.strict]
  have z : S.mask i ≠ S.mask j := fun b => e (h.list.uniq b)
  rw [if_neg z,Nat.sub_zero,a]
  by_cases b : InMask (S.mask j) (S.mask i)
  · exact (S.entry s w j i).1.symm.trans (if_pos ((h.ok.strict j i).mpr ⟨Ne.symm e,b⟩)).symm
  rw [empty_ledger _ _ b,if_neg (fun k => b ((h.ok.strict j i).mp k).2)]
  rfl
theorem payment_exact {j : Axis m} (ne : j ≠ Fin.last m) (i : Axis m) :
    ((S.line (fee s w) j).q i:ℤ) = payment h.potential j i := by
  rw [payment,h.e_rate ne i]
  by_cases e : j = i
  · subst i
    obtain ⟨a,b⟩ := S.entry s w j j
    rw [self_ledger] at a b
    simp [h.ok.strict,a,b]
  rw [if_neg e,zero_add]
  split
  · rfl
  next v =>
    have off : ¬InMask (S.mask j) (S.mask i) := fun c =>
      v ((h.ok.strict j i).mpr ⟨e,c⟩)
    obtain ⟨a,b⟩ := S.entry s w j i
    rw [empty_ledger _ _ off] at a b
    simp [a,b]
theorem kernel : KernelOK h.potential (S.line (fee s w)) :=
  ⟨h.stop,List.nodup_finRange _,List.mem_finRange,fun _ e => h.quantity e,fun _ e => h.payment_exact e⟩
end Ready
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {m t : ℕ} {S : MapSet m} {s : Scene} {w : Weights} {i j : Axis m}
theorem initKeys (m : ℕ) :
    Plan.keys (m:=m) = (List.finRange m).map Fin.castSucc := by
  rw [Plan.keys,List.finRange_succ_last]
  simp
namespace MapSet
theorem rowCount (S : MapSet m) (f : Tariff) (t : ℕ) :
    (S.program f t).rows.length = m := by simp [program,initKeys]
theorem getRow (S : MapSet m) (f : Tariff) (t : ℕ) (u : j ≠ Fin.last m) :
    (S.program f t).atR j.val = S.row f j := by
  have b : j.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun e => u (Fin.ext e))
  have v : j.val < (S.program f t).rows.length := by rw [rowCount];exact b
  rw [Program.atR,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem v,Option.getD_some]
  simp [program,initKeys]
namespace Ready
variable (h : S.Ready s w)
include h
theorem active (j : Axis m) : (S.plan s w).table.active j = S.inc j := by
  funext i
  exact Bool.eq_iff_iff.mpr (by rw [h.ok.enabled,inc,sub_true];rfl)
theorem states (j : Axis m) : (S.plan s w).table.remain j = S.up j := by
  rw [Table.remain,Table.used,h.active,up,Plan.keys,List.filter_filter,List.filter_filter]
  change List.filter (fun i => (i != Fin.last m) && S.inc j i) (List.finRange (m+1)) = _
  apply List.filter_congr
  exact fun _ _ => Bool.and_comm _ _
theorem above (a : (S.plan s w).table.active j i = true)
    (b : i ≠ Fin.last m) : i ∈ S.up j := by
  rw [h.active] at a
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr b⟩,a⟩
theorem diagonal (ne : j ≠ Fin.last m) (i : Axis m) :
    S.single (S.mask j) i ≤ dotAt i (S.table (fee s w) (S.mask j)).count := by
  by_cases e : S.mask i = S.mask j
  · have u := (sales h.list (h.all _ ne).ok i).1
    rw [e,self_ledger] at u
    simp [size] at u
    exact u.symm ▸ S.single_le _ _
  exact (show S.single (S.mask j) i = 0 by simp [single,e]).symm ▸ Nat.zero_le _
theorem mat (ne : j ≠ Fin.last m) :
    (S.row (fee s w) j).mat = (S.line (fee s w) j).raw := by
  let g := h.all j ne
  conv =>
    lhs
    simp only [row]
    rw [g.fit.cnt,h.list.rep,pack_sub (fun i _ => h.diagonal ne i), (ranged g.range amt70).1,
        mul_pack,pack_add]
  rfl
theorem column (t : ℕ) (j : Axis m) :
    Window (S.program (fee s w) t) (S.line (fee s w)) ((S.plan s w).table.remain j) := by
  rw [h.states]
  have ne (i) (b : i ∈ S.up j) : i ≠ Fin.last m :=
    bne_iff_ne.mp (List.mem_filter.mp (List.mem_filter.mp b).1).2
  refine ⟨fun i b => ?_,fun i b => ?_,?_,
    fun i b k => ((h.all _ (ne i b)).limits k).1,fun i b k => ((h.all _ (ne i b)).limits k).2⟩
  · rw [S.getRow _ _ (ne i b)]
    rfl
  · rw [S.getRow _ _ (ne i b),h.mat (ne i b)]
  · apply (List.length_filter_le _ _).trans
    rw [initKeys,List.length_map,List.length_finRange]
    have := h.sizeOK
    omega
theorem tip (ne : j ≠ Fin.last m) (d : S.covers j = []) :
    Tip (S.plan s w).table j := by
  obtain ⟨c,b⟩ := (h.all _ ne).last d
  refine ⟨h.ok.increasing,h.stop,h.kernel.nd,ne,(h.ok.enabled _ _).mpr (InMask.refl _),?_,
    (h.ok.strict j _).mpr ⟨ne,h.ok.bounded j⟩,?_⟩
  · intro i a
    by_cases v : i = Fin.last m
    · exact .inr v
    exact .inl (List.mem_singleton.mp (c ▸ h.above a v : i ∈ [j]))
  · rw [(S.entry s w j _).1,← (sales h.list (h.all _ ne).ok _).1]
    change (dotAt (Fin.last m) (S.table (fee s w) (S.mask j)).count:ℤ) = 1
    simp [dotAt,offset,b]
end Ready
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
namespace MapSet
variable {m t : ℕ} {S : MapSet m} {s : Scene} {w : Weights}
theorem Ready.script (h : S.Ready s w) (t : ℕ) :
    Script (S.program (fee s w) t) h.potential (S.line (fee s w)) := by
  refine ⟨rfl,rfl,h.ok.increasing,h.kernel,fun j _ => h.column _ j,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j ne
    rw [getRow _ _ _ ne]
    rfl
  · intro j ne
    rw [S.getRow _ _ ne,h.active]
    rfl
  · intro j ne
    rw [S.getRow _ _ ne,h.states]
    rfl
  · intro j ne
    rw [S.getRow _ _ ne]
    intro b c
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp c
    obtain ⟨v,u⟩ := List.mem_filter.mp u
    obtain ⟨a,g⟩ := List.mem_filter.mp v
    rw [Bool.and_eq_true,decide_eq_true_eq] at u
    refine ⟨i,bne_iff_ne.mp (List.mem_filter.mp a).2,u.1,?_,?_⟩
    · rw [h.active];exact g
    rw [h.active]
  · intro j ne
    rw [S.getRow _ _ ne]
    intro b
    exact h.tip ne (List.map_eq_nil_iff.mp b)
  · intro j ne
    rw [S.getRow _ _ ne,← h.payment_exact ne]
    change ((S.pay (fee s w) (S.mask j) % radix):ℤ) =
      (dotAt (Fin.last m) (S.pay (fee s w) (S.mask j)):ℤ)
    rw [dotAt,offset,Fin.val_last,Nat.sub_self,mul_zero,Nat.shiftRight_zero]
    norm_cast
  · intro j ne
    rw [S.getRow _ _ ne,rate_eq]
    exact Int.toNat_of_nonneg (h.all _ ne).rate
  · intro y k u v
    refine catch_above h.ok (fun j => mem_legal (h.lay.belongs j h.list)) ?_ u v
    intro i a g
    rw [h.states]
    exact h.above a g
theorem winning {fuel : ℕ} (h : S.Layout s) (b : S.check s w t fuel = true) :
    (S.plan s w).Valid ∧ (S.plan s w).table.Terminal ∧
      Wins (S.plan s w).table (S.plan s w).begin 1 := by
  simp only [check,Bool.and_eq_true] at b
  have a := ready_ok h b.1.1
  obtain ⟨f,g⟩ := start_valid h a.list b.1.2 a.potential rfl
  exact ⟨a.ok,a.stop,Bulk.sound a.ok (a.script t) (S.rowCount _ t) f g b.2⟩
end MapSet
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
variable {m : ℕ} (P : Plan m) (a : P.Valid) (e : P.table.Terminal) (good : Wins P.table P.begin 1)
include a e good
theorem margin {d : Word}
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    ((outers d P.codes.length).length : Int) ≤
      total (orders d) (P.fee.bill P.codes.length) := by
  have r : P.codes.length ≤ d.length := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  let B := a.model t r h
  apply B.one_each P.fee (a.agrees t r h)
  intro o exterior
  obtain ⟨ps,tail,encoded,ss,last⟩ := B.tracked (a.stocks t r h) v exterior.has
  have asc : ps.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) :=
    (List.pairwise_append.mp (B.growing encoded)).1
  have sorted : ps.Pairwise P.table.increasing := by
    suffices core : ∀ l : List (State m), l ⊆ Plan.keys →
        l.Pairwise (fun i j => InMask (P.mask i) (P.mask j)) →
        l.Pairwise P.table.increasing from core _ ss asc
    intro l
    induction l with
    | nil => intros;exact .nil
    | cons k ks ih =>
      intro p b
      obtain ⟨rel,dn⟩ := List.pairwise_cons.mp b
      refine List.pairwise_cons.mpr ⟨?_,ih (fun {_} g => p (by simp [g])) dn⟩
      intro i mi
      exact ⟨(a.enabled k i).mpr (rel i mi),
        bne_iff_ne.mp (List.mem_filter.mp (p (by simp [mi]))).2⟩
  have done : ∀ k ∈ tail, ∀ j, P.table.active k j = true → j = P.table.top := by
    intro k b j c
    have upper := (a.enabled _ _).mp c
    have eq : P.mask k = P.mask (Fin.last m) := last _ b
    rw [eq] at upper
    exact a.unique j _ (InMask.antisymm (a.bounded j) upper)
  have init : collect (B.beginScores P.fee) = P.begin := (P.begin_exact h rfl).symm
  refine ⟨_,encoded,?_⟩
  rw [e.suffix ps tail done,init]
  exact good ps sorted
theorem positive {d : Word}
    (t : Topological d) (h : d.take P.codes.length = P.codes)
    (v : Absent P.ban (d.drop P.codes.length)) :
    0 < total (orders d) (P.fee.bill P.codes.length) := by
  have val := margin P a e good t h v
  have b := List.length_pos_iff.mpr (outers_nonempty t P.codes.length)
  omega
omit a e good
def Excluded (s : Scene) : Prop := ∀ {d : Word}, Topological d → s.fits d → Estimates d → False
theorem reject (s : Scene) (w : Weights) (pass : s.valid w = true)
    (gain : ∀ {d : Word}, Topological d → s.fits d →
      0 < total (orders (s.ambient d)) ((fee s w).bill s.codes.length)) : Excluded s := by
  intro d t h u
  have above := gain t h
  unfold fee at above
  simp only [Scene.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  let l := orders (s.ambient d)
  have low := s.sum_due w l
    (fun v b => u s pass.1.1 pass.1.2 h v.2 (pass.2 v b))
  have rounded : 10000 * s.discount w ≤ -s.due w := by unfold Scene.discount; omega
  have smaller := Int.mul_le_mul_of_nonneg_right rounded (Int.natCast_nonneg l.length)
  rw [Int.mul_assoc,Int.neg_mul] at smaller
  have split (f g : Tariff) :
      total l ((Tariff.join f g).bill s.codes.length) =
      total l (f.bill s.codes.length) + total l (g.bill s.codes.length) := by
    rw [← total_add]
    exact total_congr _ (Tariff.join_bill f g _)
  rw [split,constant_bill] at above
  omega
theorem Query.proved {q : Query} (h : q.check = true) : Excluded q.s := by
  rw [check,Bool.and_eq_true] at h
  obtain ⟨pv,stop,win⟩ := MapSet.winning (MapSet.sheet_layout q.s q.pot) h.2
  apply reject q.s q.w h.1
  intro d t f
  exact positive _ pv stop win (q.s.order t) (q.s.first f) (q.s.absent f)
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
def Vetted (l : List Scene) : Prop := ∀ s ∈ l, Excluded s
namespace Vetted
variable {l r : List Scene} {s : Scene}
theorem nil : Vetted [] := fun _ h => by contradiction
theorem single (h : Excluded s) : Vetted [s] :=
  fun _ e => (List.mem_singleton.mp e).symm ▸ h
theorem cons (h : Excluded s) (t : Vetted l) : Vetted (s::l) := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  exact t _ e
theorem join (a : Vetted l) (b : Vetted r) : Vetted (l ++ r) :=
  by
    intro s u
    rcases List.mem_append.mp u with v|v
    · exact a s v
    exact b s v
theorem sub (from_ count : ℕ) (h : Vetted l) : Vetted ((l.drop from_).take count) :=
  fun s e => h s (List.mem_of_mem_drop (List.mem_of_mem_take e))
theorem all {xs : List Query} (h : xs.all Query.check = true) : Vetted (xs.map Query.s) := by
  intro s e
  obtain ⟨q,b,rfl⟩ := List.mem_map.mp e
  exact Query.proved (List.all_eq_true.mp h q b)
end Vetted
open Cover
abbrev Branch := Cover.Plan
noncomputable def roster : Branch → List Scene :=
  Cover.Plan.rec (motive_1:=fun _ => List Scene) (motive_2:=fun _ => List Scene)
    [] (fun n rs => rs.map (fun r => ⟨n.d,r⟩)) (fun _ x => x) [] (fun _ _ x y => x ++ y)
theorem split_list (cs : List Branch) : roster (.split cs) = cs.flatMap roster := by
  induction cs with
  | nil => rfl
  | cons i l ih =>
    change roster i ++ roster (.split l) = _
    rw [ih,List.flatMap_cons]
theorem listed {n : Node} {r : Request} {p : Branch}
    (b : Found n r p) : (⟨n.d,r⟩:Scene) ∈ roster p := by
  induction b with
  | here m => exact List.mem_map.mpr ⟨r,m,rfl⟩
  | child e _ ih =>
    rw [split_list]
    exact List.mem_flatMap.mpr ⟨_,e,ih⟩
def Routed (h : ℕ) (k : Kind) (n : Node) : Prop :=
  ∃ p : Branch, verify h k n p = true ∧ Vetted (roster p)
def Siblings (h : ℕ) (k : Kind) (ns : List Node) : Prop :=
  ∀ n ∈ ns, Routed h k n
variable {h : ℕ} {k : Kind} {n : Node} {ns : List Node} {p : Branch}
theorem route (v : verify h k n p = true) (b : Vetted (roster p)) : Routed h k n := ⟨p,v,b⟩
theorem siblings_nil : Siblings h k [] := fun _ e => by contradiction
theorem siblings_cons (a : Routed h k n) (b : Siblings h k ns) : Siblings h k (n :: ns) := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact a
  exact b u e
theorem merge (a : Siblings h k ns) :
    ∃ cs : List Branch, ns.length = cs.length ∧
      (ns.zip cs).all (fun (v,c) => verify h k v c) = true ∧ Vetted (cs.flatMap roster) := by
  induction ns with
  | nil => exact ⟨[],rfl,rfl,Vetted.nil⟩
  | cons i l ih =>
    obtain ⟨p,t,e⟩ := a i (by simp)
    obtain ⟨cs,len,b,x⟩ := ih (fun n y => a n (by simp [y]))
    refine ⟨p::cs,by simp [len],?_,?_⟩
    · simp [t,b]
    rw [List.flatMap_cons]
    exact e.join x
theorem branch (e : following k n = ns) (a : Siblings h k ns) : Routed (h+1) k n := by
  obtain ⟨cs,r,v,b⟩ := merge a
  exact ⟨.split cs,by rw [verify,e,Bool.and_eq_true];exact ⟨beq_iff_eq.mpr r,v⟩,
    by rw [split_list];exact b⟩
def Exhausted : Prop := ∀ {d : Word}, Topological d → 13 ≤ d.length →
    Crosses d 1 → UniqueChild d → Estimates d → False
theorem all_cases (x : Routed 12 .minima (Cover.root .minima))
    (y : Routed 10 .one (Cover.root .one))
    (z : Routed 10 .many (Cover.root .many)) : Exhausted := by
  obtain ⟨m,tm,a⟩ := x
  obtain ⟨o,to1,b⟩ := y
  obtain ⟨v,tv,c⟩ := z
  intro d t long cr special u
  have elim (k : Kind) (p : Branch) (w : Vetted (roster p)) (q : Applies k p d) : False := by
    obtain ⟨n,r,us,f,eq,nonempty,_,fits⟩ := q
    exact w _ (listed f) t ⟨us,eq,nonempty,fits⟩ u
  rcases combine (root_sound tm) (root_sound to1) (root_sound tv) _ t (after_one t cr)
      long special with h|h|h
  · exact elim _ _ a h
  · exact elim _ _ b h
  · exact elim _ _ c h
end Bulk
end

section
namespace Bulk
open Cover Tercio Insert Insert.Census
structure Stop where
  start : ℕ
  finish : ℕ
  ks : List ℕ
  value : ℕ
  cap : ℕ
namespace Stop
def jump (l : List Stop) (ks : List ℕ) (x c t : ℕ) : ℕ :=
  match l with
  | [] => 0
  | a::r =>
    if a.start == t then
      if a.ks == ks && a.value == x && a.cap == c then a.finish else 0
    else jump r ks x c t
def run (p : Program) (l : List Stop) (flags : ℕ) : ℕ → Again
  | 0 => fun _ _ _ _ => 0
  | h+1 => fun ks x cap t =>
    if ((flags >>> t) % 2) == 1 then jump l ks x cap t else
    let goal := field x * lift + cap
    if p.overflow x || decide (credit x < goal) then 0
    else
      let m := p.bad x
      if m == 0 then t
      else p.visit (run p l flags h) x cap m (credit x - goal) ks t
def valid (p : Program) (l : List Stop) (flags fuel : ℕ) (b : Stop) : Bool :=
  0 < run p l flags fuel b.ks b.value b.cap b.start
def Claim (p : Program) (b : Stop) : Prop :=
  ∀ {m : ℕ} {A : Table.System (m+1)} {D : A.Potential} {a : Matrix m},
    Script p D a → ∀ {s z x c},
      Family A s → Matches D z x → z.Small → (D.Safe x A.top → Catches D x s) →
      b.ks = s.map Fin.val → b.value = z.raw → b.cap = c → Wins A x c
def Holds (p : Program) (l : List Stop) : Prop := ∀ b ∈ l, Claim p b
variable {l : List Stop} {p : Program} {flags fuel : ℕ} {b : Stop}
theorem nil (p : Program) : Holds p [] := fun _ h => by contradiction
theorem cons (h : Claim p b) (t : Holds p l) : Holds p (b::l) := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  exact t u e
theorem hit {ks : List ℕ} {x c t : ℕ} (a : 0 < jump l ks x c t) :
    ∃ b ∈ l, b.ks = ks ∧ b.value = x ∧ b.cap = c := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [jump] at a
    split at a
    · split at a
      next h =>
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        exact ⟨i,by simp,h.1.1,h.1.2,h.2⟩
      omega
    obtain ⟨v,q,w⟩ := ih a
    exact ⟨v,by simp [q],w⟩
theorem verify {m : ℕ} {A : Table.System (m+1)} {D : A.Potential} {a : Matrix m}
    (h : Script p D a) (g : Holds p l) (fuel : ℕ) : ValidAt (run p l flags fuel) D := by
  induction fuel with
  | zero =>
    intro s z x c t _ _ _ _ b
    simp only [run,lt_self_iff_false] at b
  | succ n ih =>
    intro s z x c t family match0 small catches b
    rw [run] at b
    dsimp only at b
    split at b
    · obtain ⟨v,u,d,e,f⟩ := hit b
      exact g v u h family match0 small catches d e f
    split at b
    · omega
    next test =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Bool.not_eq_true,not_lt] at test
      have tight := small.tighten h.flat test.1
      have target := (match0.budget h.top small test.2).1
      have good : D.Safe x A.top := by
        refine ⟨match0.nonnegative _,?_⟩
        rw [D.top_zero,zero_mul,add_zero]
        exact (Int.natCast_nonneg c).trans target
      refine reduce h.inc target ?_ (catches good)
      intro k u
      split at b
      · next a =>
        have clean := clear_bad tight h.flat (beq_iff_eq.mp a)
        exact .inl (fun j _ => match0.safe (clean j))
      · have g := seen b k.val (List.mem_map.mpr ⟨k,u,rfl⟩)
        exact h.justified ih family match0 tight u test.2 g
theorem prove (g : Holds p l) (e : valid p l flags fuel b = true) : Claim p b := by
  intro m A D a h s z x c family match0 small catches ks val cap
  rw [valid,decide_eq_true_eq,ks,val,cap] at e
  exact verify h g fuel family match0 small catches e
theorem main {m : ℕ} {P : Plan m} {D : P.table.Potential} {a : Matrix m} {z : Batch m}
    (pv : P.Valid) (h : Script p D a) (n : p.rows.length = m)
    (q : Matches D z P.begin) (u : z.Small)
    (f : Claim p ⟨1,0,List.range p.rows.length,z.raw,1⟩) : Wins P.table P.begin 1 := by
  let ks := Plan.keys (m:=m)
  have has : ∀ k, k ≠ P.table.top → k ∈ ks := fun j b =>
    List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr b⟩
  have fam : Family P.table ks := ⟨fun _ w => bne_iff_ne.mp (List.mem_filter.mp w).2,
    fun _ _ i b _ => has i b⟩
  have shape : ks.map Fin.val = List.range m := by
    change ((List.finRange (m+1)).filter (· != Fin.last m)).map Fin.val = _
    rw [List.finRange_succ_last]
    simp
    rw [List.filter_eq_self.mpr]
    · apply List.ext_getElem
      · simp
      · intro i h0 h1
        simp
    intro i ui
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ui
    apply bne_iff_ne.mpr
    intro w
    have e := congrArg Fin.val w
    simp at e
    omega
  exact f h fam q u (catch_all pv has) (by simp [n,shape]) rfl rfl
end Stop
namespace Query
variable (q : Query)
def machine : Program := (sheet q.s q.pot).program (fee q.s q.w) q.hints
def root : Stop :=
  ⟨1,0,List.range q.machine.rows.length,((sheet q.s q.pot).first q.s q.w).raw,1⟩
def ready : Bool :=
  let S := sheet q.s q.pot
  q.s.valid q.w && S.ready q.s q.w && S.starts q.s q.w
theorem done {q : Query} (h : q.ready = true) (cert : Stop.Claim q.machine q.root) : Excluded q.s := by
  simp only [ready,Bool.and_eq_true] at h
  have lay := MapSet.sheet_layout q.s q.pot
  have a := MapSet.ready_ok lay h.1.2
  obtain ⟨f,g⟩ := MapSet.start_valid lay a.list h.2 a.potential rfl
  have win := Stop.main a.ok (a.script q.hints) (MapSet.rowCount _ _ _) f g cert
  apply reject q.s q.w h.1.1
  intro d t y
  exact positive _ a.ok a.stop win (q.s.order t) (q.s.first y) (q.s.absent y)
end Query
end Bulk
end
namespace Parts
open Cover Insert Insert.Census Bulk

def earlier : List ℕ → List ℕ → Bool
  | a::u,b::v => if a = b then earlier u v else decide (a < b)
  | _,_ => false

theorem earlier_sound {a b : List ℕ} (e : earlier a b = true) (u v : List ℕ) :
    a ++ u < b ++ v := by
  induction a generalizing b with
  | nil => cases b <;> contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      rw [List.cons_append,List.cons_append,List.cons_lt_cons_iff]
      by_cases h : x = y
      · exact Or.inr ⟨h,ih (by simpa [earlier,h] using e)⟩
      · exact Or.inl (by simpa [earlier,h] using e)

def Window (l r d : List ℕ) : Prop := (l = [] ∨ l ≤ d) ∧ (r = [] ∨ d < r)

def check (l r : List ℕ) : Nat → Kind → Node → Cover.Plan → Bool
  | 0, _, _, _ => false
  | _+1, t, n, .reserve => earlier n.d l || earlier r n.d ||
      decide (t = .minima ∧ n = ⟨[0,0,1],false⟩)
  | _+1, t, n, .leaf v rs => decide (n = v) && Cover.ready t n rs
  | h+1, t, n, .split cs =>
    let ns := following t n
    (ns.length == cs.length) &&
      (ns.zip cs).all (fun (v,c) => check l r h t v c)

variable {l r : List ℕ} {h : ℕ} {t : Kind} {n : Node} {p : Cover.Plan} {us : List ℕ}

theorem sound (ok : check l r h t n p = true)
    (v : Valid n.d us) (m : Meaning t n us) (len : h ≤ us.length)
    (win : Window l r (n.d ++ us)) : Cover.Hit t p (n.d ++ us) := by
  induction h generalizing n p us with
  | zero => contradiction
  | succ h ih =>
    cases p with
    | reserve =>
      simp only [check,Bool.or_eq_true,decide_eq_true_eq] at ok
      rcases ok with (a|b)|⟨rfl,rfl⟩
      · have z := earlier_sound a us []
        rw [List.append_nil] at z
        rcases win.1 with e|e
        · subst l
          cases n.d <;> simp [earlier] at a
        exact False.elim ((not_lt.mpr e) z)
      · have z := earlier_sound b [] us
        rw [List.append_nil] at z
        rcases win.2 with e|e
        · subst r
          contradiction
        exact False.elim (lt_asymm z e)
      · exact .inl ⟨rfl,us,rfl,by simpa [Meaning] using m⟩
    | leaf a rows =>
      exact verify_sound (h:=h+1) (p:=.leaf a rows) ok v m len
    | split cs =>
      cases us with
      | nil => simp at len
      | cons u us =>
        cases v with
        | cons step rest =>
          obtain ⟨b,hb,mb⟩ := follow m step
          simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
          obtain ⟨c,hc,hpair⟩ := zip_left ok.1 hb
          have vc : check l r h t ⟨n.d ++ [u],b⟩ c = true :=
            List.all_eq_true.mp ok.2 _ hpair
          have res := ih vc rest mb (by simpa using len) (by simpa using win)
          change Cover.Hit t c ((n.d ++ [u]) ++ us) at res
          rw [List.append_assoc,List.singleton_append] at res
          rcases res with a|⟨w,z,ts,hz,e,nz,pz,fz⟩
          · exact .inl a
          · exact .inr ⟨w,z,ts,.child hc hz,e,nz,pz,fz⟩

def Route (l r : List ℕ) (h : ℕ) (t : Kind) :=
  ∃ p, check l r h t (Cover.root t) p = true ∧ Vetted (roster p)

theorem Route.obstruct (a : Route l r h t) (legal : Topological ((Cover.root t).d ++ us))
    (m : Meaning t (Cover.root t) us) (len : h ≤ us.length)
    (win : Window l r ((Cover.root t).d ++ us))
    (u : Insert.Census.Estimates ((Cover.root t).d ++ us)) :
    Reserved t ((Cover.root t).d ++ us) := by
  obtain ⟨p,hp,v⟩ := a
  rcases sound hp legal.valid m len win with yes|⟨n,q,tail,b,e,ne,_,fits⟩
  · exact yes
  exact (v _ (listed b) legal ⟨tail,e,ne,fits⟩ u).elim

theorem clear (x : Route l r 12 .minima) (y : Route l r 10 .one)
    (z : Route l r 10 .many) {d : List ℕ} (s : Topological d)
    (lg : 13 ≤ d.length) (cr : Crosses d 1) (un : UniqueChild d)
    (u : Insert.Census.Estimates d) (win : Window l r d) : False := by
  have : Reserved .minima d := by
    have a := after_one s cr
    cases d with
    | nil => simp at lg
    | cons i us =>
      have b := s.earlier 0 (by simp)
      simp at b
      have : i = 0 := by omega
      subst i
      exact x.obstruct (us:=us) s (by simpa [Meaning,Cover.root] using a)
        (by simpa using lg) win u
  obtain ⟨_,tail,e,h0⟩ := this
  subst d
  have k : 10 ≤ tail.length := by simp at lg; omega
  by_cases b : 1 ∈ tail
  · have q : Meaning .many (Cover.root .many) tail := by simp [Meaning,Cover.root,Many,b,h0]
    have v := (z.obstruct s q k win u).1
    contradiction
  obtain ⟨h2,h3,h5⟩ := un tail rfl h0 b
  have q : Meaning .one (Cover.root .one) tail := by simp [Meaning,Cover.root,b,h0,h2,h3,h5]
  have v := (y.obstruct s q k win u).1
  contradiction
end Parts

open Bulk Cover
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,23],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,3,5,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,63],true⟩ [⟨[],[0]⟩],.reserve,.reserve],.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,3,5,15,15,0,0,0,0,0,0] [0,0,1,3,5,15,31,63,191,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15],⟨[],[0]⟩⟩,[(10432,.height 7),(73482,.vote 1 2),(6306,.vote 6 7),(164,.both 5 6),(6019,.nested 6 7),(3598,.slope 5 6)],0x1000000089c3477a1000000064747f7a100000006471bd301000000051ca59301000000051d824a2100000003f2b3c0e100000003f2032e6100000002f34a9f2100000004233b1d81000000036466938100000002d0f771010000000249956fa100000000fc838e01000000008525a00100000000d7f0550100000000d7f3fe81000000000000000,0x814040000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,21],⟨[],[0]⟩⟩,[(8036,.height 7),(57455,.vote 1 2),(30357,.vote 4 5),(134,.vote 5 6),(4018,.slope 6 7)],0x100000006bc56aa0100000004f083d20100000004f083d201000000040a9a6601000000040a9a66010000000324b0fa01000000023ec78e010000000158de22010000000158de220100000000e5e96c010000000072f4b6010000000158de220100000000e5e96c0100000001cbd2d8010000000158de220100000000e5e96c01000000000000000,0x21200000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23],⟨[],[0]⟩⟩,[(9082,.height 7),(55810,.vote 1 2),(30566,.vote 4 5),(4541,.slope 6 7)],0x1000000079cc9290100000005951c0d0100000005951c0d010000000491457f010000000491457f01000000038d6ef10100000002899863010000000185c1d5010000000207ad1c010000000103d68e010000000081eb47010000000185c1d5010000000103d68e010000000185c1d5010000000103d68e01000000000000000,0x890000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,0],⟨[],[0]⟩⟩,[(50887,.height 8),(5344,.nested 6 8),(43770,.nested 7 8)],0x100000033b3647f810000002ca4368f010000002ca4368f010000002595089e810000002595089e810000001e85daae010000001e85daae010000001776acbd810000001e85daae010000001776acbd8100000010677ecd010000001355a427810000000d0593ff01000000024922ec01000000006573ae0100000031856842810000002aa8f429010000002aa8f4290100000023cc800f8100000023cc800f810000001cf00bf6010000001cf00bf601000000161397dc810000001cf00bf601000000161397dc810000000f3723c301000000125802f4810000000c3aaca301000000017e3b9001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,0],⟨[0],[]⟩⟩,[(47156,.height 7),(8290,.gap 5 6),(44553,.nested 6 7)],0x10000002a1b1e58810000002a1b1e588100000023974e81c100000023974e81c10000001d137eab010000001d137eab01000000168faed4410000001d137eab01000000168faed441000000100bdefd810000001158d814410000000bc236038100000003043f50010000000094f1e2010000002d6bbbd441000000273264ee81000000273264ee8100000020f90e08c100000020f90e08c10000001abfb723010000001abfb723010000001486603d410000001abfb723010000001486603d410000000e4d0957810000000fe47b5f410000000a98523f8100000001da5b8c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,31,1],⟨[],[0]⟩⟩,[(47440,.height 8),(7624,.wait 6 7 6),(44935,.nested 7 8)],0x10000002e146c31d10000002a728cdc0100000027f328f00100000023e74a714100000023e07884410000001d553619810000001d5f70fd0100000016e53b62c10000001d4afb360100000016bc4fd4c100000010421a3a8100000011acf8f1c10000000bf86d688100000002fbd7ea01000000008f56560100000027a5dd2e01000000216245ee41000000215b7401410000001b17dcc1810000001b2217a50100000014ef8d35c10000001b0da1de0100000014c6a1a7c10000000e941738810000001046a11ac10000000ad9c0bc8100000001dd2b3e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,2],⟨[],[0]⟩⟩,[(47050,.height 8),(8329,.gap 6 7),(44622,.nested 7 8)],0x10000002c9a6a038100000026a6fdad0100000029fa1689010000002378d0b88100000020901af8010000001cf78ae8010000001cf78ae80100000016764517810000001a7938430100000016764517810000000ff4ff47010000001143dd98810000000bb0e3330100000002f273a601000000008aee680100000027436e810100000021079fe4810000001acbd148010000001acbd14801000000149002ab81000000149002ab810000000e54340f010000000fe88994810000000a9b06630100000001dc96d601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,3],⟨[],[0]⟩⟩,[(47429,.height 8),(9662,.gap 6 7),(42910,.nested 7 8)],0x10000002d543e712100000027c315f281000000288fb251810000002475a8810100000021a98534810000001df5c993810000001df5c993810000001775eaa6010000001b8ff476810000001775eaa60100000010f60bb8810000001144e544810000000bd974f10100000003f64ddd810000000102944a010000002021c51e810000001a233056010000001a2330560100000014249b8d8100000014249b8d810000000e2606c5010000000ebe728b8100000009d44c5d010000000228dd3401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5],⟨[],[0]⟩⟩,[(47555,.height 8),(9329,.gap 6 7),(43116,.nested 7 8)],0x10000002ccc1d670100000027c016200100000026f27e4a0100000021a1ef11010000002471827e010000001dec8f84010000001b83c8020100000017679c8a010000001dec8f840100000017679c8a0100000010e2a99001000000116c226f010000000bf217180100000003d8c39c0100000000fe006a0100000020338d1f010000001a2d9a5a010000001427a795010000001a2d9a5a010000001427a795010000000e21b4d0010000000ef121660100000009f61644010000000215cf4601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,7],⟨[],[0]⟩⟩,[(19636,.height 6),(35345,.height 8),(29310,.vote 7 8),(15709,.nested 7 8)],0x1000000347a2b05310000002e608c31410000002e3fc6d191000000281ac1f2910000002860fb2d5100000022ac5280410000002180b2c4010000001bcc09eec1000000223bf5e9e10000001c874d14a100000015f1ec2be1000000118e585e410000000d2ac1d1810000000af8f3cc01000000046394b801000000134fc9fc410000000ea14bc6c10000000f5c8eeca10000000af8f85fe100000006956492410000000463986181000000046394b801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,31,11],⟨[],[0]⟩⟩,[(9433,.height 6),(33235,.height 8),(33751,.vote 7 8),(221,.successor 5),(6014,.both 6 7),(17346,.nested 7 8)],0x10000002928b6fe51000000245d5bfe010000002470600b710000001faba247710000001f893563e10000001ac162d1810000001bac029141000000167e2b7f210000001aa9650d6100000015eaf9f06100000011c1eb55a10000000e34bf4ae10000000aa78ed1c100000008e0f116f1000000038d2d06010000000f3de4fc410000000bd6a46d2100000008e0fac6a10000000553cebbe1000000038d34c5c1000000038d2d72c1000000000000000,0x20,3⟩,
  ⟨⟨[0,0,1,3,5,15,31,15],⟨[],[0]⟩⟩,[(34945,.height 8),(323,.vote 6 7),(30262,.vote 7 8),(475,.successor 5),(12929,.both 6 7),(21066,.nested 7 8)],0x10000002282c067b10000001e993064810000001e9e4d0f110000001ab6843c110000001ab926f42100000016d735bf8100000016d740856100000013aeebc4b10000001678048fb1000000129dd2bdb10000000f90ae0ed10000000c689dbb51000000094e79caa100000007c16d5081000000031a29aa010000000a606ec6b100000007cf45e5d100000004a7359251000000031a2676a1000000031a2dc9a1000000000000000,0x20,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,21],⟨[],[0]⟩⟩,[(15583,.height 6),(28050,.height 8),(17306,.vote 4 5),(14127,.vote 7 8),(12467,.gap 4 5),(12467,.nested 7 8)],0x100000025c1c3ab4100000020f9316f4100000020bdbeedc10000001bdd654ac10000001c8fbccf4100000017af632c4100000014e6051a41000000116a5a8041000000200b7aa321000000196d4634e1000000116a62bda10000000a73054c410000000a730aca8100000008b52a8101000000037baa9a0100000013daa588210000000efa4666e100000008b5383ca1000000037bb59681000000037baa9a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,23],⟨[],[0]⟩⟩,[(14597,.height 6),(26274,.height 8),(14339,.vote 4 5),(7273,.vote 6 7),(14162,.vote 7 8),(11677,.gap 4 5),(11677,.nested 7 8)],0x1000000235dfa3cc10000001ee2ebc0c10000001eab3d9a410000001a19e975410000001ac0f3e8c1000000162f9fc3c1000000139375f5c1000000105036b7c10000001e953509e100000019095137a100000011884e0ae100000009c9b83bc100000009c9b2bd8100000008281e1b0100000003433f3e010000000f3f937da100000009602fefe1000000034334418100000003433f3e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,31],⟨[],[0]⟩⟩,[(17229,.height 8),(43416,.vote 1 2),(12529,.vote 6 7),(10071,.vote 7 8),(6444,.both 6 7),(10311,.nested 7 8)],0x10000001308ddbec10000000f2f03d0c10000000f2f03d0c10000000d4216d9c10000000d4216d9c10000000b5529e2c10000000b5529e2c10000000975c9eb810000000cbc2128c10000000acf3431c10000000947213b810000000580d5fe0100000004a3934c0100000003dd9a0661000000018bd9e40100000004a3938f81000000018bdf8401000000018bd48781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47],⟨[],[0]⟩⟩,[(8142,.height 7),(8142,.height 8),(81503,.vote 1 2),(2212,.vote 7 8)],0x1000000113b953c010000000da62ad6010000000da62ad6010000000bd44742010000000bd44742010000000a0263ae010000000a0263ae010000000830801a0100000009f406ec01000000082223580100000006503fc401000000068f88f00100000004eba6b40100000002bad55e0100000001d1e3940100000002bad55e0100000001d1e39401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63],⟨[],[0]⟩⟩,[(6742,.height 7),(6742,.height 8),(84163,.vote 1 2),(2353,.vote 7 8)],0x10000000e50e9c6010000000b4d5a3e010000000b4d5a3e0100000009cb927a0100000009cb927a010000000849cab6010000000849cab60100000006c802f2010000000849cab60100000006c802f20100000005463b2e0100000005ab36028100000004296e3e810000000242aba6010000000181c7c4010000000181c7c401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,3,5,15,15,0,0,0,0,0,0] [0,0,1,3,5,15,31,63,191,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,3,5,15,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,15],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,15,21,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,21],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,149],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,151],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,21,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,15,15,23],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,31],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,15,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,21],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,23],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,239],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,47,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,15,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,21],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,23],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,191],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,63,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,15,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,21,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,11],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,15],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,31],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,21,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,85],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,47,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,15,21,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,23,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,15],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,31],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,23,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,47,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,15,23,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,31,3],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,31,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,133],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,135],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,143],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,149],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,151],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,5,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,15,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,11],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,15],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,31,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,31,47,95,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,175],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,191],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,255],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,351],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,383],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95,511],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,31,47,127,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,175],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,191],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,255],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,383],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127,511],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]],.leaf ⟨[0,0,1,3,5,15,31,47,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,255],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,31,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,191],false⟩ [⟨[0,1,2],[]⟩],.reserve],.reserve,.reserve],.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,3,5,15,15,0,0,0,0,0,0] [0,0,1,3,5,15,31,63,191,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,3],⟨[0,1,2],[]⟩⟩,[(9980,.height 7),(57408,.vote 0 1),(6000,.vote 5 6),(11890,.vote 6 7),(3107,.both 4 5),(4971,.nested 5 6),(6645,.nested 6 7)],0x100000008a809e801000000080baaf2f10000000751ca861100000007729036b1000000065620821100000005d8342eb10000000543182f710000000479043c6100000003ba31f271000000023c814781000000035ac6f36100000001dd1571b100000001dd1a059100000000bed48a01000000054d4d7b010000000456785e1100000004773e0eb100000003ba389f1100000002a7304c71000000023c869e6100000001dd1e997100000000bed8338100000001dd1c1e5100000000bed6376100000000bed9e0e1000000000000000,0x10040100000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,5],⟨[0,1,2],[]⟩⟩,[(4504,.height 7),(58580,.vote 0 1),(11903,.vote 5 6),(22368,.vote 6 7),(904,.nested 5 6),(1176,.nested 6 7),(565,.slope 4 5)],0x100000003c3ef940100000003d8f6e101000000034fb14701000000033edea30100000002cce2f301000000038823f601000000030f088b01000000029c64660100000001fe3c1e01000000019d3f0401000000010f40eb0100000000ff16bc0100000000ff16bc0100000000be6e000100000000aec3fd810000000084b5638100000000611e0f81000000008e6bf6010000000074878b0100000000611a66010000000050e53a81000000002063040100000000102a2f010000000020545e010000000020545e01000000000000000,0x8820c0e0c1830840fffe000440c0e070381c1830840fffe00011030381c0e07060c200fffc0180e0701e070381c184207fe3e8dfdfebf9fdf88070381c0e07061081fe3fa7f78fea1dfdafe115bbe6220038c030030000090000003fc00a1c07e7c01fbc0e3f742003000d01c5da084000001c6ed001080800000,22⟩,
  ⟨⟨[0,0,1,3,5,15,15,7],⟨[0,1,2],[]⟩⟩,[(5251,.height 7),(65211,.vote 0 1),(574,.vote 3 4),(9085,.vote 5 6),(14177,.vote 6 7),(1949,.nested 5 6),(2534,.nested 6 7),(1218,.slope 4 5)],0x10000000406c31f41000000040fd31181000000038bb77d01000000036777b40100000002f14cd941000000037c6389c1000000031b20db4100000002a38f1d810000000232f128c1000000017ca8bb01000000011978946100000001197894610000000119740081000000009b77ce01000000011dd8450100000000d129884100000000fafd8a4100000000d127b38100000000ae45a5c10000000045b91f010000000022dc8f810000000045b575810000000045b1cc01000000000000000,0x6e40308061080001b642018003390000dc8000,8⟩,
  ⟨⟨[0,0,1,3,5,15,15,11],⟨[0,1,2],[]⟩⟩,[(5752,.height 7),(64247,.vote 0 1),(554,.vote 3 4),(10153,.vote 5 6),(13671,.vote 6 7),(1922,.nested 5 6),(2499,.nested 6 7),(1201,.slope 4 5)],0x1000000048c38c581000000048348de6100000003deb7f66100000004027792e10000000359c6262100000003e17baa41000000035f47254100000002fcb1b801000000027d3415a100000001b90a7e81000000013e9c54c1000000013e9c54c1000000013e932d0100000000ba235e010000000119ea1ae100000000ce4a5d2100000000ce479e0100000000abdbaaa10000000044c3c281000000002263b6010000000044c019010000000044b8c601000000000000000,0x5c88621888001bd44200dc801a9000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,15],⟨[0,1,2],[]⟩⟩,[(5000,.height 7),(63520,.vote 0 1),(276,.vote 3 4),(11523,.vote 5 6),(16896,.vote 6 7),(952,.nested 5 6),(1237,.nested 6 7),(595,.slope 4 5)],0x1000000042d877041000000042d877041000000039e7a5841000000039e7a5841000000031f156e0100000003d869e341000000035a62b44100000002ec03b3010000000236c86f8100000001d0a4f981000000012c6f9f01000000011b69b601000000011b69b60100000000d752120100000000660abde100000000660d7d0100000000550fd161000000002200d581000000001105e90100000000220bd20100000000220bd201000000000000000,0xd6a218831100006da883100a001b6442046801a002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,21,3],⟨[0,1,2],[]⟩⟩,[(6635,.height 8),(56450,.vote 0 1),(8952,.vote 5 6),(9289,.vote 6 7),(12226,.vote 7 8),(71,.successor 4),(1592,.nested 5 6),(2866,.nested 6 8),(1920,.both 7 8)],0x1000000068525ce81000000065927100100000005b1d43f8100000005adc4358100000004e4d1ae0100000005e7135a01000000053fc6fb810000000472cadc01000000031d40630100000002ab46750100000002d142ad0100000002395e8b8100000001c78d7c010000000155a0720100000003250e498100000002b6b1fe0100000002396c7601000000011cb75441000000011cae2c810000000071e026010000000412d4fd810000000378738181000000037463778100000002e4610301000000033f56508100000002ab4a4401000000018eafde010000000155a60301000000017ba23b01000000011cae2c8100000000aadd1d010000000071e0260100000001b0c5cb810000000155a9d2010000000071e5b7010000000071de6401000000000000000,0x1a1c1d0e0f8e0e348100800020c0c00000000000000040c0000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,5],⟨[0,1,2],[]⟩⟩,[(10921,.height 8),(6517,.vote 4 5),(18472,.vote 5 6),(19063,.vote 6 7),(32225,.vote 7 8),(2218,.nested 5 6),(4648,.both 6 7),(5936,.nested 7 8)],0x10000000cd94961010000000cf65462a10000000bbacf10010000000bb98f15010000000ac533de010000000b2706c70100000009ba57af8100000008674c0801000000061b427681000000055aa6f90100000005bc634f41000000046e1e600100000003c0ce838100000002eca6b50100000004f35bbb01000000046e60c30100000003b7581dc1000000022acc19c1000000022adc1141000000011d3e760100000006d57cd9a1000000062896c20100000005c19acb010000000594ce790100000004b6be9c8100000003f25230010000000234e7d9810000000202eb970100000002844e580100000001a502390100000000f7b25c8100000000b229c90100000002cc27550100000002472c5d0100000001dbd4d501000000009e980501000000009ea4cb01000000000000000,0xc001201201000000000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,21,7],⟨[0,1,2],[]⟩⟩,[(4455,.height 8),(60389,.vote 0 1),(8933,.vote 5 6),(10615,.vote 6 7),(9100,.vote 7 8),(195,.successor 4),(1010,.nested 5 6),(2118,.both 6 7),(3186,.both 7 8)],0x10000000445f3257100000004573f434100000003d8e8c3e100000003c05a14a10000000358d993a100000004081339210000000389bdde410000000309afd281000000022a0501a100000001dadd898100000001f2e2bb41000000018ba8322100000001436e16a100000000f448e781000000021d56972100000001c32294c1000000017a96093100000000c5e66d4100000000c5d0f2d10000000056031b41000000022ad93ba100000001d5cb99010000000206afe3a100000001b1a3658100000000fcfa224100000000d8d437c100000000f0d9698100000000b4a06e01000000006c665281000000004842b1010000000109c6782100000000d8db528100000000484ed5c100000000483da701000000000000000,0x180d1e01f074711f8f8c47a3e313e3038811fa4252080000008381f8c1090010400200200000000000000180f8e09048482000000000109000000000000024490000000000000919200000000000000000000,12⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,11],⟨[0,1,2],[]⟩⟩,[(2624,.height 6),(2760,.height 8),(63492,.vote 0 1),(517,.vote 4 5),(12525,.vote 5 6),(9812,.vote 6 7),(5646,.vote 7 8),(52,.successor 4),(1166,.nested 5 6),(1406,.both 7 8)],0x100000004eb5f371100000004ed9ceae100000004521676e100000004550687a100000003c1dbe9c1000000046db2ac2100000003d2310bc10000000341fb52410000000247d7570100000001f46043c1000000021efbe94100000001a0f5c111000000014d98ba4100000000fa2b4e410000000279617851000000020791ba5100000001a10de33100000000d0857cf100000000d07c5531000000005363c4c100000002b413afe1000000024a9af46100000001f46c3f410000000123fa266100000000fa34f5810000000124d09b0100000000d07c5531000000007d1f4e61000000005363c4c100000000fa40f10100000000536d6c010000000053661901000000000000000,0x60781e63c872798790e5f31e1e43871e0b42508003000721e3e43034660038188007001900000000001c878790c051314a4a003004007021025000000000018010020000000000604204a2210000000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,21,15],⟨[0,1,2],[]⟩⟩,[(2170,.height 6),(2709,.height 8),(61436,.vote 0 1),(697,.vote 4 5),(12590,.vote 5 6),(10960,.vote 6 7),(7267,.vote 7 8),(43,.successor 4),(964,.nested 5 6),(1163,.both 7 8)],0x100000004ad9e82f100000004b0b1dd710000000423e00f7100000004216a2d7100000003a0657861000000042395f6110000000396c7f6210000000313512d210000000238407d8100000001e706bf610000000211ec92e10000000195cbd1010000000150e1d1a100000000ffafafa10000000242b0ed6100000001d86021610000000177668c5100000000caf3d1d100000000cae18251000000005d5aa3e100000001fc4d96f1000000019de69da100000000f1833ff100000000cef6d3c100000000f9dca74100000000ac69375100000000677f37f10000000044fa67e100000000cef7660100000000450204010000000044f35e01000000000000000,0x60701c87032f31e432790f024f21863c1689420006000390e0f2181633000e00250001c006200000000000030383c86114cc25928008004001c0840aa00000000000040054242000000000003002055094940000000000000000000,11⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,21],⟨[0,1,2],[3]⟩⟩,[(17925,.vote 5 6),(17517,.vote 6 7),(21415,.vote 7 8),(1111,.successor 1),(4307,.nested 5 6),(9028,.both 6 7),(10999,.nested 7 8),(17699,.late 3 9)],0x10000000fb959fb010000000f188b9a610000000dcedf3c810000000e0e71a6810000000c45dcb30100000010cc0e00e10000000f20b9d2810000000d360f788100000007ed893601000000081a6c5a81000000079d3218c100000006c0a25be100000004c9453f810000000432d8c301000000073246fcc10000000751d19a41000000066290796100000003605adda100000003604c1221000000017f608801000000094f2b58e10000000863876e8100000007388d5881000000039c4ac28100000003023107e1000000013417b301000000047ecc8ce1000000042d347c01000000039c463f8100000001341b5c8100000001340f8681000000000000000,0x20001042000000000000010000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,21],⟨[0,1,2,3],[5]⟩⟩,[(17831,.vote 5 6),(18066,.vote 6 7),(25663,.vote 7 8),(3698,.nested 5 6),(7751,.both 6 7),(9443,.nested 7 8),(17549,.late 5 9)],0x100000010a8def6810000000eb2ca3f810000000da509e7a10000000ce7755eb100000011db6efd110000000f918307210000000d7256e76100000008a5cc44510000000888ff4f21000000081d866bc1000000071cd2a611000000056ca390f100000004a8281de10000000835a37f9100000007527411310000000623b21231000000038e6d6e31000000038e69cbc100000001cfd43c0100000008cc49d111000000076a47f921000000063305f7610000000319829b21000000029540101100000001087fa5e100000004aa4b399100000003cc89349100000003198705c10000000108834f610000000108806701000000000000000,0x209021000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,21],⟨[0,1,2,3,5],[]⟩⟩,[(1794,.height 8),(65427,.vote 0 1),(15688,.vote 3 4),(4524,.vote 4 5),(3731,.vote 5 6),(4084,.vote 6 7),(2087,.vote 7 8),(472,.nested 5 6),(989,.both 6 7),(1204,.nested 7 8)],0x100000002298f2ac100000001f0c6da3100000001c2e7dec100000001c7ebde310000000189e738a10000000151573da100000000c1599db100000000ca649d6100000000d6d34c9100000000a8b4ee6100000000718b9091000000006534912100000000ee43827100000000c907e21100000000a8c197d1000000005460cbe100000000546672010000000021c29401000000011f1efa3100000000f1fb9ea100000000ca4ceda100000000651ce16100000000544e7c610000000021af692100000000986155b1000000007c15aeb100000000653eb2410000000021be0f210000000021c29401000000000000000,0xaa1ff4000000000000000421007fe00004183061081ff80004183061081ff00c1830840f801dac18d304000b800000000d4780000000000000000000000000000000,16⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,21,23],⟨[0,1,2],[]⟩⟩,[(112209,.height 8),(2318885,.vote 0 1),(700523,.vote 3 4),(381188,.vote 4 5),(485154,.vote 5 6),(482212,.vote 6 7),(502434,.vote 7 8),(2732,.nested 5 6),(5726,.both 6 7),(8937,.both 7 8)],0x1000000a0e90e3281000000a108a31de1000000947e4fdae100000087d467ac810000007b69a954e10000007b4895a4210000006eb237e6c10000006215d8f82100000053b0667161000000485ec76d610000003dcbebf1a100000031b5578aa10000003b1ffe7ea10000002f6b1e4ca1000000276c9d5e710000001b50f33ac10000001b0bdf82e100000018c1a84e2100000018c1ac60a1000000173adb8ca100000006295bedf1000000052a6ac5a100000002ae34c78100000002270384b100000000f567336100000002ce72ba21000000024a352b8100000000c36660c100000000c3686a01000000000000000,0x3f7e71be020010001001c0803f155507fc5541fe01c55540ffefa531cc949017d0001003800fe01fc03c0aaaaa0fffe18001ff80000000fc000007bffeb800200001bff18000000100000000000001ff7ff3fc37f2044002000100010601caaaa07ff7a530fd665f699122ff7e4100fc000003fde7c207d8078055407ffe1100000000000ffdffffe5e4888487f7fc01c007fbf9f112218f92005e00c03ef000000003000007ffbfff3ffc34902140040002001caaaa0ffdd2987fd6f986ff5a6f32e6980dffdfe40807fef3c208007ff7f3fc21e0001ffc1010008000fffbfffff964818487feffc01fc00fff7ff9ffc22407fe92ffd24245fe007e01ff7f000000003f800000fffbfffcfffe1bf881080040062aa81ffb4887feb32ffd69bf30bf34c06fff7fc8001ffdf9f840001ffeff3fe100c0808004003fff7ffffe4482121ffbc03fc01fffbfff3ffe112031ffe92122ffc03fc03ff7e00000003fc00001fffdffff3fffc37c5503fc401540ffa910ffea4bffa923f92006fffbfc001ffefe7f000007ffbfcff800000000003fff7ffff9008487f80fc03fff7ffe7ffc2008487f807f01ff000000ff000007fff7fff9fffe1000061a61ffc03ff738003ffb9c0007ffbfc00000001ffefe7f000004000800001ffefe7f000002000400001e000000000000,71⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,21,31],⟨[0,1,2],[]⟩⟩,[(3750,.height 8),(52691,.vote 0 1),(1805,.vote 4 5),(10718,.vote 5 6),(17098,.vote 6 7),(13332,.vote 7 8),(1,.nested 5 6),(228,.both 6 7),(377,.both 7 8)],0x100000004c4a0279100000004ae417c41000000044f40f5d1000000046876653100000003fda92531000000041f61783100000003b2d1f5a1000000034789f86100000002ca6de301000000026bdbe8a100000001f33380c100000001907716e100000001f2f36a81000000019040286100000001b95939d1000000015252b6d100000000ec93b92100000000de7c6da100000000c2bbb3a100000000c29714a1000000003d2da5e1000000002416aac1000000000b369e21000000000b11ff21000000001bf7a881000000000df2ac810000000000124f81000000000000000,0x1f7f0f820e44c6b0e2b8c707a5231480b8007de00180807f7f80c88340146383b18fa000ff7f000f01c03fdff07e01e1f828c7e800ff7f800780e01ff7fe1200fe00fee001fd80180000000c000000000000feff907220d0428c70765631d9017d0007f7f8023c0700ff7fbfd4fc0780ce0d18fd800ff7f800780e01ff7fe13007f007fb8007f60017000007efc090006030040000007fbfeffa9f80e3c14d186987f7800ff7fc003c0700ffbff0003f01f803f007ef000001feffc0900078078078001e0003fdffc024001f007c01f007c000f8001f00010000000,19⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,47],⟨[0,1,2],[3]⟩⟩,[(28847,.vote 0 1),(2844,.vote 4 5),(22730,.vote 5 6),(18116,.vote 6 7),(10455,.vote 7 8),(303,.successor 4),(2783,.both 6 7),(5467,.both 7 8),(8455,.late 3 9)],0x100000009878c2f5100000008e20e0ca1000000088ff76c4100000008ab2c82e100000007c7cba71100000007b4eedd91000000073c518811000000064797732100000004fd239d110000000446ba9881000000030cceb7110000000261df413100000002e54e26d1000000022edfa4010000000379bbc1110000000356969bb100000002b754b6e100000001c8253951000000010bf558f100000000c1f7a1e1000000025640e6810000000200d3b2e1000000010063122100000000aaf0604100000000aaf2f261000000000000000,0x8002122000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,47],⟨[0,1,2,3],[5]⟩⟩,[(42369,.vote 0 1),(1267,.vote 4 5),(18671,.vote 5 6),(15188,.vote 6 7),(8588,.vote 7 8),(248,.successor 4),(2277,.both 6 7),(4474,.both 7 8),(6918,.late 5 9)],0x100000007a585908100000006e3246fa1000000067505df01000000062551d85100000006b894ff7100000005eb8e31410000000523512a210000000414f43b31000000037fafffa1000000027ecf6e5100000001f2f0c781000000025e84fed100000001c93ddae1000000034232466100000002bb20a3610000000238d8c771000000017529c1f100000000db2da921000000009ea9c24100000001e9a2135100000001a3b2b8e100000000d1dc9931000000008bea5661000000008bde0c21000000000000000,0x400212100000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,21,47],⟨[0,1,2,3,5],[]⟩⟩,[(777,.height 6),(777,.height 7),(777,.height 8),(70007,.vote 0 1),(9437,.vote 3 4),(1574,.vote 4 5),(6610,.vote 5 6),(7273,.vote 6 7),(2768,.vote 7 8)],0x10000000286641301000000025836c9010000000215860801000000021586080100000001d2d547010000000190248601000000013738da01000000010ac3040100000000c8124301000000009b9c6d0100000000b1d758010000000085618201000000010ac3040100000000de4d2e0100000000b1d75801000000006f2697010000000042b0c101000000002c75d601000000009b9c6d0100000000856182010000000042b0c101000000002c75d601000000002c75d601000000000000000,0x18000000012000c003080308100400ffe932320800000000000000007f4e000000000108401f9380010000012224011000000112008800000112000000000460000000000000fc002000000,15⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,63],⟨[0,1,2],[3]⟩⟩,[(33871,.vote 0 1),(3679,.vote 4 5),(20751,.vote 5 6),(18484,.vote 6 7),(8762,.vote 7 8),(2492,.both 6 7),(4643,.both 7 8),(7318,.late 3 9)],0x1000000087b9e9e6100000007d6a2e381000000079780275100000007c5eb1dc100000006f9ca008100000006e74634210000000677635831000000059c413ec10000000410cc4c0100000003d106f8e1000000029c9558a1000000022183a6d1000000026393fe8100000001f245c421000000031ff9e13100000002fca26671000000026e0bae310000000197150ef100000000ef5c527100000000ac9780e100000001cb407641000000009916c261000000009912f181000000000000000,0x29090400000000000000000000290908000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,63],⟨[0,1,2,3],[5]⟩⟩,[(49933,.vote 0 1),(15677,.vote 5 6),(14533,.vote 6 7),(6767,.vote 7 8),(2257,.both 6 7),(4205,.both 7 8),(6628,.late 5 9)],0x100000006a9efee8100000005ec4f028100000005866d710100000005336d195100000006a687a0d100000005db5004710000000514d76ae100000003aead3bb10000000374ea2c81000000025d9097f100000001ee191f510000000229ed5e1100000001c34d9301000000033a73f6d100000002b48e9ed100000002336849a10000000170b614f100000000d8cf6c91000000009c548521000000019fec9d21000000008aa488c1000000008aa38ba1000000000000000,0x2448000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,63],⟨[0,1,2,3,5],[]⟩⟩,[(739,.height 6),(739,.height 7),(739,.height 8),(70801,.vote 0 1),(10355,.vote 3 4),(1740,.vote 4 5),(5992,.vote 5 6),(6662,.vote 6 7),(2232,.vote 7 8)],0x1000000027a49ee01000000023adc230100000001fb6e580100000001fb6e580100000001bc008d01000000017c92c2010000000128005e0100000000fdb72c0100000000be4961010000000094002f0100000000a924c801000000007edb960100000000fdb72c0100000000d36dfa0100000000a924c8010000000069b6fd01000000003f6dcb01000000002a493201000000007edb9601000000002a493201000000002a493201000000000000000,0x900060018440c200c01003ffa9c3208000000000034441de9800000001084200fe4c00000000531300020000002300000000008c0000000000000007c00000000,16⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,79],⟨[0,1,2],[]⟩⟩,[(3113,.height 7),(4358,.height 8),(59095,.vote 0 1),(1428,.vote 4 5),(20356,.vote 5 6),(7914,.vote 6 7),(2490,.nested 5 6),(1245,.successor 6)],0x100000007288e858100000007288e85810000000652cf48810000000652cf488100000005b27e06010000000654ed4681000000057f2e098100000004dedcc701000000032192a30100000002c8825801000000041a317cc1000000032187a6810000000251c1f40100000001bd51770100000003335aa38100000002b6abb181000000026f6aba01000000010b30e10100000001bd484f4100000000b2209601000000027a91f38100000001bd484f41000000010b30e10100000000b220960100000000b2194301000000000000000,0x1e0203adaa6000200000000000020000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,95],⟨[0,1,2],[]⟩⟩,[(1773,.height 7),(4705,.height 8),(66485,.vote 0 1),(196,.vote 4 5),(17496,.vote 5 6),(5179,.vote 6 7),(2160,.nested 5 6),(1080,.successor 6),(926,.slope 7 8)],0x100000005a43e900100000005a43e900100000004eae8460100000004eae84601000000045feb380100000004f8fbca01000000043fa5800100000003b4a87201000000027fb9880100000001e5496601000000034d6582410000000274d3010100000001da4ce601000000013fdcc40100000002c67a5301000000025a5c1a01000000021c971d0100000000e7a8330100000001822aa481000000009a70220100000001822aa481000000009a702201000000009a7ec801000000000000000,0x1e30f883ad918000f000000000000007000440000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,21,111],⟨[0,1,2],[]⟩⟩,[(2454,.height 7),(2454,.height 8),(66965,.vote 0 1),(20413,.vote 5 6),(7715,.vote 6 7)],0x100000004a98fc20100000004a98fc201000000041d247e01000000041d247e010000000390b93a0100000004635a200100000003d6eedc01000000034a8398010000000277e2b2010000000231ad100100000002607b7c0100000001d410380100000001d4103801000000015f0c2a0100000001eb776e0100000001a541cc01000000015f0c2a0100000000d2a0e60100000000d2a0e601000000008c6b440100000000d2a0e601000000008c6b4401000000000000000,0xe21e3c3e3e1f1f0fc074d2800000f187c035810001800000000000e21e20d6d530000030004000000000000000000006000000000000000000000,13⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,127],⟨[0,1,2],[]⟩⟩,[(2194,.height 7),(2704,.height 8),(67515,.vote 0 1),(51,.vote 4 5),(20914,.vote 5 6),(6622,.vote 6 7)],0x100000004e05b1a0100000004dfb302c10000000453ee5f010000000454a9238100000003c8871d81000000045278d60100000003c656d001000000033a34ca0100000002ae12c4010000000221f0be01000000026d41040100000001d7f9320100000001ea771501000000015e550f01000000021d88d00100000001d02c20010000000182cf700100000000e816100100000000e8161001000000009ab96001000000007d8aac01000000000000000,0x1c43e3f1f12691800000f10f00d6040006000000000001c43806b6a980000180000000000000080000000004000800000000000000000,11⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,149],⟨[0,1,2],[]⟩⟩,[(21874,.height 8),(21606,.vote 5 6),(22401,.vote 6 7),(3837,.successor 4),(7684,.nested 5 6),(16106,.both 6 7),(6491,.successor 7)],0x10000001400903d01000000151301ce81000000123368d1810000001157dac3810000000faca3ffa100000014005d3d610000001120be75410000000e99f3d841000000093bc9af6100000008290df1c1000000093bbe192100000008047970a100000004f0899d2100000003ddc2494100000010bb7a1d610000000eb99d3e210000000c596684a100000006fb566dd100000006fb47f201000000037038ea0100000009b1a9776100000007e4dd99610000000670e5e6810000000225a5d44100000002259a3e01000000000000000,0x53090000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,151],⟨[0,1,2],[]⟩⟩,[(21837,.height 8),(21669,.vote 5 6),(22482,.vote 6 7),(3818,.successor 4),(7668,.nested 5 6),(16071,.both 6 7),(6455,.successor 7)],0x100000013f70acfc10000001508207ac1000000122a21a5c1000000114fa9e9c10000000fa4c6d87100000013f5f85e910000001117f7efe10000000e929b88e10000000937811f110000000825529c2100000009378c91b10000000801478cf100000004eeb0abb100000003dc7ef56100000012380b20310000000eb42a79310000000c54cffcf100000006f9b91d3100000006f9c76c8100000003702a440100000007e0706a11000000066d48ecc1000000022469d3610000000224754601000000000000000,0x53090000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,159],⟨[0,1,2],[]⟩⟩,[(21592,.height 8),(22224,.vote 5 6),(23453,.vote 6 7),(3544,.successor 4),(7512,.nested 5 6),(15745,.both 6 7),(5930,.successor 7)],0x100000013aeb8544100000014ac34e84100000011dd0f584100000011124548410000000f64c0ac11000000139f6119f100000010d040fa210000000e57f7be210000000918c7c471000000080c09b6e10000000918c3fed100000007ee467e9100000004e61bb0d100000003d96883a100000012ed6de8410000000f6ade2b410000000c3f25521100000006ffe0890100000006ffdbd20100000003802fd401000000064bee074100000002195099a100000002194cd401000000000000000,0x298480000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,191],⟨[0,1,2],[]⟩⟩,[(17376,.height 8),(36033,.vote 5 6),(26335,.vote 6 7),(3624,.successor 4),(10128,.both 6 7),(6504,.successor 7)],0x1000000122dc960010000001330fecc0100000010d82e34010000001008d044010000000e94a9d10100000011fa06cf010000000fa1333a010000000d5dabda0100000009b870370100000008816c4601000000061344840100000004dc3b188100000004dc369d0100000003a52cb2010000000e54cb2c010000000bfbfa940100000009b8763101000000061348008100000003a526b801000000026e19d001000000026e1fca01000000000000000,0x446000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,223],⟨[0,1,2],[]⟩⟩,[(21934,.height 8),(23910,.vote 5 6),(44127,.vote 6 7),(9835,.nested 5 6),(194,.successor 6)],0x1000000160a4255c1000000160a4255c10000001396b8ebc10000001396b8ebc1000000116f14d401000000142369c44100000011afe05a410000000f883c42810000000bf0375b810000000a095eca0100000010597ad9610000000d07cc3bc100000009b7f210010000000749f58c010000000f4770bc410000000cd3e752410000000aac433a81000000052d65c201000000098248932100000004dbf9080100000002bf743a81000000000000000,0x2000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,21,255],⟨[0,1,2],[]⟩⟩,[(17879,.height 8),(34125,.vote 5 6),(47996,.vote 6 7)],0x100000013fb39120100000013fb39120100000011fbb35d0100000011fbb35d010000000ffc2da80100000011fbb35d010000000ffc2da8010000000dfca7f3010000000bfd223e0100000009fd9c890100000009fd9c890100000007fe16d40100000007fe16d40100000005fe911f010000000dfca7f3010000000bfd223e0100000009fd9c890100000005fe911f0100000005fe911f0100000003ff0b6a01000000000000000,0x1008000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,23],⟨[0,1,2],[5]⟩⟩,[(65339,.vote 0 1),(1145,.vote 4 5),(12937,.vote 5 6),(11083,.vote 6 7),(1221,.nested 5 6),(2559,.both 6 7),(5716,.late 5 8)],0x100000004b1061a21000000051eda1881000000047b50dc81000000042374110100000003e5e4ee71000000047d28c77100000003df0121a10000000344339d61000000022051299100000001d6235d2100000001eeae34f1000000015c6cd5d1000000011459433100000000bf684a610000000141141d510000000105fabe41000000005752c8610000000057552d81000000000000000,0x1210182000006410200240012000640000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,23],⟨[0,1,2,5],[]⟩⟩,[(1530,.height 6),(850,.height 7),(76801,.vote 0 1),(12304,.vote 3 4),(1772,.vote 4 5),(3769,.vote 5 6),(2294,.vote 6 7),(680,.nested 5 6)],0x100000002578e5401000000021376b00100000001ebe54b0100000001acaac50100000001a725320100000001630d8e010000000123d3080100000000aa3b1a010000000091e9840100000000c28cb001000000007997ee010000000048f4c2010000000030a32c0100000000b8d274010000000091e984010000000030a32c010000000030a32c01000000000000000,0x90200608183034381d0e0743030fc20,14⟩,
  ⟨⟨[0,0,1,3,5,15,15,31],⟨[0,1,2],[5]⟩⟩,[(72248,.vote 0 1),(9990,.vote 5 6),(5162,.vote 6 7),(1938,.nested 5 6),(4062,.both 6 7),(6600,.late 5 8)],0x100000004892021410000000507f05d01000000044b1c850100000003e5a9220100000003a4aff4e100000004e17e48810000000424aa70810000000386c892c100000001fe39b52100000001cf3cee4100000001e58f890100000001782835b100000000e2614c6100000000a24f20c1000000019fdb3081000000008a9eacc1000000008a9dd701000000000000000,0x48100024100120000488000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,31],⟨[0,1,2,5],[]⟩⟩,[(1587,.height 6),(882,.height 7),(80798,.vote 0 1),(11878,.vote 3 4),(75,.vote 4 5),(3135,.vote 5 6),(939,.vote 6 7),(706,.nested 5 6)],0x100000001d69fbc81000000018ffc3d81000000018ffc3d81000000014e65780100000001b6f3d3810000000170505481000000012eb98f0100000000b09514010000000097591e0100000000aa6ab581000000007e34f5c1000000004bb3e201000000003277ec01000000009751cb01000000003269460100000000327f3f01000000000000000,0x8a088c30c30e30e30c7e00,12⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,3],⟨[0,1,2],[]⟩⟩,[(22542,.height 8),(14906,.vote 4 5),(29547,.vote 7 8),(7334,.both 4 5),(3667,.successor 5),(7334,.both 6 7),(14669,.nested 7 8)],0x10000001592888361000000132c71d74100000012b41a5881000000130e9ed24100000010b7f2ca210000000e03bc89810000000cb98d8f410000000b25493c410000000d32d84f2100000008cc946cc10000000c51aa53e1000000070a1922e100000008cc946cc1000000054790794100000007eb3e524100000004663ec4b100000004663ec4b100000001c27f26010000000cc60cc5610000000ac8de2d810000000b2362a74100000009adf632210000000690d08a4100000005ddcbca4100000007eb5add210000000466568dc10000000628ed4ee100000002a3db43e10000000466568dc100000001c2922d4100000004663faa6100000001c27fddc100000001c27fddc1000000000000000,0x800004000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,5],⟨[0,1,2],[]⟩⟩,[(15170,.height 8),(18194,.vote 4 5),(282,.vote 6 7),(49263,.vote 7 8),(3798,.both 4 5),(1899,.successor 5),(3798,.both 6 7),(7596,.nested 7 8)],0x10000000ea8184f010000000eb79fdd810000000d34652de10000000cf613e9010000000bc8aea0a10000000ad6f487c1000000095b44d2c10000000825e2f681000000093a1995e1000000068ed01c61000000091d65272100000005996a0ba10000000682b5f761000000044c1273c10000000545f8a94100000003415afbb100000003415afbb100000001b16344010000000640af89810000000596267be100000005032190a100000004116777c1000000036e6964c10000000311b92a810000000425efc9e1000000025357f261000000033089b921000000015df1e1a100000002473dcd6100000000e94bebc100000002473dcd6100000000e94bebc100000000e94bebc1000000000000000,0xf0040e07003c00000400000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,7],⟨[0,1,2],[]⟩⟩,[(9574,.height 8),(49396,.vote 0 1),(9086,.vote 4 5),(17928,.vote 7 8),(3115,.both 4 5),(1557,.successor 5),(3115,.both 6 7),(6230,.nested 7 8)],0x100000008d063f7d10000000824b2fbc100000007f196444100000007bedd2f010000000719b5165100000005f3c50be1000000056789636100000004bbd464c1000000059b1eaaf100000003bcc14a71000000053b5d341100000002fd5ccb5100000003bcc14a71000000023e0fc0e1000000035d0b99a100000001de5c115100000001de5c115100000000bf5860010000000494889441000000041c53965100000002c9d41361000000027dcb44c1000000035d158af100000001de645a71000000029da7e411000000011effdb5100000001de645a7100000000bf5f00e100000001de5b32b100000000bf57ade100000000bf57ade1000000000000000,0x404060002600103010000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,11],⟨[0,1,2],[]⟩⟩,[(9280,.height 8),(58823,.vote 0 1),(4843,.vote 4 5),(13467,.vote 7 8),(3019,.both 4 5),(1510,.successor 5),(3019,.both 6 7),(6039,.nested 7 8)],0x100000008098b8b5100000007b984f241000000070664034100000007d87a924100000006e2074ed10000000599d1026100000004e6b013610000000496a6e381000000056eec8d31000000039f4bdf5100000005125c8ed100000002e5eb3291000000039f4bdf51000000022c643a6100000003428396a100000001cf9f11d100000001cf9f11d100000000b97396010000000495f26f4100000003fc38f6d1000000026a4c2181000000034291cb3100000001cfaae85100000002894801d100000001164a3b9100000001cfaae85100000000b97d0e6100000001cf9d2cb100000000b97211e100000000b97211e1000000000000000,0x1003030020c020000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,47,15],⟨[0,1,2],[]⟩⟩,[(7523,.height 8),(68962,.vote 0 1),(1000,.vote 4 5),(11500,.vote 7 8),(2448,.both 4 5),(1224,.successor 5),(2448,.both 6 7),(4895,.nested 7 8)],0x10000000683f48601000000064310ab0100000005b1de4201000000061616e7410000000594542881000000048a4ccf0100000003f91a660100000003b83b82410000000467b07dc100000002efc6f1a100000003f173f24100000002596353c100000002efc6f1a100000001c30cea8100000002a4ad42010000000177eeea810000000177eeea810000000096601801000000033ad3c88100000001f51b3a4100000002a49035c10000000177d6b5a1000000020e1edc4100000000e17317c10000000177d6b5a100000000964cba810000000177ed990100000000965f0a0100000000965f0a01000000000000000,0x60040c008180004000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,21],⟨[0,1,2],[3]⟩⟩,[(47764,.vote 0 1),(11687,.vote 4 5),(1459,.vote 6 7),(23316,.vote 7 8),(493,.successor 1),(229,.successor 5),(2104,.both 6 7),(4134,.both 7 8),(8814,.late 3 9)],0x1000000085112dcc100000007fabd44c10000000760118ca10000000775859c71000000068453d6f100000006b5822541000000060dd01ca1000000053022904100000004add82191000000044ab89d110000000517e759c1000000038ad9d7c100000003277637a100000002bba53e4100000002b867470100000002060601f1000000019a617ce1000000011d2d99c1000000022c9a3fa100000002137f03e100000001c46844610000000181c69cb100000000c1e7d76100000000814a0ac100000000813d9b01000000000000000,0x981cc44e73632cd317599969876659969876659961b99630d8c2c01fff800400470387332b3164c1fd84080001800400808000041f72665b9ce3739cdce6dce5cd61fdc08060000070fafbeee6100c00006004040400400000000266100801000000000000,17⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,21],⟨[0,1,2,3],[5]⟩⟩,[(62260,.vote 0 1),(8768,.vote 4 5),(13079,.vote 7 8),(283,.successor 5),(2600,.both 6 7),(5109,.both 7 8),(7900,.late 5 9)],0x1000000072f3b581100000006437208f100000005bbda46210000000560d452210000000600028f4100000005133ee73100000004340ba8a100000003793a81b1000000035459ecf100000003f41779e100000002b4a13fe10000000239cb3231000000020a2c49610000000222ac994100000001aa1f1fe100000000fa4c031100000000b5307221000000032b40c6c100000002991557c100000002147a5241000000018f60cfa100000000efa82291000000009fcb6521000000009fb54101000000000000000,0x1002008000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,21],⟨[0,1,2,3,5],[]⟩⟩,[(615,.height 6),(615,.height 7),(615,.height 8),(72805,.vote 0 1),(16168,.vote 3 4),(5534,.vote 4 5),(260,.vote 5 6),(3389,.vote 7 8)],0x10000000187d12d01000000016d6c95810000000138a36681000000014fe25401000000011b19250100000000e64ff60100000000c18c570100000000aff3f20100000000d324bc01000000008cc32801000000007b2ac3010000000069925e0100000000754d4c010000000057f9f9010000000034c92f01000000002330ca0100000000c31f2c01000000009fee6201000000007cbd98010000000057f9f9010000000034c92f01000000002330ca01000000002330ca01000000000000000,0x40c93035930849141c452291420f48a45250748a452a0e914941a4a0a007fff08000081d61d612349276649d993664d9283fea00000000000026664fe00001cc8000000000,18⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,23],⟨[0,1,2],[3]⟩⟩,[(49072,.vote 0 1),(12895,.vote 4 5),(17659,.vote 7 8),(358,.successor 5),(3285,.both 6 7),(6454,.both 7 8),(10276,.late 3 9)],0x10000000954af4b8100000008b314a5c10000000835d6fff10000000823f48ed1000000070f1b5ee1000000071f14572100000006a49bb68100000005823024b10000000496267ce1000000045f16da610000000539d55051000000039551f25100000002fa1e8dc100000002b57c896100000002d1b787b1000000022f880c5100000001559ddfe100000000f5d717c100000003482ae36100000002a0aadd7100000001f87d1f01000000012eb836f100000000c9ce59e100000000c9c8f221000000000000000,0x800010000400080400201800802020800008000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,23],⟨[0,1,2,3],[5]⟩⟩,[(55785,.vote 0 1),(12089,.vote 4 5),(14403,.vote 7 8),(316,.successor 5),(2900,.both 6 7),(5697,.both 7 8),(8810,.late 5 9)],0x100000008001a47b100000006fc2703f10000000664f15aa100000005ff7276a1000000069900272100000005a8eca6f100000004b007076100000003dfaea11100000003b689cd510000000468a8f721000000030467cb21000000027b6b26f100000002464b75610000000261be678100000001db4760a100000001172bbed100000000ca1651a100000002e59e89410000000251c4128100000001bd520141000000010b2fff1100000000b21ed22100000000b222c881000000000000000,0x40080800000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,47,23],⟨[0,1,2,3,5],[]⟩⟩,[(724,.height 6),(724,.height 7),(724,.height 8),(75750,.vote 0 1),(14309,.vote 3 4),(5246,.vote 4 5),(36,.vote 6 7),(2489,.vote 7 8)],0x100000001b2fd6c010000000193eb52010000000155c71e010000000183b00c0100000001458bd801000000010767a40100000000e565960100000000d0aeda0100000000f890d00100000000a5b5e0010000000090ff2401000000007c486801000000008a179001000000006791ac01000000003e24340100000000296d780100000000b48cb401000000008b1f3c0100000000691d2e01000000003e24340100000000296d780100000000296d7801000000000000000,0x4008000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,31],⟨[0,1,2],[3]⟩⟩,[(51515,.vote 0 1),(12676,.vote 4 5),(13342,.vote 7 8),(401,.successor 5),(3676,.both 6 7),(7222,.both 7 8),(11169,.late 3 9)],0x10000000a0f8e9161000000095bdddf8100000008d5fcf34100000008c70a7f11000000079ab235d100000007a26a0d01000000070e8c856100000005f1640e0100000004e93a43d100000004b50cda51000000059700180100000003d34d540100000003259a0e2100000002e23cd2c10000000305027bc1000000025a881a110000000161f5e4e100000001003905c100000002f0b8fcc100000002347e4bf10000000152bec5a100000000e1cac74100000000e1cd7581000000000000000,0x800800040404000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,31],⟨[0,1,2,3],[5]⟩⟩,[(56724,.vote 0 1),(12782,.vote 4 5),(10945,.vote 7 8),(348,.successor 5),(3199,.both 6 7),(6284,.both 7 8),(9718,.late 5 9)],0x100000008cc89e87100000007afff0b71000000070d99ef11000000069da105810000000739de94610000000623d5d261000000052bb2e0510000000445f23b1100000004188e541100000004dced71b10000000353fe9fb100000002bcf271a1000000028257ace100000002a09d0c91000000020c4851510000000133f4f7c100000000deec7781000000028eed79d100000001eb3f29510000000126af74f100000000c47ebde100000000c4809661000000000000000,0x4004000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,31],⟨[0,1,2,3,5],[]⟩⟩,[(1057,.height 6),(1057,.height 7),(1057,.height 8),(84363,.vote 0 1),(8615,.vote 3 4),(628,.vote 4 5),(3223,.vote 7 8)],0x1000000022deb2601000000022deb260100000001d3320d0100000002347fb80100000001d9c69f01000000017f0d8601000000014ca6b101000000012e68fe010000000146121f0100000000f1ed980100000000d3afe50100000000b572320100000000c99b54010000000097347f01000000005ab91901000000003c7b660100000000c99b54010000000097347f01000000005ab91901000000003c7b6601000000003c7b6601000000000000000,0x1c0100100202080400105a0,10⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,47],⟨[0,1,2],[]⟩⟩,[(26,.height 6),(4541,.height 8),(74175,.vote 0 1),(73,.vote 3 4),(6674,.vote 6 7),(14467,.vote 7 8),(24,.both 4 5),(21,.nested 7 8)],0x10000000497358901000000049755d5c100000004149f35410000000414855e410000000391f58041000000048f3a1f41000000040d403241000000038b5330c100000003124c5301000000030c66b701000000028c6e68410000000287457fc1000000020b329a810000000206c6658100000001094d06c100000001059ca801000000010595be010000000102a2f001000000000775218100000000047de7010000000003b867a100000000018085810000000003b3d3c100000000017cdc010000000001796701000000000000000,0x39100808040114101000181000ff898002008a08080204000d00778100100400fa6110404000600f84000802007d3080204037ffe003e0000000f800000006,27⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,63],⟨[0,1,2],[3]⟩⟩,[(63194,.vote 0 1),(10439,.vote 4 5),(4526,.vote 6 7),(4199,.vote 7 8),(4331,.both 6 7),(8662,.late 3 8),(4649,.late 3 9)],0x10000000b61398f410000000a8c43006100000009ec0c323100000009d8e9ea51000000086530bf4100000009250742810000000874ce2621000000070114fb110000000679615fb100000005f45f14b10000000617b983f10000000415e28bf100000003a314dce1000000031e1291e10000000376c12bd10000000299117ad1000000018f06e101000000010a049601000000031e1c31a1000000010a0965e1000000010a0965e1000000000000000,0x8000080000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,63],⟨[0,1,2,3],[5]⟩⟩,[(61194,.vote 0 1),(11126,.vote 4 5),(2503,.vote 6 7),(3253,.vote 7 8),(483,.both 4 5),(3787,.both 6 7),(7055,.both 7 8),(10601,.late 5 9)],0x100000009092833e100000007d810c631000000072a1ba42100000006a7c1d65100000007cc58a6f100000006aade34f100000005925e6e51000000056aa7d10100000004f65fc19100000004c76ab551000000033d743391000000032e07013100000002b9bea301000000030750e4c100000002457ead51000000015cdc2e1100000000e893326100000002b0efc3a100000000e8983e4100000000e89ef1e1000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,63],⟨[0,1,2,3,5],[]⟩⟩,[(1050,.height 6),(1050,.height 7),(1050,.height 8),(84312,.vote 0 1),(9312,.vote 3 4),(792,.vote 4 5),(1011,.vote 6 7),(1423,.vote 7 8)],0x1000000025594f5010000000249cb610100000001efac1701000000024daf790100000001f3902f01000000019970e5010000000175d5e7810000000157cb7981000000014fb6620100000000f053700100000000d249020100000000b43e940100000000c84588010000000096342601000000005a1f4a01000000003c14dc0100000000b43e9401000000003c14dc01000000003c14dc01000000000000000,0x20070,9⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,79],⟨[0,1,2],[]⟩⟩,[(6708,.height 8),(59907,.vote 0 1),(22168,.vote 5 6),(2729,.vote 6 7),(2665,.both 4 5),(1975,.nested 5 6),(987,.successor 6),(2860,.slope 7 8)],0x100000004c5d7c8e1000000047f3364310000000409b104b1000000043766595100000003ad0e203100000002f4285f9100000002807c8e91000000023cc8ba21000000027370bff100000000f5811f0100000001eb08549100000000a3aa4441000000019942b4c10000000051e1ea0100000002219d7bf100000000f5811f01000000019942b4c100000000a3b52e0100000002218d5a4100000000f5745721000000019930654100000000a3a6880100000000a3b362a1000000000000000,0xe6180600ec98600e0004000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,47,95],⟨[0,1,2],[]⟩⟩,[(6854,.height 8),(62918,.vote 0 1),(4620,.vote 4 5),(22182,.vote 5 6),(3427,.slope 7 8)],0x100000005993abd01000000055dbfb00100000004bab2f70100000004fa9d45010000000436851301000000043685130100000003726ce10100000002ae54af0100000001ea3c7d010000000126244b01000000018830640100000000c41832010000000126244b0100000000620c190100000001883064010000000126244b010000000126244b0100000000c41832010000000126244b0100000000c4183201000000000000000,0xc20000e0000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,111],⟨[0,1,2],[]⟩⟩,[(4852,.height 8),(70927,.vote 0 1),(1749,.vote 3 4),(18638,.vote 5 6),(1917,.slope 4 5),(1917,.slope 7 8)],0x1000000032850b601000000032850b601000000029d7f9a01000000029d7f9a010000000212ae7e01000000024bcc130100000001f7d37e0100000001a3dae901000000020f46e90100000000fbe9bf0100000000c5113801000000008e38b101000000015b0ac601000000007118a30100000001d86e620100000000fbe9bf01000000015b0ac60100000000a7f12a0100000001123aa301000000006db10e01000000006db10e01000000000000000,0x61000180004000000000038000000c2000044000002000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,127],⟨[0,1,2],[]⟩⟩,[(923,.height 7),(4701,.height 8),(77558,.vote 0 1),(308,.vote 4 5),(14620,.vote 5 6),(1889,.slope 7 8)],0x10000000480c36c010000000480c36c0100000003dfdc040100000003dfdc0401000000033ef49c0100000003f902010100000003581a990100000002b733310100000002164bc901000000017564610100000002238393010000000175646101000000017564610100000000d47cf9010000000141ced00100000000f15b1c0100000000f15b1c0100000000a0e7680100000000a0e76801000000000000000,0x1000000800000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,175],⟨[0,1,2],[]⟩⟩,[(6848,.height 8),(59948,.vote 0 1),(10701,.vote 5 6),(11237,.vote 6 7),(3181,.both 4 5),(2695,.successor 5),(3181,.both 6 7),(2209,.successor 7)],0x100000006b698311100000006624647a100000005f95c5ea10000000670196171000000060d592f2100000004cd0cec8100000004642303810000000455b4baa10000000455b4baa100000002cee9a86100000003309c6cf100000001a9d15ab100000002ba057f0100000001481e962100000003d85bc26100000002400d8be100000002400d8be10000000109721a0100000001e87dd6d100000000c365892100000000c3658921000000000000000,0x20140a0502400400000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,191],⟨[0,1,2],[]⟩⟩,[(7476,.height 8),(75320,.vote 0 1),(4934,.vote 4 5),(3556,.vote 6 7),(1559,.successor 5),(4357,.both 6 7),(2798,.successor 7)],0x10000000670101cc10000000674017e21000000059becddd100000005978b552100000004f76b6f3100000005a4afef2100000004cecc1321000000042eac2d31000000042eb250e100000003a8dabe61000000032309ed1100000002175c891100000002175f2aa10000000191879821000000037c314231000000029d238d210000000191841601000000010bad6401000000010ba24021000000000000000,0x802400000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,239],⟨[0,1,2],[]⟩⟩,[(5797,.height 8),(94140,.vote 0 1),(51,.vote 3 4),(12,.both 4 5)],0x1000000048ac63b61000000048ad661c100000003e4f56d0100000003e4e88181000000033f1aee010000000487853a0100000003e2029f01000000033c8679c10000000299a01681000000029769fc010000000298fd3a010000000296c71f8100000001f3673dc100000001f18f7d0100000001f3673dc100000001f18f7d01000000014d2e6501000000014bb4fe010000000000bcb381000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,47,255],⟨[0,1,2],[]⟩⟩,[(7604,.height 8),(87100,.vote 0 1),(5296,.vote 4 5)],0x100000007a5f83c01000000079671a00100000006cc6ae00100000006cc6ae00100000005f2dd840100000005f2dd84010000000519502801000000043fc2cc01000000043fc2cc010000000366357001000000051950280100000003663570010000000366357001000000028ca814010000000366357001000000028ca81401000000028ca8140100000001b31ab801000000000000000,0x40000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,3],⟨[0,1,2],[]⟩⟩,[(15748,.height 8),(33601,.vote 4 5),(35370,.vote 7 8),(4969,.wait 6 7 6),(9547,.nested 7 8),(765,.slope 6 7)],0x10000000f7e6f32010000000efb6643810000000d81a48a410000000d6885fd110000000b6f04dfb10000000c1a4e06010000000a9c094e4100000008a28830e100000008a28830e100000006b73fb9d10000000850c3fd41000000058b3060c1000000058b3060c100000004286692810000000376fec7b10000000162d2f60100000008905064010000000744ef3741000000072bd0aa1100000005e3b907b100000005c226f141000000047a0f4ee1000000047a0f4ee100000003403052d10000000376e1a041000000021420f9c1000000021420f9c10000000162c0a6810000000162c5a9c1000000000000000,0xc01030300000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,63,5],⟨[0,1,2],[]⟩⟩,[(8854,.height 8),(47111,.vote 0 1),(13451,.vote 4 5),(22018,.vote 7 8),(3068,.wait 6 7 6),(5360,.nested 7 8),(138,.slope 6 7)],0x1000000085ccd944100000008c5565221000000079aba1801000000074022e7c10000000671647a41000000072aaf5f01000000060708490100000004eb9cf38100000004eb9cf38100000003ddc14a4100000004af91d801000000031fb69001000000031fb690010000000257c8ec0100000001f3ce0b4100000000c7eda40100000004ddb21e2100000004170cb6010000000351adea41000000040af8cf01000000034b488b010000000293d407810000000293d4078100000001e9ef304100000001f3d21a01000000012be47601000000012be4760100000000c7eda40100000000c7ea6501000000000000000,0x30001018000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,7],⟨[0,1,2],[]⟩⟩,[(8177,.height 8),(57781,.vote 0 1),(9579,.vote 4 5),(16550,.vote 7 8),(2816,.wait 6 7 6),(4950,.nested 7 8),(146,.slope 6 7)],0x100000007b8f02b9100000007c9d3af610000000705b48e8100000006b207d48100000005f30c0a01000000065698248100000005900dba01000000048a427e81000000048a427e810000000390a400410000000453b01d8100000002e279128100000002e27912810000000229dd8d0100000001cd90898100000000b8a6820100000003c6c7458100000003107202010000000309c6f30100000002604ef88100000002604ef88100000001c303bb4100000001cd6956810000000114d8cd810000000114d8cd8100000000b890890100000000b899ec01000000000000000,0x300040c000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,11],⟨[0,1,2],[]⟩⟩,[(7727,.height 8),(73050,.vote 0 1),(2905,.vote 4 5),(8797,.vote 7 8),(2191,.wait 6 7 6),(4692,.nested 7 8),(639,.slope 6 7)],0x1000000071d7d4ae100000006eaabfa410000000622b935a1000000068acee65100000005920e987100000005c026594100000004e3141c41000000042d726c61000000042d726c610000000336a70b5100000003e0fd528100000002b6a8080100000002b6a808010000000208fe060100000001b23276d100000000adaa0201000000038407473100000002e21bfa510000000224746661000000022474666100000001847e065100000001b229050100000001047f030100000001047f030100000000adaa020100000000adb19041000000000000000,0xc102000400000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,15],⟨[0,1,2],[]⟩⟩,[(7109,.height 8),(73507,.vote 0 1),(3527,.vote 4 5),(8988,.vote 7 8),(2568,.wait 6 7 6),(4301,.nested 7 8)],0x1000000069f4e43c1000000068f19d2c100000005d440a28100000005d3690841000000052dacc601000000056ad5f501000000049f72160100000003f9b5d3c100000003f9b5d3c1000000032374b96100000003bac42a810000000282b8be410000000282b8be4100000001e20a19810000000191c01d8100000000a0acd00100000002aaf986010000000217af63c10000000217af63c10000000191c4b1610000000191b92fc100000000f108b64100000000f108b64100000000a0b0798100000000a0b9ae01000000000000000,0x18081000080000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,21],⟨[0,1,2],[3]⟩⟩,[(59621,.vote 0 1),(1268,.vote 6 7),(23161,.vote 7 8),(343,.successor 1),(2240,.wait 6 7 6),(3752,.nested 7 8),(9615,.late 3 9)],0x100000008b8e318a10000000856081c6100000007b3d66ca100000007b39e1b4100000006a68aa64100000007b1e4846100000006fa53010100000005e609d80100000005a76b920100000004db9bde0100000004c3bd6b010000000418fe7b0100000003e3523f01000000032b284001000000025299a081000000014f7bca0100000002670ae061000000025737420100000001eaabfe010000000194e6650100000000d2490201000000008c30ac01000000008c325001000000000000000,0x43cfaf5f737db0000030800000000739ce6f300020000c000200600000000001800100810010004000,14⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,21],⟨[0,1,2,3],[5]⟩⟩,[(75025,.vote 0 1),(9045,.vote 7 8),(2336,.wait 6 7 6),(4901,.nested 7 8),(8074,.late 5 9),(618,.slope 6 7)],0x100000006d65851a100000005e6adc18100000005520c0b0100000004ed6cd2c1000000066e2f38410000000564217a8100000004605898c1000000040e8d4401000000035f8df2e10000000334147da100000002d62d7d410000000290117dc10000000220a37d8100000001c5e8de8100000000b58f7e010000000397f1404100000002e8ab4181000000023faa1ec10000000199a737e1000000011046c24100000000b584818100000000b5913401000000000000000,0x8000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,21],⟨[0,1,2,3,5],[]⟩⟩,[(2105,.height 8),(80967,.vote 0 1),(8658,.vote 3 4),(284,.vote 5 6),(5284,.vote 7 8),(613,.both 3 4),(55,.successor 4),(760,.wait 6 7 6),(1274,.nested 7 8)],0x1000000016d680381000000014206df41000000011c3e185100000001eb144b910000000197112221000000012fb05d8100000000ec5b8dc100000000e9f1eac100000000b017c06100000000b99bde81000000008d2e2ba1000000008b96dd010000000076e56701000000002f8cda010000000135cb9a9100000000f7fc092100000000a6cedc81000000007700de410000000047743c81000000002fa2d301000000002f911201000000000000000,0x409260d74b8420507029149451e91a469281e92d234a8e91a5434a828081fffc000000004092c192c264819408007fd80100000eb811a493b326c9364a1fac00600007b0ec3090798203000013acb38301c0000070c0300000e080600180000fc00000,17⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,63,23],⟨[0,1,2],[3]⟩⟩,[(64082,.vote 0 1),(14529,.vote 7 8),(3182,.wait 6 7 6),(6581,.nested 7 8),(10844,.late 3 9),(781,.slope 6 7)],0x10000000917b0c751000000087ff3b60100000007ef5c074100000007ce4db7e100000006a097f62100000007a0d269c1000000074054880100000005e38c9a810000000575b789c1000000048bb38001000000044e0157a100000003cfbea64100000003719a4ec100000002dbce87810000000261b7bca100000000f3ee4a0100000003ea9285010000000307c1bc810000000229dfc701000000016deaed4100000000f3f1f38100000000f3d7e681000000000000000,0x180000300020001000004000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,23],⟨[0,1,2,3],[5]⟩⟩,[(74098,.vote 0 1),(8657,.vote 7 8),(2472,.wait 6 7 6),(5306,.nested 7 8),(8739,.late 5 9),(728,.slope 6 7)],0x10000000765fc864100000006604a76d100000005bf92a471000000055283109100000006a6a8b78100000005d295f20100000004b93e50810000000460b0a30100000003a2009241000000037740d7410000000311b55b8100000002c5ce3481000000024d48ef0100000001eb03970100000000c470160100000003230da501000000026bee0e8100000001b6e85b4100000001269d248100000000c468c30100000000c45f9601000000000000000,0x800000,4⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,23],⟨[0,1,2,3,5],[]⟩⟩,[(3016,.height 8),(82705,.vote 0 1),(6391,.vote 3 4),(421,.vote 5 6),(4493,.vote 7 8),(41,.successor 5),(1116,.both 6 7),(1818,.nested 7 8)],0x1000000025368cae1000000024419334100000001f1546d010000000267341701000000021deb1a8100000001be2578c1000000018e4946410000000156b7f0010000000135033f01000000011228844100000000f375a14100000000cd9f8a8100000000ab608be100000000448cd401000000012dfe348100000000f07efcc100000000ab57de010000000066c87241000000004485e28100000000448d3581000000000000000,0xc01802018004030802030,9⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,31],⟨[0,1,2],[3]⟩⟩,[(63646,.vote 0 1),(1937,.vote 5 6),(14352,.vote 7 8),(3639,.wait 6 7 6),(6095,.nested 7 8),(10330,.late 3 9)],0x1000000090cc73611000000086fa1508100000007ed25967100000007da5ae44100000006bc93bf61000000078078f48100000006f7b6ee4100000006058810a1000000056864676100000004972be671000000043171f0e100000003b36802c1000000035c37744100000002c8616281000000024b9b55d100000000f2542201000000032e8baaa10000000239599171000000015595adc100000000e3b91e8100000000e3c1bc41000000000000000,0x300006001000080000c0000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,31],⟨[0,1,2,3],[5]⟩⟩,[(73962,.vote 0 1),(8373,.vote 7 8),(2504,.wait 6 7 6),(5435,.nested 7 8),(8950,.late 5 9),(775,.slope 6 7)],0x10000000785152dd1000000067badeee100000005e1c20df10000000571fd593100000006a746360100000005a736740100000004d4bec141000000047a09ee0100000003b61e7121000000038c6f826100000003247f89c100000002d6bff941000000025b601c8100000001f6be8c8100000000c921420100000002795afb4100000001bf4b4c21000000012dac64c100000000c91d988100000000c910c801000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,31],⟨[0,1,2,3,5],[]⟩⟩,[(3221,.height 8),(83334,.vote 0 1),(5456,.vote 3 4),(4811,.vote 7 8),(44,.successor 5),(1192,.both 6 7),(1942,.nested 7 8)],0x100000002623668c1000000025d07df510000000204a484d100000002763f1101000000021a17c20100000001cf98500100000001a94f4981000000016dfa03c10000000149fc87410000000124c58d010000000103f4ac0100000000db8fb20100000000b70195c100000000492f5a0100000000f40a420100000000b703a2c1000000006dcf2c01000000004930fe010000000049385101000000000000000,0x30030020c4180c418062040e0,9⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,47],⟨[0,1,2],[3]⟩⟩,[(45274,.vote 0 1),(17513,.vote 4 5),(6351,.vote 7 8),(5669,.wait 6 7 6),(9496,.nested 7 8),(15697,.late 3 9)],0x10000000d9d59e6810000000ca3f428610000000be60e0f810000000bcd8f01910000000a1bad69f10000000aaa68976100000009da98f1c10000000828b75a2100000008c732a42100000006ee1a4471000000074142fc010000000503747401000000058b4bd801000000042878e20100000003770add710000000162d2f601000000049eb9c22100000003770add7100000002143c71010000000162d2f6010000000162cf54c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,47],⟨[0,1,2,3],[5]⟩⟩,[(52298,.vote 0 1),(17165,.vote 4 5),(4955,.vote 7 8),(328,.both 4 5),(4789,.both 6 7),(7662,.nested 7 8),(12803,.late 5 9)],0x10000000b0cb169610000000998479e5100000008c235f6c1000000082429c0f1000000095a6e7ae100000007f584d9e1000000069b5ddb7100000007470863f100000005bed09e9100000005d2d369910000000405808b910000000498a5009100000003727b672100000002df6ce32100000001262b9e0100000003d48589f100000002df63939100000001b937f5910000000126242b2100000001262b7e21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,47],⟨[0,1,2,3,5],[]⟩⟩,[(1215,.height 6),(2186,.height 8),(84999,.vote 0 1),(8038,.vote 3 4),(2591,.vote 7 8),(972,.nested 7 8)],0x1000000026df8da81000000025f3a226100000001fdec7761000000026a8649010000000209389e0100000001a7eaf30100000001b823c801000000015b78a301000000014a0fd98100000001080b37010000000115f2c90100000000d074420100000000adbc5181000000004577340100000000e7be2c0100000000adcea101000000006848c701000000004585da01000000004585da01000000000000000,0x10800802010,8⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,63],⟨[0,1,2],[3]⟩⟩,[(55560,.vote 0 1),(12200,.vote 4 5),(3136,.vote 6 7),(15490,.vote 7 8),(1469,.both 6 7),(2350,.nested 7 8),(9795,.late 3 9)],0x100000009f53ac5410000000951b027a100000008df969cd100000008d919336100000007c3f348f100000007ecddf9c1000000076b3126e100000006560b3c7100000006560b3c710000000591266f110000000664f2a111000000048887bd11000000048887bd1100000003ae381421000000025e79f44100000001aa019e01000000010ea5db61000000005a34d821000000005a3c2b21000000000000000,0x200208008082040002020800004002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,63,63],⟨[0,1,2,3],[5]⟩⟩,[(70853,.vote 0 1),(8796,.vote 4 5),(4646,.vote 7 8),(2978,.both 6 7),(4765,.nested 7 8),(7962,.late 5 9)],0x100000006f08f18e100000006062fa2e1000000057ea4a311000000051b7f4a7100000005e9c670c10000000505fb02c1000000042872ba61000000042872ba610000000392ab910100000003a83eb561000000028b0ee561000000028b0ee5610000000224cf1cc100000001c9537e9100000000b6ef0e0100000001c955ee0100000000b6f100c100000000b6ed5741000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,63],⟨[0,1,2,3,5],[]⟩⟩,[(1016,.height 6),(1829,.height 8),(85331,.vote 0 1),(9419,.vote 3 4),(1593,.vote 7 8),(813,.nested 7 8)],0x1000000020573a6c100000001f85d477100000001a6f7e071000000020571d20100000001b40c6b010000000162a704010000000162a704010000000122b2a3e100000001114371c100000000dcef72c100000000dcef72c100000000ae6c19810000000091570801000000003a22d00100000000915b9be1000000003a267981000000003a22d001000000000000000,0x4002040e0,11⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,79],⟨[0,1,2],[]⟩⟩,[(6826,.height 8),(67589,.vote 0 1),(3743,.vote 4 5),(18428,.vote 5 6),(3413,.slope 7 8)],0x10000000575e9b9010000000545b92cc1000000049d33b20100000004d2bef881000000040f73da8100000004321d2501000000036ed2070100000002ab86e9010000000186963c010000000124f0ad010000000155c3748100000000c34b1e0100000000c34b1e010000000061a58f010000000124f0ad0100000000c34b1e0100000001e83bcb010000000124f0ad010000000124f0ad0100000000c34b1e01000000000000000,0xc00018000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,95],⟨[0,1,2],[]⟩⟩,[(6215,.height 8),(74120,.vote 0 1),(16558,.vote 5 6),(3107,.slope 7 8)],0x10000000483d31d010000000483d31d0100000003d203180100000003d2031801000000032033130100000003d20318010000000320331301000000026e630e0100000001bc930901000000010ac304010000000163a75d0100000000b1d75801000000010ac304010000000058f2ff01000000010ac3040100000000b1d75801000000010aad0b0100000000b1c8b201000000000000000,0xc80000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,111],⟨[0,1,2],[]⟩⟩,[(199,.height 7),(5364,.height 8),(74906,.vote 0 1),(51,.vote 4 5),(16898,.vote 5 6),(2582,.slope 7 8)],0x100000003dbd34d0100000003dbd34d01000000033caaac01000000033caaac01000000029d820b010000000387e20b0100000002e8b96a01000000024990c901000000015ad02e01000000010b3f8701000000015f30c901000000010b3f870100000000bba78d01000000006c16e60100000000eec7ee01000000009f2ff40100000000eeb1f501000000009f214e01000000000000000,0x18000200000000100000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,127],⟨[0,1,2],[]⟩⟩,[(64,.height 7),(5432,.height 8),(73866,.vote 0 1),(182,.vote 4 5),(17773,.vote 5 6),(2684,.slope 7 8)],0x1000000040d79c001000000040b21e581000000036f313e010000000371cbbf0100000002d48dd7010000000369fc3c0100000002ccbe5401000000022f806c01000000019242840100000000f5049c01000000019a12070100000000f5049c0100000000f5049c010000000057c6b40100000000ebdcdc01000000009d3de801000000009d3de801000000000000000,0x3000020000000002000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,191],⟨[0,1,2],[3]⟩⟩,[(36771,.vote 0 1),(36314,.vote 4 5),(2628,.vote 6 7),(7850,.wait 6 7 6),(16437,.late 3 9)],0x10000000daa4883410000000cac9232310000000be195cd010000000bbfaa1f2100000009fe76fae10000000b28c499e10000000a4f28f9c1000000088df5d581000000088df5d581000000079848c48100000006a2a5840100000004b74b620100000004b74b620100000003c19e510100000006fdcedb6100000003ac885e0100000001eb505181000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,191],⟨[0,1,2,3],[5]⟩⟩,[(49974,.vote 0 1),(30095,.vote 4 5),(1653,.vote 6 7),(5908,.wait 6 7 6),(12370,.late 5 9)],0x10000000a5fa687e100000008f0fa3a0100000008194e1d8100000007856511c1000000092409198100000007c2208381000000067012cb01000000067012cb0100000005b731b10100000004fe4e1801000000038c8be401000000038c8be40100000002d3aaca010000000542fb56c100000002c3d12c010000000171c4b301000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,191],⟨[0,1,2,3,5],[]⟩⟩,[(4630,.height 8),(82119,.vote 0 1),(5261,.vote 5 6),(5780,.vote 6 7),(2211,.wait 6 7 6)],0x100000003fc3799e100000003fc3799e1000000037daf7381000000043b7972e100000003b70250e100000003387a2a810000000268e338410000000223adef4100000001994c4601000000015416fd01000000015416fd01000000010ee1b40100000001f823e8910000000108ee4401000000008a61a941000000000000000,0x2000240008,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,63,255],⟨[0,1,2],[]⟩⟩,[(5237,.height 8),(73841,.vote 0 1),(2,.vote 4 5),(20920,.vote 5 6)],0x100000005448dfb01000000054487638100000004aeb61e0100000004aebd71010000000418e8820100000004aea778010000000418d289010000000382fd9a0100000002ed28ab01000000025753bc0100000002ed3ea401000000025753bc01000000025753bc0100000001c17ecd0100000001c17ecd01000000012ba9de01000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,15,15,79],⟨[0,1,2],[]⟩⟩,[(23255,.height 7),(29578,.vote 5 6),(2482,.successor 3),(12412,.both 4 5),(19860,.nested 5 6),(9930,.successor 6),(2482,.slope 1 2)],0x10000001252b871810000001197bb6a41000000101a8033410000000f95ef6ec10000000faffc9a410000000ba2d912c10000000a259ddbc100000009de9d368100000009ed7afd410000000477b1a5010000000d670b5a8100000007722d3ce100000007721aed6100000002fa766e01000000077220174100000002fa7a8f8100000002fa6be981000000000000000,0x1800000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,95],⟨[0,1,2],[]⟩⟩,[(23115,.height 7),(15128,.vote 4 5),(41945,.vote 5 6),(13208,.nested 5 6),(6604,.successor 6)],0x100000015bc5b960100000014eb6b8c8100000012ca2bcf0100000013b252f6010000001238695b0100000010f9dd81010000000e648a30010000000ceaa09501000000076188b40100000005892687010000000dfdf3fb010000000939d89181000000058926870100000003b0c45a0100000003b0b5b401000000000000000,0xd40000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,111],⟨[0,1,2],[]⟩⟩,[(17637,.height 7),(13940,.vote 4 5),(38559,.vote 5 6),(3246,.successor 3),(10072,.both 4 5),(10062,.nested 5 6),(3237,.successor 6),(3246,.slope 1 2)],0x10000000e02700e810000000db1316a010000000c7be349010000000b59b3df810000000b46a68f0100000008dbe5f90100000007a697d80100000006714f840100000008971f2a810000000406a7a8010000000bea127f01000000058db00801000000070b52dac10000000337f98001000000026aaf2f01000000000000000,0xc0200800000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,127],⟨[0,1,2],[]⟩⟩,[(16916,.height 7),(25291,.vote 4 5),(57793,.vote 5 6)],0x10000001103bc5c010000001103bc5c010000000f1fc3e0010000000f1fc3e0010000000d3bcb64010000000d3bcb64010000000b57d2e8010000000973da6c01000000078fe1f00100000005abe974010000000973da6c0100000005abe9740100000005abe9740100000003c7f0f801000000000000000,0x80000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,3],⟨[0,1,2],[]⟩⟩,[(1574,.height 5),(3000,.height 7),(66410,.vote 0 1),(20082,.vote 3 4),(7360,.vote 6 7),(1574,.wait 6 7 7)],0x100000003848ec141000000037c1c0ac100000002fd786c0100000002c16ff4c1000000023a599f81000000028384d681000000023a599f8100000001c24610410000000168356c41000000010e276901000000017dcae281000000012c2f95c100000000e1230821000000005a0b628100000001ef5b860100000001954ae2010000000186481c01000000012c377801000000012c37780100000000e1299a01000000008718f601000000005a10a401000000008718f601000000005a10a401000000000000000,0x200000000008000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,5],⟨[0,1,2],[]⟩⟩,[(10583,.height 7),(36073,.vote 3 4),(1424,.vote 5 6),(46988,.vote 6 7),(121,.both 3 4),(121,.successor 4),(1764,.both 5 6),(2918,.nested 6 7),(9,.slope 1 2)],0x100000009c96c91210000000a0966923100000008c1c547b100000007c414084100000006b591e45100000006052bf51100000005cef7fca10000000594616e0100000004eae7d76100000003d975a58100000002fbb5619100000002c582f881000000028f4e6b0100000001b69846010000000253b9573100000001e7642fb1000000017b0ed681000000021a83e99100000001b138dda10000000144e5458100000000a26b2861000000006c45198100000000d8bcf79100000000a28c1de1000000006c5b1281000000000000000,0x207080c21c07802000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,21,7],⟨[0,1,2],[]⟩⟩,[(757,.height 5),(2682,.height 7),(61569,.vote 0 1),(21142,.vote 3 4),(219,.vote 4 5),(12875,.vote 6 7),(27,.successor 4),(730,.both 6 7)],0x100000002ffb21ef1000000030264ff0100000002a0c43c21000000024f03ea2100000001eeeea94100000001f154a36100000001a86e45c1000000018b2d2171000000015fe00dc10000000110d33cc1000000012b06352100000000df0de14100000000c599b9510000000072c3b64100000000d5b563210000000096a3868100000000905b4f61000000006c43d9d10000000040f6c621000000002b4bd0410000000040f94d01000000002b50de01000000000000000,0x777040300e00300000000e04000186800000000000000000000000000,11⟩,
  ⟨⟨[0,0,1,3,5,15,21,11],⟨[0,1,2],[3]⟩⟩,[(46650,.vote 0 1),(28465,.vote 3 4),(15010,.vote 6 7),(144,.successor 4),(1325,.both 5 6),(2603,.both 6 7),(5802,.late 3 8)],0x10000000508393ea100000004b69a1df10000000465ab85b100000003f9d621b1000000035545b75100000002f4bdd8c10000000325ad804100000002b07c7fd1000000025f0f8c3100000001d5663ec100000001f9a7138100000001d167854100000001583b50c100000000c1fee5e10000000152d9fd21000000010f4905b100000000cb7f4121000000007a124d810000000051687301000000005163c121000000000000000,0x4010200110010000a4c0000000c8000100,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,11],⟨[0,1,2,3],[5]⟩⟩,[(62526,.vote 0 1),(20427,.vote 3 4),(741,.vote 5 6),(9677,.vote 6 7),(203,.successor 2),(97,.successor 4),(887,.both 5 6),(1742,.both 6 7),(3699,.late 5 8)],0x1000000031cab9e0100000002b5dfb30100000002667d22a10000000225125c11000000028f3634b10000000238f482d100000001d235f9c1000000017bf4acf100000001250b1fa100000001767241910000000125142d9100000000d93d5ea100000000774e88c100000000b8cbb0a100000000b3082e7100000000a35845a10000000051b0571100000000366e0e2100000000367c2961000000000000000,0x8000800000482000000003400000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,11],⟨[0,1,2,3,5],[]⟩⟩,[(833,.height 5),(833,.height 6),(833,.height 7),(74384,.vote 0 1),(19925,.vote 3 4),(45,.vote 4 5),(3146,.vote 6 7)],0x100000001990308010000000176a91601000000012f29dd0100000001657c1d01000000012de0460100000000ee52be0100000000bea89801000000008efe720100000000d67dab0100000000a6d385010000000077295f01000000002faa260100000000cfd5910100000000a02b6b010000000077295f0100000000477f3901000000002faa2601000000002faa2601000000000000000,0x4443fe0807c00000000,13⟩,
  ⟨⟨[0,0,1,3,5,15,21,15],⟨[0,1,2],[3]⟩⟩,[(47762,.vote 0 1),(30638,.vote 3 4),(13016,.vote 6 7),(92,.successor 4),(165,.both 5 6),(2341,.both 6 7),(4939,.late 3 8),(1046,.slope 5 6)],0x100000003e7a0e93100000003ab82063100000003677d225100000002cd04473100000002479cd85100000001e4b744b1000000020f93d3f100000001b2690b5100000001f526bd710000000182f1648100000001a661199100000001855267b1000000011d9d82d1000000009e811a2100000000823a9671000000003c4756810000000068e3fc210000000045ef30410000000045fce821000000000000000,0x4020c1c0c0c1002410030000012003000000d00000000000060000,8⟩,
  ⟨⟨[0,0,1,3,5,15,21,15],⟨[0,1,2,3],[5]⟩⟩,[(63529,.vote 0 1),(20777,.vote 3 4),(237,.vote 5 6),(8124,.vote 6 7),(122,.successor 4),(1116,.both 5 6),(2192,.both 6 7),(3905,.late 5 8)],0x10000000346b4458100000002d37da481000000025636d821000000022cf686410000000271604fa100000002207018a100000001c1948dc10000000172e4f5c1000000011af9d3810000000176a829210000000125b7f22100000000dbbc86e1000000006b3cd00100000000eb40164100000000b57c85c10000000066ccedc1000000004480338100000000448d3581000000000000000,0x80040002004100000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,15],⟨[0,1,2,3,5],[]⟩⟩,[(656,.height 5),(656,.height 6),(656,.height 7),(72802,.vote 0 1),(20943,.vote 3 4),(1322,.vote 4 5),(2964,.vote 6 7)],0x100000001775dc001000000013f0fb0010000000106c1a001000000011986500100000000edbb600100000000bbaee001000000009625800100000000709c200100000000a8ea3001000000008360d001000000005dd7700100000000258960010000000096258001000000005dd7700100000000384e100100000000258960010000000025896001000000000000000,0x6186223ffc182da9fd007f182000000,15⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,3,5,15,21,21],⟨[0,1,2],[]⟩⟩,[(3610,.height 7),(63093,.vote 0 1),(26335,.vote 3 4),(1142,.vote 4 5),(2210,.vote 6 7),(2222,.nested 6 7),(1388,.slope 5 6)],0x1000000027b972e81000000027b972e8100000002144ec08100000001ad0652810000000145bde48100000001657c1d010000000130896d0100000000ee5a1101000000011e07e08100000000ee5a1101000000013db020010000000108bd700100000000c68e1401000000004f6c08010000000077380501000000004f8201010000000027cbfd01000000004f820101000000009ed810010000000077220c01000000004f6c0801000000000000000,0x3000283088000300000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,23],⟨[0,1,2],[]⟩⟩,[(2649,.height 6),(1325,.height 7),(65468,.vote 0 1),(26432,.vote 3 4),(1136,.vote 4 5),(1666,.vote 6 7),(1325,.slope 5 6)],0x100000002aa2eac0100000002aa2eac0100000002387c3a0100000001c6c9c8010000000155175601000000016e646301000000012293350100000000e364e401000000012f2ebf0100000000e364e40100000001488a720100000000fcb9440100000000bd8af301000000004bd12e01000000004bc288010000000025d9f101000000004bc288010000000071b9c501000000004bd12e01000000000000000,0x700a185001c03408000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,31],⟨[0,1,2],[]⟩⟩,[(740,.height 6),(2228,.height 7),(63994,.vote 0 1),(27308,.vote 3 4),(188,.vote 4 5),(5172,.vote 6 7),(370,.slope 5 6)],0x100000002726472010000000272647201000000021d7a2a0100000001c88fe2010000000173a59a0100000001b363f60100000001690fa401000000011ebb5201000000015e79ae010000000114255c01000000013e7d340100000000f428e20100000000a9d49001000000007f7cb801000000000a95f60100000000152bec0100000000152bec01000000000000000,0x380a20f330000e0343441c000701c8510000010,10⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,3],⟨[0,1,2],[]⟩⟩,[(11986,.height 8),(29725,.vote 3 4),(18195,.vote 6 7),(28107,.vote 7 8),(165,.successor 4),(4496,.both 6 7),(7325,.nested 7 8)],0x10000000d818d05c10000000d2ba60e410000000c0465f3010000000a6aebe64100000008e453d581000000089819f641000000085efcfd8100000007544e1dc100000007ff7649c10000000665fc3d0100000005e0ca1e41000000053ee4320100000004343552410000000332fac7810000000379085801000000029acb4481000000010ab45e0100000007c6ad00c100000006cee01d0100000005bac03f4100000004b9825d8100000004342b858100000003aed6d4c10000000459ff00c10000000345df2301000000021ec718010000000199726741000000011d920b81000000019011e401000000010abb0c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,5],⟨[0,1,2],[]⟩⟩,[(10692,.height 8),(37661,.vote 3 4),(18964,.vote 6 7),(21601,.vote 7 8),(92,.both 1 2),(99,.successor 3),(148,.successor 4),(198,.successor 5),(4040,.both 6 7),(6504,.nested 7 8)],0x10000000b4b7da4010000000c2b9468810000000ac41b160100000008e6e6f48100000007f5217801000000086cfa8881000000077d568681000000068dab8b81000000070574bb01000000059dff3f01000000059df6a20100000004ae4f238100000003bea4288100000002cef8bd01000000031ed55e0100000002572a5a4100000000efa3a8010000000705904c810000000615e8ce01000000043692d80100000004369a148100000003bec7e6810000000346eebf8100000003beb7ef0100000002cf144701000000025739d60100000001df642b8100000001678b048100000000efb16d0100000001677c5e8100000000efb16d01000000000000000,0x24000000080000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,7],⟨[0,1,2],[]⟩⟩,[(6528,.height 8),(28349,.vote 0 1),(31488,.vote 3 4),(12888,.vote 6 7),(14220,.vote 7 8),(90,.successor 4),(2448,.both 6 7),(3989,.nested 7 8)],0x100000006e907dec1000000072c64be41000000068b95240100000005737edec100000004d7d5a08100000004ae5ad041000000048f383b8100000003fdf557c1000000045b2a10c1000000037c23f3010000000333ac824100000002db79c601000000024a36e24100000001be19d38100000001e42b0d01000000016b215401000000009148620100000003b52b3a010000000292b41881000000024a16b38100000002017800c1000000025eacb9c100000001c84acd010000000127a0a00100000000df01ed41000000009b890f8100000000d9d61301000000009138ae01000000000000000,0x9000090000000100000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,11],⟨[0,1,2],[]⟩⟩,[(2946,.height 8),(60330,.vote 0 1),(22231,.vote 3 4),(5320,.vote 6 7),(6186,.vote 7 8),(41,.successor 4),(41,.successor 5),(1117,.both 6 7),(1788,.nested 7 8)],0x100000003373c87210000000333c64c2100000002de50db210000000292207621000000023365f921000000020ec060b100000001da6c61b100000001cffb0ab100000001f11eac61000000018db303610000000163d40991000000012f800a91000000010922439100000000c6d8c72100000000dcdff0c100000000a5a90c61000000004242e4010000000167f37421000000012a5a692100000000e810ecb10000000109348e6100000000c6ea576100000000637b0991000000004252ff2100000000636510910000000042445921000000000000000,0x0,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,3,5,15,21,47,15],⟨[0,1,2],[]⟩⟩,[(2611,.height 8),(59010,.vote 0 1),(24723,.vote 3 4),(5864,.vote 6 7),(5144,.vote 7 8),(36,.successor 4),(36,.successor 5),(990,.both 6 7),(1585,.nested 7 8)],0x100000002c5fc338100000002d678c841000000028abd9341000000023095218100000001f347294100000001d2db19a100000001a47a8aa1000000019b33a9e100000001b89f1f010000000160860541000000013b597ae1000000010cf8ebe100000000eaf641a100000000b03d684100000000c3b920810000000092d33ff1000000003ab54c01000000010871f94100000000cdb91fe100000000eb24950100000000b066214100000000583103a1000000003ad2d0410000000058158c61000000003ac080c1000000000000000,0x1000048000240000000000018002000024000008000040001c0000003000000000038000000040000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,21],⟨[0,1,2],[]⟩⟩,[(1475,.height 6),(1475,.height 7),(1475,.height 8),(56851,.vote 0 1),(28265,.vote 3 4),(6108,.vote 6 7),(4350,.vote 7 8)],0x1000000044933ca01000000044933ca0100000003ca9a1f01000000034c00740100000002cd66c90100000002f79a020100000002a3339001000000024ecd1e01000000027900570100000001fa66ac0100000001fa66ac0100000001a6003a01000000015199c80100000000fd3356010000000127668f0100000000d3001d010000000054667201000000017bcd0101000000015199c8010000000127668f0100000000fd33560100000000d3001d0100000000a8cce401000000007e99ab0100000000546672010000000054667201000000000000000,0x40080000000800000400000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,23],⟨[0,1,2],[]⟩⟩,[(1514,.height 6),(1514,.height 7),(1514,.height 8),(57656,.vote 0 1),(28032,.vote 3 4),(6108,.vote 6 7),(3662,.vote 7 8)],0x10000000466368c010000000466368c0100000003e443f201000000036251580100000002e05ebe01000000030baf9c0100000002b50de001000000025e6c24010000000289bd02010000000207ca68010000000207ca680100000001b128ac01000000015a86f0010000000103e53401000000012f36120100000000d89456010000000056a1bc01000000015a86f001000000012f3612010000000103e5340100000000ad4378010000000081f29a010000000056a1bc010000000056a1bc01000000000000000,0x10000004800002000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,31],⟨[0,1,2],[]⟩⟩,[(910,.height 6),(910,.height 7),(1020,.height 8),(62786,.vote 0 1),(26337,.vote 3 4),(4819,.vote 6 7),(3217,.vote 7 8)],0x100000002c789520100000002c78952010000000276488a01000000022507c20100000001d3c6fa0100000001f0f5ae0100000001b9bdf0010000000182863201000000019c8f3c01000000014b4e7401000000014e741e0100000001173c600100000000e004a20100000000a8cce40100000000c1431901000000008a0b5b01000000003a5d680100000000b63f4601000000009c363c01000000004e1b1e0100000000341214010000000034121401000000000000000,0x22000804802480000008020001000100001900000000004000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,47],⟨[0,1,2],[3]⟩⟩,[(24512,.vote 0 1),(35122,.vote 3 4),(19515,.vote 4 5),(4720,.vote 6 7),(4118,.vote 7 8),(403,.successor 1),(146,.wait 4 5 4),(2174,.both 6 7),(3478,.nested 7 8),(5811,.late 3 9)],0x1000000059cd43c21000000056cd72de100000004fced7c41000000046c8edc0100000003c6b220c10000000357c0e7610000000355cfafa100000003200d7aa100000003e951934100000003210cda41000000024cb826c1000000021f92f2e100000001d2c16be1000000019080a5c100000001bd0f9841000000014dcb757100000000857ece01000000021615c241000000019090704100000000858309c100000000c84e29e100000000858a5cc1000000000000000,0x180008240002000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,47],⟨[0,1,2,3],[5]⟩⟩,[(55376,.vote 0 1),(22739,.vote 3 4),(4590,.vote 4 5),(4968,.vote 6 7),(3545,.vote 7 8),(111,.wait 4 5 4),(1644,.both 6 7),(2631,.nested 7 8),(4396,.late 5 9)],0x1000000045584b26100000003d7732c410000000315369d6100000002db50200100000002f458e48100000002a8c9a181000000025d3a5e8100000002f58ee501000000025e05a18100000001f83e4f0100000001acaf0c0100000001611fc901000000012f0408010000000150ab0ea100000000fc7930e10000000064fe7e010000000194142c01000000012f0a27810000000065070c010000000097828e010000000064fc0f81000000000000000,0x180024000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,47],⟨[0,1,2,3,5],[]⟩⟩,[(1754,.height 8),(66408,.vote 0 1),(21773,.vote 3 4),(5042,.vote 4 5),(1916,.vote 6 7),(1357,.vote 7 8),(45,.both 4 5),(656,.both 6 7),(1049,.nested 7 8)],0x10000000188bed7d100000001562f439100000001243108b1000000012dc95d51000000010fa8f65100000000f1d13c01000000012e458ce100000000f1d2770100000000c93ce55100000000ab1c7e51000000008d1450e10000000078eef98100000000866456510000000064cb8401000000002857260100000000a11487e10000000078cd0501000000002840ad81000000003c72d62100000000284baa01000000000000000,0x40400000118000,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,63],⟨[0,1,2],[3]⟩⟩,[(36576,.vote 0 1),(33937,.vote 3 4),(11270,.vote 6 7),(4594,.vote 7 8),(62,.successor 1),(2395,.both 6 7),(4462,.both 7 8),(6705,.late 3 9)],0x1000000069c6f6061000000063b942a0100000005dd7d8a61000000052134db6100000004615ff86100000003d4645191000000041acb5c5100000003a6946251000000043281f6610000000372ad136100000002ae2c4f1100000002949b3071000000021cd8027100000001b955fc2100000001e60f0971000000016fc8a3c100000000931c80c100000001b957912100000000931cfaa100000000931d9be1000000000000000,0x8001201400010000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,3,5,15,21,47,63],⟨[0,1,2,3],[5]⟩⟩,[(60595,.vote 0 1),(21803,.vote 3 4),(5801,.vote 6 7),(2822,.vote 7 8),(1586,.both 6 7),(2954,.both 7 8),(4439,.late 5 9)],0x100000004635ea6c100000003e45e71c1000000032122832100000002e65e07c1000000030df39b6100000002bc539c61000000026ab39d6100000002c75a900100000002485a5b010000000209479c2100000001b7a79d210000000166079e21000000012429de010000000141d664a100000000f385bc61000000006165624100000001242a344100000000615f198100000000616c0141000000000000000,0x80004800000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,63],⟨[0,1,2,3,5],[]⟩⟩,[(769,.height 6),(769,.height 7),(769,.height 8),(70778,.vote 0 1),(22006,.vote 3 4),(3574,.vote 6 7),(1337,.vote 7 8)],0x100000001fa07750100000001b8067c010000000176058301000000018c05d60100000001600530010000000134048a01000000014a04dd01000000010803e401000000010803e40100000000dc033e0100000000b0029801000000008401f201000000009a024501000000006e019f01000000002c00a601000000008401f201000000002c00a601000000002c00a601000000000000000,0x20200000a00000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,85],⟨[0,1,2],[3]⟩⟩,[(53248,.vote 3 4),(9140,.vote 5 6),(15101,.vote 6 7),(6253,.late 3 8),(10010,.late 3 9),(4369,.slope 1 2),(1879,.slope 7 8)],0x10000000e16556f810000000f4ed761610000000d7d8a72010000000c005862c10000000b290da3c10000000c02e2fff10000000b1a328a0100000009ba1eb4010000000809ad23010000000638635e0100000007211991c100000006386ab101000000054fc225010000000404d2e80100000003a284e40100000002b9e3ab0100000001d1427201000000048b4de66100000003a2a2300100000002b9f9a40100000001d1511801000000000000000,0x4040000080000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,85],⟨[0,1,2,3],[5]⟩⟩,[(52686,.vote 0 1),(19903,.vote 3 4),(12189,.vote 5 6),(8625,.vote 6 7),(3299,.late 5 8),(3299,.late 5 9)],0x100000006a2eec20100000005e62990010000000580be0bc10000000529645e0100000005e62990010000000529645e01000000046c9f2c0100000003afd9fa0100000002f314c801000000035177610100000002f314c80100000002753bfc0100000001d7ecfd0100000001798a6401000000011b27cb0100000000bcc5320100000001d7ecfd0100000001798a6401000000011b27cb0100000000bcc53201000000000000000,0x1208048400000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,85],⟨[0,1,2,3,5],[]⟩⟩,[(1255,.height 7),(1255,.height 8),(67866,.vote 0 1),(26156,.vote 3 4),(120,.vote 5 6),(3348,.vote 6 7)],0x10000000224e3230100000001dd1359010000000195438f010000000195438f0100000001715baa01000000014d73c50100000001670ef201000000011f3f28010000000143270d01000000011f3f280100000000ef5f4c0100000000b3877901000000008f9f9401000000006bb7af010000000047cfca0100000000b3877901000000008f9f9401000000006bb7af010000000047cfca01000000000000000,0x38010300081000c000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,87],⟨[0,1,2],[]⟩⟩,[(592,.height 7),(2091,.height 8),(67178,.vote 0 1),(28014,.vote 3 4),(122,.vote 5 6),(1889,.vote 6 7),(114,.vote 7 8)],0x1000000026065830100000002606583010000000213a2a20100000001c6dfc101000000017a1ce001000000018b0cd001000000013e49ef01000000012d59ff01000000015eb446010000000111f165010000000133d1450100000000e70e640100000000d61e740100000000c4cba38100000000ef4bc40100000000b378d3010000000077a5e2010000000043bfc0010000000032cfd0010000000021dfe001000000000000000,0xc240c1204001888000028e23081c14c9032421080070000023122108c0000010000004000020,8⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,95],⟨[0,1,2],[3]⟩⟩,[(15606,.vote 0 1),(50146,.vote 3 4),(6563,.vote 5 6),(14750,.vote 6 7),(6467,.late 3 8),(6467,.late 3 9)],0x10000000d026702010000000c3b96f5c10000000b905b90010000000b09b5f5410000000997aa83410000000a57eebaf100000009b9c6d00100000008302e5081000000073a393a0100000005c82dc80100000006eec253c1000000064386ee0100000004d17b7c01000000039d1c9d0100000002e416e401000000022b112b0100000001720b7201000000022b112b0100000001720b7201000000000000000,0x2080000400000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,95],⟨[0,1,2,3],[5]⟩⟩,[(59345,.vote 0 1),(21511,.vote 3 4),(6726,.vote 5 6),(6616,.vote 6 7),(2901,.late 5 8),(2901,.late 5 9)],0x100000005d5f80e01000000052ff8f00100000004d6c9ba410000000489f9d201000000052ff8f0010000000489f9d20100000003e3fab401000000033dfb96010000000297fc7801000000037550a00100000002cf5182010000000229526401000000019efdcb01000000014bfe3c0100000000f8fead0100000000a5ff1e0100000000f8fead0100000000a5ff1e01000000000000000,0x100000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,95],⟨[0,1,2,3,5],[]⟩⟩,[(1203,.height 7),(1203,.height 8),(70945,.vote 0 1),(23879,.vote 3 4),(2771,.vote 6 7)],0x1000000020445870100000001bf6f7501000000017a99630100000001bf6f7501000000017a9963010000000135c3510100000001582e5a010000000113584801000000016f206001000000012a4a4e0100000000e5743c0100000000ac172d010000000089ac24010000000067411b010000000044d612010000000067411b010000000044d61201000000000000000,0x100400004000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,127],⟨[0,1,2],[3]⟩⟩,[(47002,.vote 0 1),(39919,.vote 3 4),(1123,.vote 6 7),(865,.late 3 8),(7682,.late 3 9),(3409,.slope 7 8)],0x100000006b126e501000000062dc5f2e100000005bc9ecc0100000004c816b30100000003d38e9a01000000043449a29100000003d38e9a0100000002df06810100000002df06810100000001ea7e680100000003502da7e100000002df06810100000001ea7e680100000000f5f64f0100000001e9018c01000000016ec1290100000000f480c60100000000f48f6c01000000000000000,0x1800000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,127],⟨[0,1,2,3],[5]⟩⟩,[(70069,.vote 0 1),(23805,.vote 3 4),(1152,.late 5 8),(3700,.late 5 9),(1274,.slope 7 8)],0x100000003cbb7c4010000000340e6a80100000002cae39681000000028aa762010000000315787e01000000028aa7620100000001ffd6460100000001ffd646010000000175052a01000000028aa7620100000001ffd646010000000175052a0100000000ea340e010000000115a2380100000000d039aa01000000008ad11c01000000008ad11c01000000000000000,0x0,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,3,5,15,21,47,127],⟨[0,1,2,3,5],[]⟩⟩,[(1043,.height 7),(1043,.height 8),(73199,.vote 0 1),(22678,.vote 3 4),(2038,.vote 6 7)],0x100000001dd72900100000001a1c43e01000000016615ec0100000001940bdf51000000015cf8a291000000012994aa01000000012a679a0100000000eeb9480100000001483ec301000000010c90710100000000d0e21f01000000009533cd0100000000775ca4010000000059857b01000000003bae5201000000003bae5201000000000000000,0x80000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,175],⟨[0,1,2],[]⟩⟩,[(5180,.height 8),(44289,.vote 0 1),(33710,.vote 3 4),(14184,.vote 6 7),(93,.successor 4),(2543,.both 6 7)],0x100000004fa7003610000000505149f61000000046e38046100000003d2091b6100000003407ece6100000003408ccc9100000002f51ad59100000002a9a8de91000000030a70bc21000000026e41d3210000000212c6403100000001c7544931000000017be252310000000135c9546100000002a182c731000000022f1be7f1000000012866e80100000000e24697310000000096e29e61000000000000000,0x14800a60006980000000100000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,191],⟨[0,1,2],[]⟩⟩,[(5335,.height 8),(44160,.vote 0 1),(33773,.vote 3 4),(13999,.vote 6 7),(2,.successor 1),(62,.both 3 4),(64,.successor 5),(2604,.both 6 7)],0x1000000052240aca100000005266b99c1000000048d9cf2c100000003f0d5cde1000000035bef5341000000036a2d97a1000000031a42a3c100000002ca3b21410000000313396141000000027fb4df81000000022a4b0e2100000001da57f181000000018a5897c1000000013c31b681000000031fe7abe1000000024587f5e10000000131456a01000000009ff42781000000000000000,0x90014c000d3000000002000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47,255],⟨[0,1,2],[]⟩⟩,[(3822,.height 8),(51739,.vote 0 1),(30651,.vote 3 4),(13789,.vote 6 7)],0x100000004457ba40100000004457ba40100000003d8227a01000000036ac9500100000002fd702601000000036ac9500100000002fd702601000000029016fc01000000029016fc010000000222bdd201000000029016fc010000000222bdd20100000001b564a80100000001480b7e0100000001b564a80100000001480b7e0100000000dab25401000000000000000,0x200002000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,63],⟨[0,1,2],[3]⟩⟩,[(56384,.vote 0 1),(32934,.vote 3 4),(4741,.vote 6 7),(679,.successor 1),(283,.both 3 4),(2302,.late 3 7),(2677,.late 3 8)],0x100000003faa380b100000003f6bd9381000000037a8b83a10000000307e006f100000002821dd7e100000002662379b100000002245221c10000000202ab5f01000000023586e8e100000001b6147001000000015eb9c3d1000000011ce3a5e100000000e5c4cd0100000000992dde010000000083b8b401000000000000000,0x40212220080060000000020,7⟩,
  ⟨⟨[0,0,1,3,5,15,21,63],⟨[0,1,2,3],[5]⟩⟩,[(69212,.vote 0 1),(23770,.vote 3 4),(3510,.vote 6 7),(1146,.late 5 7),(2362,.late 5 8)],0x10000000324eb920100000002c08e3601000000022644aa8100000001f7d37e01000000021a9dbe0100000001d709f001000000019376220100000001b43fb001000000014fe254010000000151e30601000000010e4f380100000000cabb6a010000000087279c010000000041931c01000000000000000,0x1800000000000006,8⟩,
  ⟨⟨[0,0,1,3,5,15,21,63],⟨[0,1,2,3,5],[]⟩⟩,[(1165,.height 6),(1165,.height 7),(74749,.vote 0 1),(21212,.vote 3 4),(1710,.vote 6 7)],0x100000001b14d4b01000000016ea3dd01000000012bfa6f01000000012bfa6f01000000010aa5b80100000000e9510101000000010aa5b80100000000c7fc4a0100000000a6a79301000000008552dc010000000063fe25010000000042a96e010000000042a96e01000000000000000,0xa6fe003f000000,13⟩,
  ⟨⟨[0,0,1,3,5,15,21,85],⟨[0,1,2],[]⟩⟩,[(8306,.height 7),(46823,.vote 0 1),(40685,.vote 3 4),(21,.both 3 4),(21,.successor 4),(310,.both 5 6),(2,.slope 1 2),(3833,.slope 5 6)],0x100000005c0bffa7100000005c4e1b58100000004d687a48100000003e580be5100000002f9e0e24100000002f9f1d9b10000000282b3c7f1000000020b8d8121000000025316d00100000001dbf28dc100000004a6652cf1000000042f2a7321000000037c0d343100000001db45ec0100000001dcbddcf1000000016589d30100000000ee5e3dc1000000000000000,0x7101000c00000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,87],⟨[0,1,2],[]⟩⟩,[(6925,.height 7),(47787,.vote 0 1),(36432,.vote 3 4),(546,.vote 4 5),(1385,.successor 4),(2770,.successor 6),(4155,.slope 5 6)],0x1000000047d213f01000000051ba16b01000000042de1290100000002f0e0d101000000025260a50100000002c940c60100000001db8084010000000164a0630100000001db8084010000000164a063010000000406411e01000000031880dc01000000025260a50100000000edc042010000000164a0630100000000edc04201000000000000000,0xe204030000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,95],⟨[0,1,2],[]⟩⟩,[(5788,.height 7),(54223,.vote 0 1),(32767,.vote 3 4),(276,.vote 4 5),(1158,.successor 4),(2315,.successor 6),(3473,.slope 5 6)],0x100000003c07206010000000444f7ce01000000037e3dc801000000027540de0100000001f0c9bc01000000028cdd70b100000001dcdd2601000000012a086301000000018d6cb901000000012a086301000000037e451b0100000002b78b150100000001f0d10f0100000000c6ba060100000000c6ba0601000000000000000,0x180420000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,127],⟨[0,1,2],[]⟩⟩,[(6495,.height 7),(55743,.vote 0 1),(35289,.vote 3 4),(2472,.vote 5 6)],0x100000005ce96680100000005ce9668010000000514c39b0100000004a1aa460100000003e7d7790100000004fa121c01000000042e90f101000000035161680100000002e74b3401000000022d78670100000003a11e010100000002e74b3401000000022d7867010000000173a59a01000000000000000,0x200080000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,3],⟨[0,1,2],[]⟩⟩,[(5724,.height 7),(61263,.vote 0 1),(20756,.vote 3 4),(6400,.vote 6 7),(144,.both 3 4),(144,.successor 4),(2098,.both 5 6),(3472,.nested 6 7)],0x100000004fb7fa94100000004d67e66410000000447714e4100000003dfd324c100000003302e346100000003b665acc100000003302e3461000000028454d72100000002037b2aa1000000018297d14100000001ad94e68100000001422a6b910000000080dc480100000002b7a065410000000244002e41000000021cd028c100000001ad995c6100000001ad995c6100000001422e232100000000c15476a10000000080df414100000000c15476a10000000080df4141000000000000000,0x1000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,3,5,15,23,5],⟨[0,1,2],[]⟩⟩,[(4717,.height 7),(52899,.vote 0 1),(26317,.vote 3 4),(11350,.vote 6 7),(2,.both 5 6),(2903,.nested 6 7),(1812,.slope 5 6)],0x10000000353904e7100000003a69f9711000000030ae7b2d10000000245a7a07100000001d377ea510000000229f2fbe1000000018e3c2b410000000137c00611000000019f429e61000000013771efc10000000159ffa7810000000103815b110000000067cc440100000001d387db41000000016bb61901000000009c12948100000000cff46801000000006823b961000000003440d241000000009bc3f4610000000067d967c1000000009bb379a10000000067ce6b41000000000000000,0x2040c12060608000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,23,7],⟨[0,1,2],[]⟩⟩,[(4404,.height 7),(59212,.vote 0 1),(23394,.vote 3 4),(8586,.vote 6 7),(2710,.nested 6 7),(1694,.slope 5 6)],0x1000000031ac37901000000034187ca0100000002d6ea1681000000021ec3c10100000001b4260d8100000001de28728100000001738abf010000000122c409010000000183aed3810000000122c4090100000001431ad80100000000f25422010000000060ee7401000000015330468100000000915ab1810000000060e7210100000000306fe70100000000915ab1810000000060e72101000000009165ae010000000060ee7401000000000000000,0x204083c000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,11],⟨[0,1,2],[]⟩⟩,[(195,.height 5),(195,.height 6),(2491,.height 7),(59001,.vote 0 1),(24469,.vote 3 4),(13649,.vote 6 7)],0x1000000029368980100000002936898010000000240fb850100000001ee8e7201000000019c215f0100000001e8fa390100000001968d26010000000149b44c01000000017513d00100000001283af60100000000f1b3000100000000a4da2601000000008e894201000000003059ee010000000025317c01000000001be51d010000000010bcab01000000000b287201000000000b287201000000000000000,0x843867885e1c30001080c29e684ee00000a41059e1e3c0ffffffffff3ffffffff3ffffffe7fffff9ffffbbd00b000fff3f7a820fffffe7ffe7fbb387380efeffefffdffffdfffffffff9ffffffff3ffffffcffffffcfffffe7ffffcfbe00c003fffffffffcffffffffe7ffffffcffffff3ffff9fffedf401bfffffffff3fffffffcffffffe7fffff3ffffb7981101fefffbffff7ffffff7ffffffefffffffeffffffff7fffffffe7ffffffe7ffffff9ffffff3fffff9efc01002fbfffffffffff3fffffffffe7ffffffff9fffffffcffffffcfffffcfffff5fb00f7ffffffffe7fffffffcfffffff3fffffbb9000ffbffdfffffffffffffcffffffffffffcfffffffffff9fffffffffe7ffffffff3fffffff9ffffffe7fffffd7f40000ffeffff7ffffdfffffffdffffffff7fffffffeffffffffefffffffffcffffffff9fffffffcfffffff3ffffff3df805c00ef00f8000,61⟩,
  ⟨⟨[0,0,1,3,5,15,23,15],⟨[0,1,2],[3]⟩⟩,[(49462,.vote 0 1),(26452,.vote 3 4),(14147,.vote 6 7),(148,.successor 4),(1329,.both 5 6),(2698,.both 6 7),(5718,.late 3 8),(45,.slope 5 6)],0x100000004e7eac681000000049a9c1241000000044aacde8100000003d5efe881000000033f0bdd71000000034ce9e111000000030dea8041000000029bb5ef81000000024ab9699100000001c4887e6100000001c4b2f161000000014f742e5100000000b8271c4100000001169688b100000000cf5428e1000000007e57a2f100000000543a45e1000000005435d5a1000000000000000,0x82040020100800030000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,23,15],⟨[0,1,2,3],[5]⟩⟩,[(66357,.vote 0 1),(18727,.vote 3 4),(5687,.vote 6 7),(169,.successor 4),(1547,.both 5 6),(3039,.both 6 7),(4476,.late 5 8)],0x1000000039946fb31000000031461fc3100000002868c94d10000000259c5467100000002b4965351000000024301b27100000001db09a711000000017c0e3711000000011d00ff01000000013945503100000000ed8aa051000000005f01c661000000013cbff35100000000ed853721000000008e89c721000000005efd7241000000005f06b9e1000000000000000,0x1000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,3,5,15,23,15],⟨[0,1,2,3,5],[]⟩⟩,[(980,.height 5),(980,.height 6),(980,.height 7),(80552,.vote 0 1),(11735,.vote 3 4),(2184,.vote 5 6),(2588,.vote 6 7)],0x100000001dca57c0100000001dca57c01000000018888480100000001f8af380100000001a4920401000000015074d00100000000e04de00100000000a83a680100000000c4442401000000008c30ac01000000003813780100000000c444240100000000a83a680100000000541d340100000000381378010000000038137801000000000000000,0x4000f80,10⟩,
  ⟨⟨[0,0,1,3,5,15,23,21],⟨[0,1,2],[]⟩⟩,[(4129,.height 7),(61010,.vote 0 1),(27004,.vote 3 4),(1241,.vote 4 5),(2487,.vote 6 7),(2541,.nested 6 7),(1588,.slope 5 6)],0x100000002d6f6e7c100000002d6f6e7c10000000260d534c100000001eab381c1000000017491cec100000001e4a3fe41000000015c55958100000001109cd181000000014722f2c100000001109cd181000000012ee3100100000000e32a4c01000000005addb80100000000b5c0ee41000000005ae16181000000002d728581000000005ae1618100000000884c9401000000005addb801000000000000000,0x1814308a02000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,23],⟨[0,1,2],[]⟩⟩,[(4213,.height 7),(65447,.vote 0 1),(23138,.vote 3 4),(2989,.vote 6 7),(2593,.nested 6 7),(1621,.slope 5 6)],0x100000002e5af374100000002e5af3741000000026d26484100000001f49d5941000000017c146a4100000001c95c59c100000001635f57810000000116176801000000014db784c100000001161b11810000000135186b0100000000e7d07b81000000005cb27801000000005cb62181000000002e559281000000005cb62181000000008b21ad01000000005cc11e01000000000000000,0x310100000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,31],⟨[0,1,2],[]⟩⟩,[(1173,.height 6),(2143,.height 7),(65462,.vote 0 1),(25753,.vote 3 4),(47,.vote 4 5),(4834,.vote 6 7),(587,.slope 5 6)],0x100000002a30ef10100000002a30ef10100000002442fd50100000001e550b9010000000186719d0100000001d48cbb010000000175ad9f0100000001279281010000000164dafb010000000116c73001000000010be7fc0100000000bdccde01000000007a9f9a010000000010bcab01000000002187fc01000000002196a201000000000000000,0x1824148000e068a0c000c0a0000010,8⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,3],⟨[0,1,2],[]⟩⟩,[(11435,.height 8),(25842,.vote 0 1),(12270,.vote 3 4),(12164,.vote 6 7),(26854,.vote 7 8),(158,.successor 4),(4289,.both 6 7),(6988,.nested 7 8)],0x10000000ce2a156a10000000c90bf6ca10000000b770d2aa100000009f059a2a1000000087bbb02a100000009041d8fa100000007fc7aa77100000006fe0c607100000007a16052e1000000061aaccae10000000501339bd10000000402c554d1000000030d5bf3a100000003502b43c1000000027c181d8100000000fe759a01000000076b1a87a1000000067ec128a10000000577486da10000000481e49aa10000000402a43f71000000038370c5710000000426c4b7e1000000031f4bfce10000000205d2cdd100000001869f53d1000000011070bfa1000000017daad8d100000000fe6a7da1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,5],⟨[0,1,2],[]⟩⟩,[(9533,.height 8),(36588,.vote 3 4),(18602,.vote 6 7),(26711,.vote 7 8),(118,.successor 4),(3213,.both 6 7),(5235,.nested 7 8)],0x10000000a419000610000000ae4d7516100000009ab47b62100000008201472610000000738287fa10000000804ea19e100000006d8dcaa3100000005fe9a07f10000000678ec7ba100000005389c5c610000000465bb2c91000000038b788a5100000002b7f78fa100000002ce578fc10000000221ae026100000000f5eefc01000000059c34e76100000004dd9cca2100000003606c8fa100000003b236abe1000000030120ba3100000002a1d595f1000000031c2809a10000000256cf68610000000183ee38910000000124a3145100000000cc1997a1000000011de80e9100000000be9c3921000000000000000,0x1000000000240000000010000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,7],⟨[0,1,2],[]⟩⟩,[(6273,.height 8),(31072,.vote 0 1),(30906,.vote 3 4),(12122,.vote 6 7),(13353,.vote 7 8),(86,.successor 4),(2353,.both 6 7),(3834,.nested 7 8)],0x100000006a3dbff2100000006e48c0e21000000064a099ca1000000053cea592100000004a753aba100000004f236d021000000046192d37100000003d5ff9ff1000000042f8b3b610000000359447ee100000002becf08d100000002333bd55100000001ac9b52a100000001d13d07c1000000015cf82901000000008b8f8a0100000003903beaa100000002791583a1000000023354ab7100000001ed893cf1000000024714d86100000001b695e0e1000000011c206ad100000000d654fc5100000000957c3ea100000000d15e3bd1000000008b9d63a1000000000000000,0x4009000090000000100000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,11],⟨[0,1,2],[]⟩⟩,[(3872,.height 8),(65338,.vote 0 1),(15283,.vote 3 4),(4448,.vote 6 7),(7133,.vote 7 8),(54,.successor 4),(54,.successor 5),(1469,.both 6 7),(2350,.nested 7 8)],0x10000000439f1bb61000000043567032100000003c51421210000000360edb3a100000002e46e5d2100000002d9967c21000000026f716cb10000000261c0c931000000028d52f1e1000000020aa59361000000018ecc1391000000015c66771100000001054bac21000000012266fbc100000000d9cb17e1000000005716ec0100000001d9068da1000000018812ad210000000130f08f31000000015c82b7e1000000010560cf610000000082ad291100000000571dd4210000000082b825910000000057252721000000000000000,0x400000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,3,5,15,23,47,15],⟨[0,1,2],[]⟩⟩,[(3118,.height 8),(61907,.vote 0 1),(20492,.vote 3 4),(5431,.vote 6 7),(5890,.vote 7 8),(43,.successor 4),(43,.successor 5),(1183,.both 6 7),(1892,.nested 7 8)],0x1000000034fcdd96100000003637ce96100000003090d0e61000000029d64056100000002542d5861000000024b90c16100000001f613a09100000001eb012791000000020e29882100000001a4f66121000000014125fe3100000001188ced3100000000d2743a6100000000e9e0904100000000af72dd71000000004626fc01000000013b91686100000000f578b5910000000118a1162100000000d2816d2100000000692b773100000000462642610000000069417031000000004634e861000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,21],⟨[0,1,2],[]⟩⟩,[(1461,.height 6),(1461,.height 7),(1461,.height 8),(59256,.vote 0 1),(26711,.vote 3 4),(5803,.vote 6 7),(3846,.vote 7 8)],0x1000000043ec9c601000000043ec9c60100000003c163b9010000000343fdac0100000002c6979f01000000031a30fd01000000029ccaf00100000002493192010000000272fe410100000001f598340100000001a1fed601000000014e65780100000000facc1a01000000012498c90100000000d0ff6b010000000053995e0100000001a1fed601000000014e657801000000012498c90100000000facc1a0100000000a732bc01000000007d660d010000000053995e010000000053995e01000000000000000,0x200000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,23],⟨[0,1,2],[]⟩⟩,[(1607,.height 6),(1607,.height 7),(1607,.height 8),(57899,.vote 0 1),(28192,.vote 3 4),(5892,.vote 6 7),(3196,.vote 7 8)],0x100000004ab64820100000004ab64820100000004217673010000000397886401000000030d9a550100000003698e5f0100000002dfa050010000000283ac460100000002b1a64b010000000227b83c0100000001cbc43201000000016fd028010000000113dc1e010000000141d6230100000000e5e21901000000005bf40a01000000016fd028010000000141d623010000000113dc1e0100000000b7e814010000000089ee0f01000000005bf40a01000000005bf40a01000000000000000,0x440000480000400000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,31],⟨[0,1,2],[]⟩⟩,[(1110,.height 6),(1110,.height 7),(1110,.height 8),(64507,.vote 0 1),(24443,.vote 3 4),(5108,.vote 6 7),(2612,.vote 7 8)],0x10000000339b0f4010000000339b0f40100000002da6b4e01000000027b25a801000000021be00201000000025b63c60100000001fc1e200100000001bc9a5c0100000001dc5c3e01000000017d169801000000013d92d40100000000fe0f100100000000be8b4c0100000000de4d2e01000000009ec96a01000000003f83c40100000000de4d2e0100000000be8b4c01000000005f45a601000000003f83c401000000003f83c401000000000000000,0x4048000001012000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,47],⟨[0,1,2],[3]⟩⟩,[(48736,.vote 0 1),(24324,.vote 3 4),(8915,.vote 6 7),(5609,.vote 7 8),(156,.wait 4 5 4),(2325,.both 6 7),(3720,.nested 7 8),(6216,.late 3 9)],0x1000000061f405da100000005c160bca1000000056eaa8b2100000004bb91ada1000000040a258221000000040bb1a32100000003c2c0d0310000000357e4db31000000042f206d610000000358ea0e61000000025e380c1100000001f35c171100000001ac75da2100000001dc0ba04100000001650c30a1000000008ed28001000000023b3fad6100000001ac728e61000000008ed0da2100000000d6358c11000000008ed0da21000000000000000,0x2000000240000000000000880000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,47],⟨[0,1,2,3],[5]⟩⟩,[(67792,.vote 0 1),(13300,.vote 3 4),(4190,.vote 6 7),(3910,.vote 7 8),(139,.both 4 5),(2023,.both 6 7),(3237,.nested 7 8),(5409,.late 5 9)],0x10000000556134d8100000004bb07c69100000003cbf708710000000384f0b8b100000003d8215c1100000003459bc4c100000002e996839100000003a41dc5c100000002e9ac2921000000020f8c6b6100000001b2f182510000000174d858e1000000019e475d710000000136af5931000000007c48680100000001f12059c10000000174d2f121000000007c4788e100000000ba6d8391000000007c43df61000000000000000,0x500000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,47],⟨[0,1,2,3,5],[]⟩⟩,[(2305,.height 8),(78664,.vote 0 1),(13278,.vote 3 4),(1786,.vote 6 7),(1666,.vote 7 8),(59,.both 4 5),(862,.both 6 7),(1380,.nested 7 8)],0x10000000204105f3100000001c19f0071000000017fec335100000001a36617b10000000164f3f011000000013dba80e1000000018d30c621000000013dbfd04100000000e0cf775100000000b9568241000000009edd4ac100000000b07740b10000000084590c710000000034edce0100000000d3f07521000000009ef66641000000003501aec1000000004f6c40410000000034f308c1000000000000000,0x280000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,63],⟨[0,1,2],[3]⟩⟩,[(37949,.vote 0 1),(33534,.vote 3 4),(10812,.vote 6 7),(4484,.vote 7 8),(2335,.both 6 7),(4350,.both 7 8),(6536,.late 3 9)],0x100000006760c1ee100000006119493e100000005bb0d06e100000005000deee100000004450ed6e10000000458c856e1000000040729ca11000000038ef8bf1100000004176436e1000000035c651ee100000002875999b1000000020f288eb100000001ae2bfca100000001d9cce151000000016682d2e1000000008f60f4c100000001ae4240a1000000008f6a1321000000008f6e1a61000000000000000,0x8048050000400000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,63],⟨[0,1,2,3],[5]⟩⟩,[(58579,.vote 0 1),(21244,.vote 3 4),(6534,.vote 6 7),(3313,.vote 7 8),(1824,.both 6 7),(3399,.both 7 8),(5107,.late 5 9)],0x1000000050c736fc1000000047a56a6c10000000399b985a100000003561d14c100000003b40a7dc10000000325c39ec100000002c7d635c100000003326a07e100000002a04d3ee100000001f9de38c1000000019bf0cfc1000000015024e2210000000172278a0100000001181618b10000000070071961000000015037f2c1000000007016af6100000000700a9401000000000000000,0x140000800000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,63],⟨[0,1,2,3,5],[]⟩⟩,[(922,.height 6),(922,.height 7),(922,.height 8),(69010,.vote 0 1),(22136,.vote 3 4),(4388,.vote 6 7),(1701,.vote 7 8)],0x1000000025eb56201000000020f92980100000001c06fce0100000001f531aa0100000001a60ee00100000001714d0401000000018badf201000000013c8b28010000000107c94c0100000000d3077001000000009e45940100000000b8a682010000000083e4a6010000000034c1dc01000000009e4594010000000034c1dc010000000034c1dc01000000000000000,0x4400400400,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,3,5,15,23,47,87],⟨[0,1,2],[]⟩⟩,[(6,.height 7),(2570,.height 8),(61682,.vote 0 1),(24048,.vote 3 4),(389,.vote 5 6),(6197,.vote 6 7),(5107,.vote 7 8)],0x1000000032a5b2c01000000032a5b2c0100000002e0a7fc0100000002a215eb01000000025862bb0100000002ad370a01000000026383da010000000214401a8100000002038e6c0100000001b9db3c0100000001b9db3c010000000170280c01000000012674dc0100000001261cf80100000000dc95ba0100000000930e7c010000000000afc801000000000083d601000000000057e401000000000000000,0x20808000200000021108420110008034504800000840500008000,8⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,95],⟨[0,1,2],[]⟩⟩,[(452,.height 7),(2242,.height 8),(67827,.vote 0 1),(28296,.vote 3 4),(19,.vote 5 6),(1165,.vote 6 7)],0x10000000243f53d010000000243f53d0100000001f6e1cb0100000001a9ce5901000000015cbae70100000001a9ce5901000000015cbae701000000010fa77501000000014e2ae0010000000101176e01000000010e05fa0100000000c0f2880100000000b403fc01000000010093980100000000c06eb201000000008049cc010000000026cba4010000000019dd1801000000000000000,0x2392062408003108800008e4610394c9019210840038000000c910810000000000000000080,8⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,127],⟨[0,1,2],[3]⟩⟩,[(49942,.vote 0 1),(38048,.vote 3 4),(1126,.vote 6 7),(778,.late 3 8),(6996,.late 3 9),(3109,.slope 7 8)],0x10000000614ff4f01000000059d8029c1000000053694d50100000004582a5b010000000379bfe10100000003e0ab35c10000000379bfe101000000029b556701000000029b55670100000001bceaed01000000029b55670100000001bceaed0100000000de80730100000001bcd4f401000000014d9fb70100000000de6a7a0100000000de6a7a01000000000000000,0x60000010000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,127],⟨[0,1,2,3],[5]⟩⟩,[(69643,.vote 0 1),(23454,.vote 3 4),(1394,.late 5 8),(4137,.late 5 9),(1372,.slope 7 8)],0x10000000453a5210100000003b566e001000000033a7226e100000002f138b501000000038f76f60100000002f138b5010000000252fa74010000000252fa740100000001b4bc33010000000252fa740100000001b4bc330100000001167df201000000013c6ddc0100000000ed526501000000009e36ee01000000009e459401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,127],⟨[0,1,2,3,5],[]⟩⟩,[(1274,.height 7),(1274,.height 8),(72850,.vote 0 1),(22112,.vote 3 4),(2491,.vote 6 7)],0x1000000024730e00100000001fe4ac40100000001b564a80100000001f32dd46100000001aa47b861000000016b840f01000000016c7e8c01000000012398700100000001480b7e0100000000ff25620100000000b63f46010000000091cc3801000000006d592a010000000048e61c010000000048e61c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,175],⟨[0,1,2],[]⟩⟩,[(5255,.height 8),(44347,.vote 0 1),(33663,.vote 3 4),(14060,.vote 6 7),(95,.successor 4),(2580,.both 6 7)],0x1000000050ce006810000000517bf3a81000000047eaea88100000003e02e7c81000000034c8d8481000000038e36998100000003000285c100000002b37a3cc10000000315b8cc81000000027738a08100000001cde6cd4100000001815e8441000000013a431f8100000002ab58414100000002372bdca1000000012cb18a0100000000e596254100000000990b2681000000000000000,0x100298001a60000000040000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,191],⟨[0,1,2],[]⟩⟩,[(4560,.height 8),(48606,.vote 0 1),(30217,.vote 3 4),(10416,.vote 6 7),(886,.both 3 4),(951,.successor 5),(2658,.both 6 7),(1707,.successor 7)],0x1000000044ad5ebe10000000484fb6481000000040284f48100000003422f202100000002f6243d0100000003730756e100000002deab7c61000000028d07f1e100000002a48ee081000000023b6fecc10000000198246961000000014682a4a100000000f4e54e41000000020142ebb1000000019826a09100000000a33ffe0100000000a3454f41000000000000000,0x40298006b0000004000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47,255],⟨[0,1,2],[]⟩⟩,[(3988,.height 8),(51206,.vote 0 1),(30716,.vote 3 4),(14090,.vote 6 7)],0x10000000474f9d8010000000474f9d8010000000402e0dc010000000390c7e001000000031eaee4010000000390c7e001000000031eaee40100000002ac95e80100000002ac95e801000000023a7cec01000000023a7cec0100000001c863f00100000001564af40100000001c863f00100000001564af40100000000e431f801000000000000000,0x20000800000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,63],⟨[0,1,2],[3]⟩⟩,[(57210,.vote 0 1),(32100,.vote 3 4),(4837,.vote 6 7),(2927,.late 3 7),(2927,.late 3 8)],0x100000004e821d301000000048e25fdc10000000440a5d901000000039929df0100000002f1ade50100000002eb700cc1000000029defe801000000024a31eb01000000029defe80100000001f673ee01000000014ef7f40100000000fb39f70100000000a77bfa0100000000a77bfa01000000000000000,0x42000400000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,63],⟨[0,1,2,3],[5]⟩⟩,[(71302,.vote 0 1),(21764,.vote 3 4),(2702,.vote 6 7),(2116,.late 5 7),(2116,.late 5 8)],0x1000000038c16b4010000000313029c010000000258e159010000000220da6c01000000025d64780100000001e450600100000001a7c6540100000001e4506001000000016b3c480100000000f228300100000000b59e240100000000791418010000000079141801000000000000000,0x4000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,63],⟨[0,1,2,3,5],[]⟩⟩,[(1422,.height 6),(1422,.height 7),(73859,.vote 0 1),(21132,.vote 3 4),(2164,.vote 6 7)],0x10000000210e3820100000001bf856e01000000016e275a010000000196d664010000000145785001000000011cc94601000000014578500100000000f41a3c0100000000a2bc2801000000007a0d1e0100000000515e140100000000515e1401000000000000000,0x80,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,87],⟨[0,1,2],[]⟩⟩,[(6476,.height 7),(52618,.vote 0 1),(32944,.vote 3 4),(192,.vote 4 5),(1295,.successor 4),(2590,.successor 6),(3885,.slope 5 6)],0x10000000432a84e0100000004c6dbc20100000003e887410100000002c0190601000000022bde3f010000000206d1620100000001bcb05501000000014d89be0100000001bcb7a801000000014d89be0100000002e5173d01000000022bd3428100000000de5bd401000000014d73c50100000000de4d2e01000000000000000,0xc0110000,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,95],⟨[0,1,2],[]⟩⟩,[(5595,.height 7),(56022,.vote 0 1),(31670,.vote 3 4),(1119,.successor 4),(2238,.successor 6),(3357,.slope 5 6)],0x100000003a06e390100000004207d6d010000000360669f01000000026048370100000001e0390301000000020d0b220100000001cd038801000000012022350100000001802d9c01000000012022350100000002a04fd10100000001e039030100000000c016ce0100000000c016ce01000000000000000,0x60000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,3,5,15,23,127],⟨[0,1,2],[]⟩⟩,[(6126,.height 7),(58206,.vote 0 1),(33444,.vote 3 4),(2224,.vote 5 6)],0x1000000057a215001000000057a21500100000004cadd2601000000045b3a0c0100000003abf5e201000000049adb1c0100000003eb96f201000000031c82400100000002bd10a801000000020dcc7e0100000002bd10a801000000020dcc7e01000000015e885401000000000000000,0x80080000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,3],⟨[0,1,2],[]⟩⟩,[(7914,.height 7),(61993,.vote 0 1),(7989,.vote 5 6),(14298,.vote 6 7),(108,.successor 4),(2928,.both 5 6),(4771,.nested 6 7)],0x100000006ec64e7c100000006afde854100000005ec7b998100000005e64d918100000004eb00fc4100000005e96b4b01000000052c3667410000000437120d0100000002cf6ad5c1000000021b87808100000001c19fe80100000000b3d80a0100000003c318bac1000000031d1b71810000000316ed698100000002758cd94100000002b6c24441000000021b89ef01000000010dcebcc100000000b3d76c8100000000b3db1601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,3],⟨[0,1,2],[]⟩⟩,[(17612,.height 8),(33887,.vote 6 7),(21697,.vote 7 8),(190,.successor 4),(5171,.both 5 6),(8425,.nested 6 7),(13019,.both 7 8)],0x100000010d2634fe10000001177c84d910000000f43c86e410000000e7d2848410000000cd1d815710000000f0a00f0510000000cdb4bc3910000000a8b94f5d1000000094deebaf100000007718b59c10000000633fe54a100000003b8c295a100000009fba2d1910000000860de6bc100000006d2c4b66100000008a8dc63b10000000718f731e1000000059530edb100000004229933d10000000319f301d1000000031a00bd71000000013d914fe10000000a9e8cc08100000009aeba86d100000008e81a60d100000007db92d5f100000007e50684110000000634185e4100000004f672236100000003b8d76a21000000031a130cf1000000013d9ff5e100000005570aaa410000000422b2f451000000042c26a271000000031a08779100000001dc623cb1000000013d977e61000000013da27ae1000000000000000,0x3dd6000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,5],⟨[0,1,2],[]⟩⟩,[(20721,.height 8),(30329,.vote 6 7),(18030,.vote 7 8),(235,.successor 4),(6404,.both 5 6),(10434,.nested 6 7),(13847,.nested 7 8)],0x1000000143ad29eb100000015efd801d100000012e7d4db41000000116f943ec10000000fe09b9ac100000012e421eac10000000fec5a22010000000d0f8147c10000000b8615c201000000093818f88100000007aec53cc1000000049c0b10810000000c4cb358510000000a605949c10000000873514b610000000ab48f3d8100000008ca56b80100000006ea13a101000000051f15e18100000003d758f36100000003d7621b210000000189555c010000000e412d35d10000000bfdd4bd4100000009bb462ac10000000bfa21ccc100000009c704b20100000007aed685c100000006256b0001000000049c18e48100000003d76fd6c10000000189605881000000081babd3d1000000069d038781000000051f2521410000000699509701000000052ae3a88100000003d765a881000000024dfa22c1000000018958338100000001895f8681000000000000000,0xed00000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,7],⟨[0,1,2],[]⟩⟩,[(16565,.height 8),(39166,.vote 6 7),(19058,.vote 7 8),(179,.successor 4),(4863,.both 5 6),(7924,.nested 6 7),(12245,.both 7 8)],0x10000000f953d1b31000000106df556610000000e5b7d85010000000d6d2bf4610000000c0ec42fb10000000e2517f9710000000c179c0c7100000009eb1437b100000008c06568f1000000070049370100000005d58ed2f100000003802182610000000963c65a9100000007e16c28a1000000066afc6f51000000082500bd9100000006ace49da100000005402ee15100000003e3b8457100000002eac2212100000002eac22121000000012ab0f421000000091b613a710000000764005f31000000076cd83bf100000005d5a8e14100000004aafa12810000000380365aa100000002ead470a1000000012abf9a210000000505c29f0100000003e3c190d100000003ec996d9100000002eac9dff100000001c01b1131000000012ab72661000000012ab72661000000000000000,0x1f3b60000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,11],⟨[0,1,2],[]⟩⟩,[(14453,.height 8),(7039,.vote 5 6),(38419,.vote 6 7),(18092,.vote 7 8),(156,.successor 4),(4243,.both 5 6),(6914,.nested 6 7),(10684,.both 7 8)],0x10000000e6fed85310000000f3bbae2b10000000d4298f1810000000cad3d86a10000000b4e9337910000000d6f0849510000000b8e12801100000009d56c807100000007a2ba05f1000000061bc3336100000005171a0a31000000030dd9a481000000084943ab3100000006e1b48cb1000000059989156100000007ac23a801000000064d81b18100000005172f84a10000000364c83901000000028b9263b1000000028b893bf1000000010498ff8100000007fcf48861000000072096b911000000061bea5b210000000412a287b1000000030df834e1000000028b9b8b710000000104a7a58100000003904bf5d1000000030df36aa10000000186ff69f10000000104a8e9e10000000104a196e1000000000000000,0xf826000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,5,15],⟨[0,1,2],[]⟩⟩,[(14201,.height 8),(10781,.vote 5 6),(37749,.vote 6 7),(15656,.vote 7 8),(153,.successor 4),(4169,.both 5 6),(6793,.nested 6 7),(10497,.both 7 8)],0x10000000e694016c10000000f24d89db10000000d438393210000000cad6ff4010000000b8105aeb10000000d8a79eef10000000bb1e61a610000000a00edb8410000000780ad4d5100000006008f2a4100000005007397e10000000300468ae1000000082431930100000006c2e84a4100000005807627a10000000789ed7e310000000631656b71000000050078cb210000000355a052f100000002803d62b1000000028038ced100000001001783a100000007009bde6100000006008fa9c100000004005b00a10000000300489f61000000028038ced100000001001783a100000003804991b10000000300491ee100000001802037910000000100199821000000010015eea1000000000000000,0x3e30e0000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,21],⟨[0,1,2],[]⟩⟩,[(15325,.height 8),(27426,.vote 3 4),(23348,.vote 6 7),(6829,.vote 7 8),(3997,.both 3 4),(4533,.both 5 6),(7253,.nested 6 7),(11289,.both 7 8)],0x10000000ddc9e24f10000000edb3debb10000000cd92c6ba10000000adeceeda100000009f843fb510000000ebeaba3210000000c3ae9bb51000000093ea64ef10000000711c40b9100000006868f14c10000000570217f8100000003434287e10000000854bb5d3100000006dddf9e7100000004e4fa1b110000000922dd4441000000074d2a243100000004e4fc5c9100000002b818825100000002b8194cd100000002b814b8f100000001166b82a100000009d9c7d75100000007e13bb0d100000005702e05c100000003434c8ce100000002b814b8f100000001166b82a1000000060b4f8e21000000049df928f100000002b8213f3100000001167587a1000000011671de21000000000000000,0xf238060060000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,23],⟨[0,1,2],[]⟩⟩,[(14626,.height 8),(35134,.vote 3 4),(21908,.vote 6 7),(6196,.vote 7 8),(113,.both 3 4),(4326,.both 5 6),(6922,.nested 6 7),(10774,.both 7 8)],0x10000000e7ec0d8710000000f3505d1310000000d4a6743d10000000bb68932010000000a68d0fc110000000c9fb19b710000000ac8bc37c100000008d2b664a100000007837e45c1000000063a62af810000000530a1e841000000031d2d274100000008faad9af10000000794ebe97100000005cb072471000000074a2e75e100000005f815ee1100000004abd1e161000000035c997f0100000002985ac4a10000000298519ce10000000109b9b7c100000006a1d558c10000000530ac6181000000031d3588410000000298519ce10000000109b9b7c10000000384a8318100000002985c16210000000109c218c10000000109bac5c1000000000000000,0xe4e030030000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,31],⟨[0,1,2],[]⟩⟩,[(13101,.height 8),(15028,.vote 5 6),(37360,.vote 6 7),(14787,.vote 7 8),(3875,.both 5 6),(6200,.nested 6 7),(9650,.both 7 8)],0x10000000d04ba60110000000da652efa10000000beedcec010000000b6d9612c10000000a3f8cefd10000000c969c19210000000adf261581000000094c47036100000006c054d9b100000005942d192100000004a628dcc100000002ca19efc1000000081241fd8100000006d1cb6a8100000005997adef100000007028070d100000005c209ddd100000004a62a3c51000000030841aa110000000253195a210000000253195a2100000000ee0d8741000000059410e66100000002ca0483610000000253070aa100000000edfee14100000002ca1442a100000000ee06c0e100000000ee06c0e1000000000000000,0x3e3c3c0000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,47],⟨[0,1,2],[]⟩⟩,[(10629,.height 8),(8282,.vote 5 6),(49183,.vote 6 7),(23797,.vote 7 8),(2619,.nested 6 7),(5490,.both 7 8)],0x10000000bb58cd3c10000000c1caaaaa10000000abda59f210000000a5a41744100000009486f4c210000000af7e6fad100000009a986e4f1000000085b26cf1100000007436b734100000005e97feec100000003a60dc2e10000000335a8e5c100000005d7fc85a100000004e74bb36100000003f69ae121000000057a52dc610000000489a20a210000000398f137e10000000311757d81000000027696a23100000001c4a0e9a1000000013d252f4100000002ed694de1000000023210610100000000bb5e87410000000118fcfbc100000000bb535281000000000000000,0x7dda78080000000000002000000000000000000000000010000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,63],⟨[0,1,2],[]⟩⟩,[(9036,.height 8),(31629,.vote 3 4),(878,.vote 5 6),(36293,.vote 6 7),(13804,.vote 7 8),(2701,.nested 6 7),(5660,.both 7 8)],0x10000000948e5794100000009c5c7fb4100000008a409b6c10000000743da314100000006608d2dc100000007824b724100000006608d2dc1000000053ecee94100000005e4366ac100000004ce5f190100000002aff66241000000027314aa8100000005b54a6f4100000004f41b7a810000000371bd9101000000042f4c6ac1000000036e1d760100000002acee814100000002b5fec4c10000000200b6c2c1000000012daaa2c100000000d8fb058100000002436e088100000000c11e9f8100000000c130c981000000000000000,0x1eed3c0c00768e0003dda3c020200000000000008000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,5,95],⟨[0,1,2],[]⟩⟩,[(5128,.height 7),(6358,.height 8),(10800,.vote 5 6),(50520,.vote 6 7),(22206,.vote 7 8),(139,.successor 4),(3779,.both 5 6),(1071,.nested 6 7)],0x10000000bb4080b010000000bd11fdba10000000a7cdec1610000000a659880e100000009309000910000000ad11d03410000000984d00b01000000084867c5a100000006782919310000000590046f6100000005d1dc3b9100000003bfc23e01000000059ac482a100000004ba95c36100000003e2595d91000000050ed405410000000436996801000000036e437da10000000212172c31000000019e04dd6100000002e8ebe311000000016bcec401000000024457519100000000e824b60100000000e82124e1000000000000000,0x71cb8200000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,127],⟨[0,1,2],[]⟩⟩,[(9309,.height 8),(16732,.vote 5 6),(51182,.vote 6 7),(18330,.vote 7 8),(158,.both 7 8),(4289,.wait 7 8 7)],0x10000000ac18105210000000adf1c24c100000009c8ef578100000009b1400b0100000008b2c28a4100000009c8ef578100000008b2c28a41000000079c95bd01000000068668efc100000005703c228100000003cdfdb6e10000000343e28801000000045927de6100000003ce0d84610000000342f32a6100000003ce0d84610000000342f32a6100000002b7d8d061000000022cbe766100000001a1a41c6100000001a1a41c610000000116ded0c1000000011624e681000000000000000,0x1e0ce080000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,133],⟨[0,1,2],[]⟩⟩,[(32923,.height 8),(8260,.nested 5 7),(41306,.nested 6 7),(17512,.successor 7)],0x10000001fba4aa401000000278690c881000000208115c10100000019d1fe3401000000197b9ab981000000208115c101000000197b9ab98100000012761fb2010000001384e070810000000da6cbf801000000046b29a30100000001eaa307010000003196b769810000002983c7f9a100000021215fb0810000002983c7f9a100000021215fb081000000187bd7df0100000019ec36d981000000126e1597010000000730c83c010000000371d3120100000024ede488810000001e014640010000001714a7f7810000001e014640010000001714a7f781000000102809af01000000114fa72c810000000b8a6f7301000000024ecd1e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,135],⟨[0,1,2],[]⟩⟩,[(32758,.height 8),(8278,.nested 5 7),(41290,.nested 6 7),(17674,.successor 7)],0x10000001fa6721301000000277d915101000000207828990100000019bfc4ad010000001972bfe10100000020782899010000001972bfe101000000126d572901000000137916dc810000000d9bb97f01000000046285b90100000001e0fec401000000321a5c23d10000002964d32ba100000020efbe0041000000298bfd1c4100000020efbe004100000018537ee44100000019bbb84c810000001247848b01000000071b00ac41000000035f1d08010000001e02d915010000001716287d010000001716287d01000000102977e501000000114defb8810000000b894a7b01000000025016b501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,143],⟨[0,1,2],[]⟩⟩,[(32168,.height 8),(8343,.nested 5 7),(41233,.nested 6 7),(18256,.successor 7)],0x10000001f5fe35481000000275dff0a810000002058c24481000000197ef3a8810000001953857e810000002058c244810000001953857e81000000124e48b881000000134f2763410000000d74490f810000000443cf2c8100000001be8c68010000003133fe47a100000028b8fde9a1000000203dfd8ba100000028b8fde9a1000000203dfd8ba100000017c2fd2da1000000190df2d34100000011bd50e78100000006ccfc71a1000000031c0d1001000000171baa6681000000102eb090810000001147d22b410000000b8536c7810000000254bce481000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,149],⟨[0,1,2],[]⟩⟩,[(32073,.height 8),(8054,.nested 5 7),(41522,.nested 6 7),(18351,.successor 7)],0x10000001f3f7072010000002743e3b101000000203ea6eb01000000195f68b50100000019396a2501000000203ea6eb0100000019396a250100000012342d5f010000001368b968810000000d838535010000000429b3d30100000001b91cce0100000030f1629541000000287bd1d1410000002006410d41000000287bd1d1410000002006410d410000001790b049410000001911c6708100000011bc3e3f0100000006a58ec14100000003112ddc010000001df3f87d010000001706fea701000000101a04d1010000000b99e287010000000240112501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,151],⟨[0,1,2],[]⟩⟩,[(31989,.height 8),(8067,.nested 5 7),(41510,.nested 6 7),(18434,.successor 7)],0x10000001f35b28c81000000273fb48641000000203a7d3e8100000019567b8d01000000193545f6c1000000203a7d3e81000000193545f6c100000012300eaf0100000013625f6e810000000d7da7be010000000425a01f8100000001b4385d0100000030cee45261000000285e118ba10000001fed3ec4e1000000285e118ba10000001fed3ec4e1000000177c6bfe2100000018f899208100000011a845f101000000069ac670a100000003079f920100000017080827c1000000101b052a010000000b9906cd010000000240ff2e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,159],⟨[0,1,2],[]⟩⟩,[(31590,.height 8),(8130,.nested 5 7),(41453,.nested 6 7),(18827,.successor 7)],0x10000001f07310801000000272b88f341000000202672a101000000192bde208100000019215c4ec1000000202672a10100000019215c4ec1000000121c45fc810000001343e1a5410000000d618bb2810000000412195801000000019cdfcd01000000302ba7138100000027d14626410000001f76e5390100000027d14626410000001f76e53901000000171c844bc100000018812fab4100000011498f1d810000000667c2714100000002da4e0201000000101ff497810000000b94f31981000000024580bf01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,175],⟨[0,1,2],[]⟩⟩,[(30640,.height 8),(10559,.nested 5 7),(39045,.nested 6 7),(19756,.successor 7)],0x10000001f39bdb481000000279c73cf810000002097d0d8810000001967c70a8100000019932de1810000002097d0d88100000019932de181000000128e8aea810000001205c3a8410000000c7abf3981000000048544fc810000000164b65c010000002f54465b81000000272ee760810000001f09886581000000272ee760810000001f0988658100000016e4296a8100000016720af0410000000fc64a7d8100000006996b7481000000026ec99801000000105d12f4410000000ae8b74d81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,5,191],⟨[0,1,2],[]⟩⟩,[(30399,.height 8),(10414,.nested 5 7),(39193,.nested 6 7),(19994,.successor 7)],0x10000001f10b7ff0100000027835e4d41000000207ecbd101000000194118b281000000197a3954c1000000207ecbd101000000197a3954c10000001275a6d88100000012071492410000000c76f11a81000000046c81e0010000000156aa2b010000002edcce404100000026c5081b010000001ead41f5c100000026c5081b010000001ead41f5c100000016957bd081000000163d6660410000000f9a0f3f810000000665ef8601000000025360fe010000000af34d4381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,223],⟨[0,1,2],[]⟩⟩,[(28560,.height 8),(7722,.nested 5 7),(41901,.nested 6 7),(21818,.successor 7)],0x10000001d68381f010000002654e6a9410000001f50a4be0100000017aa584781000000184c62d2c10000001f50a4be01000000184c62d2c1000000114820e78100000012bc6225410000000ccc493f81000000033f9d110100000000ec1774010000002a6b1b07c100000022bb8f03810000001b0c02ff4100000022bb8f03810000001b0c02ff41000000135c76fb0100000014930cde410000000df7a9df810000000494a042c10000000181c7c4010000000228520b01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,5,255],⟨[0,1,2],[]⟩⟩,[(29079,.height 8),(9274,.nested 5 7),(40353,.nested 6 7),(21294,.successor 7)],0x10000001e1661150100000026e025a2410000001fdc0103010000001853a1ae8100000018d7dc63c10000001fdc01030100000018d7dc63c100000011d3b7c4810000001232daa0410000000c7a60028100000003cb6e860100000001096ac7010000002c372c21410000002469a455010000001c9c1c88c10000002469a455010000001c9c1c88c100000014ce94bc810000001464546b410000000de276a081000000053385240100000001bd761601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,31,7],⟨[0,1,2],[]⟩⟩,[(3166,.height 7),(61922,.vote 0 1),(22467,.vote 3 4),(10637,.vote 6 7),(6,.successor 4),(168,.both 5 6),(1111,.nested 6 7),(524,.slope 5 6)],0x100000002aad67fc100000002bbc552c10000000268f7340100000001f5ad8bc100000001a391c18100000001f4a3534100000001a22d1881000000014087244100000001624c2e410000000113685d8100000000c55d2bc10000000075968a0100000000a5ef48410000000056205fc10000000054bbb6c1000000002de10781000000003c53d54100000000283b498100000000284d9901000000000000000,0x18071470000000018200e0704000000000300071000080000000080000020,12⟩,
  ⟨⟨[0,0,1,3,5,15,31,11],⟨[0,1,2],[3]⟩⟩,[(44096,.vote 0 1),(14377,.vote 5 6),(23177,.vote 6 7),(100,.successor 4),(2727,.both 5 6),(4444,.nested 6 7),(11079,.late 3 8)],0x100000009de109fe1000000092b068fc100000008957da26100000008cf573461000000077b2d6d11000000080848e421000000077878cec100000006699d782100000004b07813b1000000039ee1c16100000002abf567b1000000017ba8620100000002e0b5ac61000000024a60161100000001f6a4522100000000fb531eb100000000a790fd6100000000a7825761000000000000000,0x100001000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,11],⟨[0,1,2,3],[5]⟩⟩,[(72112,.vote 0 1),(7298,.vote 5 6),(7694,.vote 6 7),(88,.successor 4),(2402,.both 5 6),(3914,.nested 6 7),(6493,.late 5 8)],0x1000000056070da4100000004a4282b4100000004734e44610000000408eb4d6100000004bdcf050100000004068f6601000000037568a9c1000000024e424d2100000001bab7a6410000000170e581910000000093925201000000022504fc6100000002046b2e6100000001bab1b3c100000000dd548021000000009393024100000000938baf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,11],⟨[0,1,2,3,5],[]⟩⟩,[(3690,.height 7),(78294,.vote 0 1),(7778,.vote 3 4),(3399,.vote 5 6),(3200,.vote 6 7),(50,.successor 4),(1365,.both 5 6),(2224,.nested 6 7)],0x100000002a33faf2100000002c033cb21000000024b06313100000002b1d482410000000249b05a4100000001f7321a61000000014f76dd1100000000fb9dfa2100000000d1aa35a10000000053e29c010000000170a95b2100000001256d0f3100000000fb8a4661000000007dc057110000000053d8c2210000000053d8c221000000000000000,0x104440,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,15],⟨[0,1,2],[3]⟩⟩,[(44268,.vote 0 1),(15488,.vote 5 6),(28288,.vote 6 7),(39,.successor 4),(1062,.both 5 6),(1731,.nested 6 7),(9124,.late 3 8)],0x100000008a7efe341000000081c6ebe3100000007a4922ec100000007a256e4c100000006ad07a0e10000000723a270c100000006abf5634100000005b8e1d44100000004837d78a1000000038f56d641000000022980018100000001a707e60100000000e46bfbe100000000c3ca22410000000061e9b9a10000000041470a4100000000413c0dc1000000000000000,0x1000000080000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,15],⟨[0,1,2,3],[5]⟩⟩,[(73189,.vote 0 1),(7270,.vote 5 6),(6046,.vote 6 7),(92,.successor 4),(2513,.both 5 6),(4095,.nested 6 7),(6793,.late 5 8)],0x100000005a00596a100000004db0a57a1000000046d5bd5410000000438a216b100000004f5e54d0100000004362db601000000039e51efe10000000269859c9100000001cf2b20210000000181ee5181000000009a617c01000000021c4ce4b100000001cf2d7be100000000e791e691000000009a682821000000009a5d2ba1000000000000000,0x8002000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,15],⟨[0,1,2,3,5],[]⟩⟩,[(2822,.height 7),(78286,.vote 0 1),(9439,.vote 3 4),(2977,.vote 5 6),(3693,.vote 6 7),(38,.successor 4),(1044,.both 5 6),(1701,.nested 6 7)],0x100000002045eed81000000020232498100000001c0e84d81000000020f979e4100000001bff0fe410000000180d906810000000100887d8100000000c06e760100000000a0576021000000004024e60100000000e067288100000000c06a548100000000602c3e81000000004024aa010000000040210081000000000000000,0x81010380,11⟩,
  ⟨⟨[0,0,1,3,5,15,31,21],⟨[0,1,2],[]⟩⟩,[(3095,.height 7),(64443,.vote 0 1),(25575,.vote 3 4),(5641,.vote 6 7),(767,.nested 6 7),(479,.slope 5 6)],0x10000000290486c410000000290486c410000000237bbf74100000001df2f82410000000186a30d4100000001efa4c40100000001919be3c10000000133930381000000016b3a73410000000125deb68100000000bc06c401000000008535900100000000449b7a0100000000292d61c1000000000dbf4981000000001b739681000000001b689a01000000000000000,0x2181860e40008630b0418002130800000010,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,23],⟨[0,1,2],[]⟩⟩,[(3192,.height 7),(64848,.vote 0 1),(25259,.vote 3 4),(5113,.vote 6 7),(977,.nested 6 7),(611,.slope 5 6)],0x100000002983191c100000002983191c1000000023cdea9c100000001e18bc1c1000000018638d9c100000001e888b281000000019432bb410000000131e2e281000000016342a7c1000000012067c98100000000c4aaae01000000007ebe4a01000000003460d0410000000011701c810000000022eb35810000000022f63201000000000000000,0x8630c1c0008662c20c00211080000010,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,31],⟨[0,1,2],[3]⟩⟩,[(54949,.vote 0 1),(31932,.vote 3 4),(6483,.vote 6 7),(207,.both 5 6),(1229,.nested 6 7),(4641,.late 3 8),(561,.slope 5 6)],0x100000003f364a31100000003ac7d76e1000000036f0c5f4100000002e9d53d1100000002657cf94100000002a20f328100000002649e1ae100000001e97fa4010000000218e25df100000001b34d77e1000000011cde34c100000000c33c7801000000003635d5a1000000002cd487e1000000002cd0de61000000000000000,0x4811088422000890008000030,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,31],⟨[0,1,2,3],[5]⟩⟩,[(68071,.vote 0 1),(20925,.vote 3 4),(3463,.vote 6 7),(1288,.both 5 6),(2061,.nested 6 7),(4191,.late 5 8)],0x10000000366d389c100000002eeebbcc10000000281728361000000024cabe98100000002d22961a1000000025a4194a100000001f682526100000001847ef7410000000142e3ee8100000000fb3edf410000000079e12c0100000000c5cf6461000000004f219681000000004f1ded01000000000000000,0x80000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,31],⟨[0,1,2,3,5],[]⟩⟩,[(944,.height 5),(1700,.height 7),(81760,.vote 0 1),(11822,.vote 3 4),(1655,.vote 5 6),(1362,.vote 6 7),(756,.nested 6 7)],0x100000001b0459f0100000001b0459f010000000164a0630100000001d6183d01000000018a7301010000000144360c0100000000cd55eb0100000000a21b060100000000870a5001000000003604200100000000a229ac01000000003612c6010000000036042001000000000000000,0x2091223e0,10⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,3],⟨[0,1,2],[]⟩⟩,[(15482,.height 8),(20936,.vote 0 1),(11528,.vote 6 7),(36357,.vote 7 8),(216,.successor 4),(216,.successor 5),(5872,.both 6 7),(9394,.nested 7 8)],0x10000000f7e9d02010000000ee5f432810000000d85a0e2810000000d8289de810000000b90c373010000000cdd41db810000000b6baf4301000000098641ea810000000a3466cb810000000829e8400100000005714acd810000000414f71d0100000004892da4010000000366ddbf81000000015c5bb00100000008b0d292010000000766044a810000000762ed4681000000061f54b30100000005fa40830100000004c3010281000000057125e3810000000414d53001000000020a659581000000015c3fbd01000000020a868b01000000015c55b601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,5],⟨[0,1,2],[]⟩⟩,[(4957,.height 8),(73114,.vote 0 1),(2625,.vote 6 7),(14277,.vote 7 8),(69,.successor 4),(69,.successor 5),(1880,.both 6 7),(3008,.nested 7 8)],0x100000004c3d1250100000004f7559f01000000045453e28100000004284f930100000003b3f3fa01000000044978580100000003a81bc001000000030cac96810000000344737201000000029d2abd0100000001be188981000000014e940d010000000173bfc6010000000116d1cec1000000006f85ce0100000002c9b89901000000025e79c38100000001f5dcc20100000002539e390100000001ea048801000000018658458100000001be1f2101000000014e99530100000000a74a0681000000006f88710100000000a74a0681000000006f887101000000000000000,0x2000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,7],⟨[0,1,2],[]⟩⟩,[(6722,.height 8),(69410,.vote 0 1),(3678,.vote 6 7),(13374,.vote 7 8),(94,.successor 4),(94,.successor 5),(2549,.both 6 7),(4079,.nested 7 8)],0x1000000067636a8e1000000067801a4e100000005df097ce100000005a3578161000000050593eea10000000595e51f6100000004f57112a10000000422aff571000000046e3f9ea1000000038b606561000000025cfb02d100000001c5b4f2a100000001f81666c1000000017a09ad2100000000973bd20100000003367c4be100000002a8a4a6a1000000029881caa100000002115e9671000000025cee3fa100000001c5acef6100000000e2e575d100000000973d4ea100000000e2d4fb110000000097325221000000000000000,0x4000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,11],⟨[0,1,2],[]⟩⟩,[(6982,.height 8),(73871,.vote 0 1),(2681,.vote 6 7),(9387,.vote 7 8),(97,.successor 4),(97,.successor 5),(2648,.both 6 7),(4237,.nested 7 8)],0x100000006a1e859c1000000068da28f8100000005cd4f9b610000000617afd44100000005372cda810000000592e6540100000004cdeb1501000000042f95f641000000047c48f8c1000000038483b9e1000000027451efc100000001d742be81000000020b9756010000000188b866c1000000009d11f6010000000354df014100000002c2e502810000000225d5d14100000002746c98c100000001d758ce0100000000eba508c1000000009d1ed28100000000eb9f8a81000000009d1b2901000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,15],⟨[0,1,2],[]⟩⟩,[(5856,.height 8),(77882,.vote 0 1),(2063,.vote 6 7),(8261,.vote 7 8),(82,.successor 4),(82,.successor 5),(2221,.both 6 7),(3554,.nested 7 8)],0x10000000586936ee1000000057871a2a100000004da0e8e8100000004e95caba1000000045feec92100000004a75cdae100000004022ad0e1000000037d688ff100000003b86bfbf100000002eb366211000000020efe3b11000000018b35002100000001b725cfc100000001495237610000000083b8b40100000002510bf92100000001cd3b6b31000000020f0e78e1000000018b43756100000000c5b079110000000083c3982100000000c5a57c910000000083bc4521000000000000000,0x1000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,21],⟨[0,1,2],[]⟩⟩,[(545,.height 6),(545,.height 7),(1582,.height 8),(61443,.vote 0 1),(25055,.vote 3 4),(4861,.vote 6 7),(5969,.vote 7 8)],0x100000002dbc38b0100000002dbc38b01000000028f513b010000000242deeb0100000001f66c9b010000000242deeb0100000001f66c9b0100000001a9fa4b0100000001b991fe01000000016d1fae01000000011115ab0100000000d43b0e0100000000d4fd25810000000098228881000000005a85d40100000000ab84b101000000008c554b01000000006d25e501000000005d8e3201000000002ec71901000000001f2f6601000000001f2f6601000000000000000,0xc04000400000000000001c050004740a0002000780680180000000380800200000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,23],⟨[0,1,2],[]⟩⟩,[(603,.height 6),(603,.height 7),(1589,.height 8),(62182,.vote 0 1),(25163,.vote 3 4),(4606,.vote 6 7),(5255,.vote 7 8)],0x100000002f6db940100000002f6db940100000002a6e463010000000256ed32010000000206f601010000000256ed32010000000206f6010100000001b6fed00100000001c83f510100000001784820010000000117106e0100000000d859be0100000000db7f6801000000009cc8b801000000005aec5e01000000009b4489010000000078c3870100000000678306010000000033c1830100000000228102010000000022810201000000000000000,0x301001000000000000380a000e8100000070140100000000e00000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,31],⟨[0,1,2],[3]⟩⟩,[(50089,.vote 0 1),(10362,.vote 6 7),(20358,.vote 7 8),(307,.successor 5),(2815,.both 6 7),(5530,.both 7 8),(10540,.late 3 9)],0x10000000a0e236b41000000094e31cda100000008df1f65c100000008e383aa4100000007bebeef410000000838b79cc100000007ad2ddd410000000699f57f9100000006cd3f056100000005a87a4a61000000040a312af10000000318bf5f210000000329e29671000000025b8ef0c10000000135ee9a41000000025d3263b10000000206ae7ba100000001035ca95100000000ace22aa100000000acea2661000000000000000,0x800000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,31],⟨[0,1,2,3],[5]⟩⟩,[(73295,.vote 0 1),(4055,.vote 6 7),(7399,.vote 7 8),(278,.successor 5),(2556,.both 6 7),(5021,.both 7 8),(7396,.late 5 9)],0x100000006b08ae97100000005de44587100000005708eb7f10000000516989f7100000005da4a47710000000506b05b71000000044af97ec10000000479b6f62100000003ae112c210000000273ff882100000001d709e2e10000000205ab6b710000000188869fc1000000009d03f32100000002256babd100000001d70552c100000000eb75a851000000009d01fca1000000009d015981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,31],⟨[0,1,2,3,5],[]⟩⟩,[(1031,.height 6),(1031,.height 7),(1031,.height 8),(83034,.vote 0 1),(8680,.vote 3 4),(1715,.vote 6 7),(3479,.vote 7 8)],0x100000002a66f3301000000024df1640100000001f5739501000000024df1640100000001f5739501000000019cf5c60100000001ba750b010000000161f73c0100000000ebfa280100000000b0fb9e0100000000ce7ae30100000000937c5901000000003afe8a0100000000ce7ae30100000000b0fb9e0100000000587dcf01000000003afe8a01000000003afe8a01000000000000000,0x400080010020,9⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,47],⟨[0,1,2],[3]⟩⟩,[(58152,.vote 0 1),(10165,.vote 4 5),(333,.vote 6 7),(7122,.vote 7 8),(311,.both 4 5),(4535,.both 6 7),(7256,.nested 7 8),(12125,.late 3 9)],0x10000000a952394d100000009b6a392310000000939693601000000093d34b4d100000007e39d6531000000082ac15c010000000793219fe1000000064b520d4100000006f777e041000000057f39d8f100000003cf0257110000000343c7cd6100000003a0a71b3100000002b877b33100000001169b3e0100000003b3a6264100000002c6b5bdf1000000011691516100000001a1e1d4110000000116915161000000000000000,0x1000020000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,47],⟨[0,1,2,3],[5]⟩⟩,[(68749,.vote 0 1),(7284,.vote 4 5),(5097,.vote 7 8),(242,.both 4 5),(3533,.both 6 7),(5652,.nested 7 8),(9444,.late 5 9)],0x1000000083a1d0dc1000000072f35efe100000006a0ff32c10000000624fc858100000006e634336100000005deeebd6100000004df997991000000055e41ca91000000043ceccd5100000002f759ead1000000028aebdf2100000002d3584be1000000021e7f8e6100000000d8fae00100000002d3512a91000000021e799d5100000000d8f61f21000000014588c9d100000000d904c521000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,47],⟨[0,1,2,3,5],[]⟩⟩,[(1151,.height 6),(2071,.height 8),(84264,.vote 0 1),(9023,.vote 3 4),(998,.vote 6 7),(1573,.vote 7 8),(921,.nested 7 8)],0x100000002a86cd7c1000000026ae001c1000000020eb15fc1000000026684e501000000020a56430100000001ae27a10100000001da12ea4100000001740211e100000000fa2579c100000000c57b6b8100000000db73330100000000a49491810000000041cdb40100000001077a8fc100000000c59c61010000000041e003810000000062ca87010000000041dc5a01000000000000000,0x2082100,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,63],⟨[0,1,2],[3]⟩⟩,[(54465,.vote 0 1),(12592,.vote 6 7),(24017,.vote 7 8),(5,.both 6 7),(9,.both 7 8),(8912,.late 3 9)],0x100000009f4e5706100000009551352b100000008f5ec006100000008f5ec006100000007f6f29061000000086ceec26100000007f6f2906100000006f7fbd17100000006f845958100000005f94c258100000004fa038f5100000003fb3b200100000002fcea958100000001fe15fae100000001fd78baa10000000000e1f5a1000000000049aac100000000004ea021000000000000000,0x4000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,63],⟨[0,1,2,3],[5]⟩⟩,[(80899,.vote 0 1),(2178,.vote 6 7),(2505,.vote 7 8),(2546,.both 6 7),(4744,.both 7 8),(7128,.late 5 9)],0x1000000063ff845410000000574093d41000000050678244100000004a81a35410000000574093d4100000004a81a354100000003e185c3e1000000043750a561000000036b68dee1000000023ef286a100000001d52938410000000204aa08b10000000186f20fd1000000009c5d8d0100000001d54055c1000000009c6e1e41000000009c641941000000000000000,0x100000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,63],⟨[0,1,2,3,5],[]⟩⟩,[(1006,.height 6),(1006,.height 7),(1006,.height 8),(84319,.vote 0 1),(9500,.vote 3 4),(1283,.vote 6 7),(1879,.vote 7 8)],0x10000000290fa0901000000023fa3480100000001e94aca01000000023df8090100000001e79f8b010000000191470d0100000001afba76010000000156e1198100000000e641500100000000acb0fc0100000000c9792601000000008fe8d201000000003990540100000000acb0fc0100000000399054010000000039905401000000000000000,0x209008,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,95,3],⟨[0,1,2],[]⟩⟩,[(20832,.height 9),(14523,.vote 7 8),(43812,.vote 8 9),(287,.successor 5),(7814,.both 7 8),(12732,.nested 8 9)],0x10000001699c79ac100000015e3a5a0c100000013eab47dc100000013eab47dc10000001143d76dc1000000141421f5c1000000121b30d2c10000000f7453c2c10000000e8c90aca10000000cbd0d01a10000000de68a23410000000b1ed4df41000000091df986e1000000074e75dbe1000000058f60b3c1000000060911e1810000000486cf31b100000001cf7c58010000000ca49bb6c10000000add46c5c10000000add46c5c1000000091e27e1c100000009f58146c100000008366262c1000000074e9f4ca10000000666d9cda1000000079056ef4100000005b05fd74100000003af847ee100000002c7beffe100000001f06803c100000002b752e5e100000001cf8fcfc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,5],⟨[0,1,2],[]⟩⟩,[(15954,.height 9),(14054,.vote 7 8),(54968,.vote 8 9),(135,.successor 4),(203,.successor 5),(271,.successor 6),(5524,.both 7 8),(8892,.nested 8 9)],0x100000010ea1a10810000001192c255810000000f86d93d810000000effec39810000000d80bef681000000100dcd94810000000e099e06810000000c12fe26810000000b6f0727c10000000a013f04c10000000aa4fbd481000000089343eb81000000074b97214100000005ddc05841000000046fd3b08100000004b6ec4e010000000392bdd721000000019417440100000008e4425f8100000007a264e9810000000666564481000000082959408100000006ef35548100000005c2a11681000000051eaa17c1000000047aed96c1000000051eaa668100000003d6fe1f81000000028f51554100000001eb862e410000000147a5288100000001eb8d81410000000147b3ce81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,7],⟨[0,1,2],[]⟩⟩,[(8916,.height 9),(49369,.vote 0 1),(8489,.vote 7 8),(24063,.vote 8 9),(83,.successor 4),(124,.successor 5),(165,.successor 6),(3369,.both 7 8),(5423,.nested 8 9)],0x10000000950b92541000000096a0dd361000000088f60fda1000000083d0d8d21000000076aacbd610000000893db3b2100000007bdee376100000006a2b24821000000063edd4f710000000576ea2d3100000005daeea72100000004af21fee100000003e7498a51000000031f650e11000000025793c521000000029a38f1c100000001f3a68cc100000000c7defe0100000004a80607a100000003e7414661000000043a82c0610000000383365021000000031f61577100000002bb5db431000000031f622e2100000002578504e1000000018fac9051000000012bb7931100000000c7d5c921000000012bcbb75100000000c7d972a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,11],⟨[0,1,2],[]⟩⟩,[(7907,.height 9),(60673,.vote 0 1),(7677,.vote 7 8),(15617,.vote 8 9),(73,.successor 4),(110,.successor 5),(146,.successor 6),(2988,.both 7 8),(4809,.nested 8 9)],0x10000000842c398e10000000836c97f0100000007527a3b01000000079317fa810000000693b62bc100000007790972410000000698e7844100000005e27e21010000000589d8e6c100000004d8a0dc01000000053158314100000004277665810000000376298dc100000002c4f183010000000213bdff01000000024ee1cd0100000001bb25276100000000b144dc01000000041cbfae810000000376004dc1000000031d6ab10100000002c4c576c1000000026c2fda0100000002c4e72f410000000213a7d18100000001625af9c10000000109c55d0100000000b13447010000000109e47dc100000000b13f4381000000000000000,0x2400000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,15],⟨[0,1,2],[]⟩⟩,[(6685,.height 9),(65869,.vote 0 1),(6791,.vote 7 8),(13785,.vote 8 9),(62,.successor 4),(93,.successor 5),(124,.successor 6),(2526,.both 7 8),(4066,.nested 8 9)],0x100000006ed7161c100000006f1e0a2c10000000630d821c1000000062d4bedc1000000058f8dd9410000000651636e410000000593e7214100000004f9b540c100000004aec4a4210000000418ec0ba10000000463d2b9c100000003830c004100000002ed3c28610000000257638fe100000001c1887bc100000001f3858c810000000176a06ff10000000095dc420100000002ed2eb04100000002a24438c10000000257539c21000000020c6924a100000002574fd2c100000001c1773a41000000012ba7626100000000e0bceae10000000095cff7c100000000e0c7e7610000000095d74ac1000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,95,21],⟨[0,1,2],[]⟩⟩,[(2766,.height 9),(66955,.vote 0 1),(24428,.vote 3 4),(317,.vote 6 7),(2730,.vote 8 9),(39,.successor 5),(39,.successor 6),(1049,.both 7 8),(1678,.nested 8 9)],0x100000002c60df2a100000002c60df2a10000000276eb28a10000000275160f11000000022710ea11000000029b9cb7910000000240796b1100000001e791689100000001ca999a310000000193315531000000018a21ff3100000001371d70d1000000011cf5f65100000000f8f46ed100000000bab003a100000000cf7c39c1000000009b934c41000000003e4180010000000187f36461000000014bf0d7e1000000011229956100000000d86cd53100000000cf5d7f31000000009b79b0d1000000005d50aed1000000003e2d03a1000000005d5bab51000000003e3456a1000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,23],⟨[0,1,2],[]⟩⟩,[(3450,.height 9),(70949,.vote 0 1),(14730,.vote 3 4),(1497,.vote 7 8),(5877,.vote 8 9),(48,.successor 5),(48,.successor 6),(1308,.both 7 8),(2093,.nested 8 9)],0x10000000353bfad010000000353bfad0100000002f10b1f0100000002f10b1f01000000028fb621010000000356777a010000000302bb51c10000000293cd7e01000000022ba305c10000000216742d010000000241474f8100000001c4613121000000016378c441000000013688400100000000e8e8d3010000000102ba420100000000c20f0a61000000004da5ee0100000001a550a2c1000000015d35c601000000010f9dac0100000001366c584100000000e8d33b810000000074696d01000000004d9cf701000000007463eec1000000004d994d81000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,31],⟨[0,1,2],[]⟩⟩,[(3200,.height 9),(68623,.vote 0 1),(14456,.vote 3 4),(2499,.vote 7 8),(8822,.vote 8 9),(33,.successor 5),(33,.successor 6),(898,.both 7 8),(1436,.nested 8 9)],0x1000000034e766141000000034e76614100000002f2e8e14100000002f2e8e14100000002984d1441000000032e3f4f4100000002d2b1cf4100000002834d1a41000000023bcde6e1000000021b96d4e1000000023639bec100000001ce8373c10000000182cf75a1000000014c2a33a100000000ff16c74100000000ea1e1aa100000000c0c2fa910000000064efd80100000000ef8dba4100000000ba4f60e100000000d4f24ac1000000009fb3ebc1000000004fd297a10000000035371741000000004fe890a1000000003545bd41000000000000000,0x4000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,47],⟨[0,1,2],[]⟩⟩,[(483,.height 7),(483,.height 8),(187004,.height 9),(3468674,.vote 0 1),(433177,.vote 7 8),(910181,.vote 8 9)],0x1000000e6a5f69a01000000e6a5f69a01000000d1a4193401000000d1a4193401000000bca23bce01000000d1b1eacd01000000bcb00d6701000000a7ae300101000000a7a05e680100000092ac529b0100000092ba2434010000007db846ce010000007d9ca39c0100000068a897cf0100000053b48c02010000003ef7c699010000002a03bacc0100000029cc746801000000006e8cc8010000000060bb2f010000000052e996010000000037466401000000002974cb01000000001ba33201000000001ba33201000000000000000,0xf8000000005000003b0000a0001b00028000000100000000000000007603000048000ec001001d8300480006c0000a000000ec0000040020010000000001b740a0000760003b0001801cc30050028003b0000000034e02800024002600130000004c000001b70140001b001d8000ec000003b0000002,9⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,63],⟨[0,1,2],[3]⟩⟩,[(54784,.vote 0 1),(11527,.vote 7 8),(12917,.vote 8 9),(189,.successor 6),(5146,.both 8 9),(5335,.late 3 8),(10102,.late 3 10)],0x10000000e760dbea10000000d88c43ec10000000cbc65c7a10000000cbc65c7a10000000b02bdd0a10000000c8d9c50010000000bc13dd8e10000000a0cfe28e1000000094915d9a10000000858c02a0100000008dbc52541000000072785754100000005d5c5eba100000004c4fb2fc10000000393bd18c10000000416babe3100000002fb1f745100000001313a2641000000042c74a4210000000393d7028100000001c9e9d021000000013148cc410000000131456a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,63],⟨[0,1,2,3],[5]⟩⟩,[(67410,.vote 0 1),(8641,.vote 7 8),(9091,.vote 8 9),(141,.successor 6),(111,.both 7 8),(3735,.both 8 9),(3646,.late 5 8),(7226,.late 5 10)],0x10000000a30fe50d100000008f9f168d10000000852d373d100000007c2e480d100000009813df831000000084a31103100000007172cdf31000000068c135a0100000005e42dab11000000063fcda101000000050cc97001000000041d8207a1000000035dd59751000000028667628100000002e1ea6851000000021aa2e33100000000d777056100000002f20d18410000000286645fe100000001432c09e100000000d77957c100000000d771b061000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,95,63],⟨[0,1,2,3,5],[]⟩⟩,[(1085,.height 7),(1085,.height 8),(1085,.height 9),(85310,.vote 0 1),(5471,.vote 3 4),(3072,.vote 7 8),(2892,.vote 8 9)],0x100000002aaed1a0100000002aaed1a01000000024dccc50100000002c9f7e101000000026cd78c01000000020fb7370100000001f0ac700100000001b296e20100000001d1a1a901000000017481540100000001366bc60100000000f856380100000000ba40aa0100000000d94b7101000000009b35e301000000003e158e0100000000d94b710100000000ba40aa01000000005d205501000000003e158e01000000003e158e01000000000000000,0x20002400011000440000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,95],⟨[0,1,2],[3]⟩⟩,[(17037,.vote 0 1),(39422,.vote 5 6),(6947,.vote 8 9),(11260,.nested 8 9),(18297,.late 3 10),(7037,.slope 7 8)],0x100000010ac6385010000000f6ffbc8110000000ea0e84a010000000ea0e84a010000000c956d0f010000000d87a885a10000000c956d0f010000000a89f1d401000000087e7699010000000672fb5e0100000005e22f7f0100000004b809d00100000006ebcd8b0100000005a9a6d70100000004b809d001000000053e33840100000003eea6a3010000000192a90e010000000192b7b40100000000c9632d010000000192b7b401000000025bfd95010000000192a90e01000000000000000,0x240000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,95],⟨[0,1,2,3],[5]⟩⟩,[(56887,.vote 0 1),(13141,.vote 5 6),(6493,.vote 8 9),(323,.gap 5 6),(4391,.both 7 8),(7026,.nested 8 9),(11739,.late 5 10)],0x10000000b05a041e100000009b5c540e100000009015399c10000000865ea3fe10000000a3ca39ee100000008ecc89de1000000079ced9ce100000007160d5491000000060bccd15100000006ac2cb9d100000005448aa13100000004765b273100000003ad5e843100000003291c6661000000038307414100000002a240bcb1000000010dae160100000003832277d100000002a2576a31000000010dc03a610000000194992fb1000000010db8e761000000000000000,0x8000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,95],⟨[0,1,2,3,5],[]⟩⟩,[(942,.height 7),(1695,.height 9),(85244,.vote 0 1),(5959,.vote 3 4),(4579,.vote 5 6),(828,.vote 8 9),(753,.nested 8 9)],0x1000000022b0bacc1000000022b0bacc100000001df99b5c10000000245ff16c100000001fa8d1fc100000001af1b28c100000001880c3a310000000148bb4601000000014bf08061000000010d74686100000000fd43d0c100000000ccc543c100000000a1a97f8100000000b3ac18010000000086c112010000000035e6d40100000000b39b9d410000000086b356610000000035dbd7810000000050da3e010000000035e6d401000000000000000,0x10042400,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,127],⟨[0,1,2],[3]⟩⟩,[(73405,.vote 0 1),(8628,.vote 7 8),(4672,.vote 8 9),(4432,.late 3 8),(4432,.late 3 9),(4432,.late 3 10)],0x10000000c620370010000000b95a2e6010000000ae59ca0010000000ae59ca001000000096935d0010000000a9809060100000009e802c001000000086b9bf00100000007eccf000100000006ef352001000000076e02100100000005f19b400100000004f401600100000003f667800100000002f8cda00100000003779a9001000000027a00b00100000000fd99e00100000002f8cda00100000000fd99e00100000000fd99e001000000000000000,0x603000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,127],⟨[0,1,2,3],[5]⟩⟩,[(73180,.vote 0 1),(6160,.vote 7 8),(3407,.vote 8 9),(3047,.both 7 8),(5676,.both 8 9),(8530,.late 5 10)],0x10000000817922a61000000072386946100000006a06887a1000000062f7afe61000000077ab379610000000686a7e36100000005929c4d610000000541d7b31100000004a4f902110000000556fc25a10000000462f08fa1000000034ceff1b100000002b01140b1000000023179f9e1000000026a6a882100000001d3ee2b9100000000bb2dc381000000023167452100000000bb1e72e100000000bb2a5f61000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,127],⟨[0,1,2,3,5],[]⟩⟩,[(997,.height 7),(997,.height 8),(997,.height 9),(85892,.vote 0 1),(6703,.vote 3 4),(2516,.vote 7 8),(1896,.vote 8 9)],0x10000000273896a010000000273896a01000000021df6ad0100000002900fa901000000023a7cec0100000001e4ea2f0100000001c863f001000000018f57720100000001abddb10100000001564af401000000011d3e760100000000e431f80100000000ab257a0100000000c7abb901000000008e9f3b0100000000390c7e0100000000ab257a0100000000390c7e0100000000390c7e01000000000000000,0x900048048000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,175],⟨[0,1,2],[3]⟩⟩,[(54507,.vote 0 1),(21098,.vote 6 7),(12744,.vote 7 8),(5826,.late 3 9),(5826,.late 3 10)],0x10000000d05a9f8010000000c34b4c8410000000bb84c2c010000000bb84c2c010000000a6aee60010000000b0530de810000000a6aee6001000000091d909401000000091d90940100000007d032c8010000000682d4fc0100000005357730010000000535773001000000045738a80100000003416a7e01000000029abb980100000001f40cb201000000014d5dcc01000000029abb980100000001f40cb201000000014d5dcc01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,175],⟨[0,1,2,3],[5]⟩⟩,[(65850,.vote 0 1),(15521,.vote 6 7),(9732,.vote 7 8),(4449,.late 5 9),(4449,.late 5 10)],0x100000009f1bcfc0100000008f32a1601000000086a63ef4100000007f497300100000008f32a160100000007f497300100000006f6044a0100000006f6044a0100000005f771640100000004f8de7e0100000003fa4b980100000003fa4b98010000000350945401000000027c6f3f0100000001fd25cc01000000017ddc590100000000fe92e60100000001fd25cc01000000017ddc590100000000fe92e601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,175],⟨[0,1,2,3,5],[]⟩⟩,[(1303,.height 8),(1303,.height 9),(81463,.vote 0 1),(8558,.vote 3 4),(4521,.vote 6 7),(2851,.vote 7 8)],0x100000002e9952401000000029f063a010000000254775001000000029f063a0100000002547750010000000209e866010000000209e8660100000001bf597c010000000174ca9201000000012a3ba801000000012a3ba80100000000f8870c0100000000ba65490100000000951dd401000000006fd65f01000000004a8eea0100000000951dd401000000006fd65f01000000004a8eea01000000000000000,0x400000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,95,191],⟨[0,1,2],[3]⟩⟩,[(63502,.vote 0 1),(16504,.vote 6 7),(9418,.vote 7 8),(5288,.late 3 9),(5288,.late 3 10)],0x10000000bd1d160010000000b1427ffa10000000aa33c70010000000aa33c70010000000974a780010000000a00ab42010000000974a780010000000846129001000000084612900100000007177da00100000005e8e8b00100000004ba53c001000000051f30100100000003f09b200100000002f4745801000000025d29e00100000001c5df6801000000012e94f00100000001c5df6801000000012e94f001000000000000000,0x1000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,191],⟨[0,1,2,3],[5]⟩⟩,[(90924,.vote 0 1),(551,.vote 6 7),(4263,.late 5 9),(4263,.late 5 10)],0x1000000079f72500100000006ab840601000000062875b6c100000005b795bc0100000006ab84060100000005b795bc0100000004c3a7720100000005347e2a010000000438ae0d8100000003cfb92801000000032d1a4c010000000421089601000000032d1a4c010000000261d3b90100000001e7dc9401000000016de56f0100000000f3ee4a01000000016de56f0100000000f3ee4a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,191],⟨[0,1,2,3,5],[]⟩⟩,[(1277,.height 8),(1277,.height 9),(88590,.vote 0 1),(8804,.vote 3 4),(53,.vote 6 7)],0x1000000024890700100000001ff7e620100000001b66c540100000001ff7e620100000001b66c5401000000016d5a46010000000188bdfe01000000013ee9d881000000012448380100000000f3918401000000013ca3920100000000f391840100000000b6ad23010000000092241c01000000006d9b15010000000049120e01000000006d9b15010000000049120e01000000000000000,0x20001200100008,10⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,255],⟨[0,1,2],[5]⟩⟩,[(91382,.vote 0 1),(453,.vote 8 9),(4083,.late 5 9),(4083,.late 5 10)],0x100000006ba9b4261000000074d0c900100000006636afe0100000005e5e54dc10000000579c96c0100000006636afe010000000579c96c01000000049027da010000000504f25bd10000000413878e0100000003a68648010000000317bb1b01000000042ec7df810000000345264d81000000025b84bb8100000001d3432401000000015e725b0100000000e9a1920100000000e9a19201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,255],⟨[0,1,2,5],[]⟩⟩,[(1252,.height 8),(1252,.height 9),(88593,.vote 0 1),(8903,.vote 3 4)],0x10000000284c29801000000023d1ec00100000001f57ae80100000001add7100100000001f57ae80100000001add7100100000001663338010000000184e726d1000000013b375001000000011e8f600100000000eeccd0010000000142614c0100000000fabd740100000000b3199c01000000008f47b001000000006b75c4010000000047a3d8010000000047a3d801000000000000000,0x800090090008,10⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,351],⟨[0,1,2],[]⟩⟩,[(4850,.height 9),(77985,.vote 0 1),(3578,.vote 6 7),(8491,.vote 7 8),(433,.successor 4),(95,.successor 5),(866,.successor 6),(2594,.both 7 8),(1108,.successor 8)],0x1000000056fc2726100000005776259e100000004ef45616100000004e82cf961000000046c85b361000000049a5b1961000000041bfc066100000003b91b866100000003ec3968010000000345a1502100000002d27e28c10000000238a7d5c1000000019ec806a10000000151d933a10000000104e7e1410000000256cd66a100000001cc07319100000000d61e740100000000e6d14ca10000000099e74d41000000000000000,0xd000001000000000d6b00000000000000048800000000001220000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,383],⟨[0,1,2],[]⟩⟩,[(4819,.height 9),(77639,.vote 0 1),(4017,.vote 6 7),(9359,.vote 7 8),(312,.successor 4),(624,.successor 6),(2475,.both 7 8),(755,.successor 8)],0x10000000575a8ef110000000576969ad100000004f128afb100000004f11e839100000004702c429100000004a9d3c8110000000428e1871100000003b9c9961100000004045f4671000000035ab58f3100000002c9fb5ba1000000023c5c79a100000001a440cef1000000015843aef1000000010c4d3de1000000029698486100000001e0b7955100000000e88b40010000000098079de1000000000000000,0x1a000001000000000035ac00000000000000000244000000000000091000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,511],⟨[0,1,2],[3]⟩⟩,[(32411,.vote 7 8),(7156,.successor 1),(7156,.gap 7 8),(53277,.late 3 10)],0x10000003657e5500100000035f187942100000030c9fef7010000003263772f010000002c6f32c80100000030c9ff49210000002ba276ac010000002747aa7d0100000025712637c100000020dc21dc0100000022202232010000001c2bddcb010000001a92659301000000156add4801000000104354fd010000001a3745f0010000001376456d010000000be888ce01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,511],⟨[0,1,2,3],[5]⟩⟩,[(47452,.vote 7 8),(5563,.successor 2),(5563,.gap 7 8),(41421,.late 5 10)],0x100000029515f9e01000000254f77c801000000254f683c21000000214d8ff20100000027cc1a4c01000000232b09d5010000001e89f95e010000001dead0bd0100000019e8e8e7010000001a8811880100000015e701110100000014a8afcf0100000010a6c7f9010000000ca4e023010000001461bbbf010000000f2182a701000000094220ee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95,511],⟨[0,1,2,3,5],[]⟩⟩,[(4254,.height 9),(86624,.vote 0 1),(9122,.vote 7 8)],0x100000004475f0a0100000004475f0a0100000003cda9d00100000004475f0a0100000003cda9d0010000000353f496010000000353f4960100000002da3f5c0100000002da3f5c0100000002608a220100000002608a220100000001e6d4e801000000016d1fae0100000001e6d4e801000000016d1fae0100000000f36a7401000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,127,3],⟨[0,1,2],[]⟩⟩,[(25951,.height 9),(48976,.vote 8 9),(9373,.wait 7 8 7),(15700,.nested 8 9)],0x10000001bb6327e610000001ac95ed7a10000001867455d21000000185340e37100000014fc7e877100000017aab64d7100000015348b0f7100000011ddc8b3710000001178d3ddd10000000e832174210000000eb298b7110000000b74fdb7710000000b74f2f601000000092a5a810100000006dfc20c0100000005ba8092f1000000024a9122010000000fa5c7e3610000000d744e18610000000d744e18610000000b42d44d610000000c0a46877100000009d8ccbc71000000092a81dec100000007a36e0e2100000007d2e5511100000005ba92e27100000004953f9001000000036fefac01000000024a9fc801000000024aa286c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,5],⟨[0,1,2],[]⟩⟩,[(20521,.height 9),(7227,.vote 7 8),(52427,.vote 8 9),(7411,.wait 7 8 7),(12414,.nested 8 9)],0x10000001578cb74e10000001656c63d2100000013b2df3ba1000000130149cea1000000110ef83a210000001460b9bcd100000011bcd2bb510000000f18ebb9d10000000e6c0df0910000000c489652610000000cd57f7bb10000000a457bebd1000000090f5fc401000000073f808b81000000056fa153010000000487a7ad1100000001cfe2e2010000000c5f6662210000000aa370d1a100000008e77b41210000000b77789aa100000009bb830a2100000007ff8d79a1000000073f69224100000006577b5ac100000007179fb221000000056f8d9341000000039fb71e0100000002b7c9568100000001cfdb8f0100000001cfd67541000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,7],⟨[0,1,2],[]⟩⟩,[(9123,.height 9),(53538,.vote 0 1),(8133,.vote 7 8),(20392,.vote 8 9),(3295,.wait 7 8 7),(5519,.nested 8 9)],0x1000000098bab7041000000099f683be100000008c1defa210000000872ebcba100000007956289e100000008d13118a100000007f3a7d6e100000006c72b66a10000000671bdcdc100000005a386aa8100000005f8f4436100000004d54f874100000004071585010000000338de61c1000000026aa73e8100000002038fb8d100000000ce38f80100000004bac2222100000003f5622de10000000453a77ae1000000038e4786a10000000338d9edc100000002d1bf468100000003272cdf61000000026aa49f41000000019c6a9d0100000001354ff5c100000000ce354e8100000000ce3a0241000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,11],⟨[0,1,2],[]⟩⟩,[(8979,.height 9),(65614,.vote 0 1),(16732,.vote 8 9),(3243,.wait 7 8 7),(5432,.nested 8 9)],0x10000000928c804d100000009139104310000000815f7a101000000086a9f64e10000000742e0f1e100000008097517b1000000070890eeb1000000062e870fb1000000060b98c47100000005056fa1e10000000515dc0cf100000003f6d1949100000003f6ce0a01000000032bd808010000000260e2060100000001fb6a8f9100000000caf6020100000004a7adc6a100000003e56a54a100000003682a08b1000000032bdadd4100000002a48d9be100000002b4fa06f100000001fb6a8f910000000195ec0401000000013071030100000000caf6020100000000caf8d741000000000000000,0x2000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,15],⟨[0,1,2],[]⟩⟩,[(7715,.height 9),(69800,.vote 0 1),(15032,.vote 8 9),(2786,.wait 7 8 7),(4667,.nested 8 9)],0x100000007d1a7a28100000007cc7d2c7100000006f29707e100000006f88fe861000000063d3717a100000006e7d70d71000000060b1cb471000000054fc3e3b10000000531c2619100000004507fee81000000045e9b26010000000367f94881000000036802dd0100000002b99c41c1000000020b35a68100000001b3f8c46100000000ae6870010000000358fa8c8100000002ed565bb100000002b98ce7010000000245469e81000000025361d60100000001b3f43081000000015cc98d0100000001059729c100000000ae64c68100000000ae5e9381000000000000000,0x6000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,21],⟨[0,1,2],[]⟩⟩,[(3081,.height 9),(70736,.vote 0 1),(19350,.vote 3 4),(177,.vote 7 8),(3616,.vote 8 9),(42,.successor 6),(1140,.both 7 8),(1857,.nested 8 9)],0x100000002fc44710100000002fc44710100000002a41e860100000002a41e8601000000024bf89b0100000002f2301ac1000000028cc1eb01000000022887594100000001f638624100000001c088448100000001c522c5610000000165b3982100000001412127c1000000011814bb8100000000d20f000100000000af145fa1000000004609b00100000001b70482c100000001749b2b01000000013365714100000000ee6b348100000000f305b56100000000b69b60210000000068fc83810000000045fba0010000000046069c81000000000000000,0x0,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,127,23],⟨[0,1,2],[]⟩⟩,[(3353,.height 9),(73185,.vote 0 1),(14665,.vote 3 4),(983,.vote 7 8),(4509,.vote 8 9),(46,.successor 6),(1240,.both 7 8),(2021,.nested 8 9)],0x1000000033fceb981000000033fceb98100000002dfe09e8100000002dfe09e81000000027ff283810000000332ff124100000002e1858701000000027473c64100000002229ff00100000001fec15841000000020f05eea100000001a72b3ce1000000015d8cab010000000130de11c100000000e49e388100000000be7b8cc1000000004c37b8010000000198ab5c410000000151b57781000000010ab9464100000001264785c100000000e488b001000000007252c5c1000000004c2ec881000000004c2b1f01000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,31],⟨[0,1,2],[]⟩⟩,[(4331,.height 9),(73044,.vote 0 1),(6158,.vote 7 8),(13955,.vote 8 9),(35,.successor 6),(942,.both 7 8),(1535,.nested 8 9)],0x100000004a94da64100000004a94da641000000042d647541000000042d64754100000003b17b4441000000046c48ec0100000003f05fbb010000000380718e4100000003378d2ea100000002fa887461000000030f7431c1000000028d86e541000000023bc495e100000001e6c9d3210000000179d371410000000110509771000000009ffd080100000001007d6e4100000000ca92d86100000000df7e95c100000000ad8fcd410000000056d13f210000000039d961410000000039dd0ac1000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,47],⟨[0,1,2],[]⟩⟩,[(3870,.height 9),(68789,.vote 0 1),(3462,.vote 4 5),(7908,.vote 7 8),(15600,.vote 8 9),(3,.successor 4),(7,.successor 6),(137,.both 7 8),(224,.nested 8 9)],0x1000000051f3d49a100000004fd14029100000004a716456100000004b0cdcda100000004422b0ca100000004419fe3a100000003d2fd22a100000003648da6a1000000036402fff100000002f79b88f100000002f75a2041000000028b0253e100000002829dc951000000021627ac5100000001a99c18a100000000e174e14100000000d0a034010000000021822ff1000000001d6ad2f1000000001921b7e10000000010bd2d51000000000c972a5100000000085bb0a100000000086a56a1000000000000000,0x200000000000000a000000200000290000002000040000000000010000000008000002800200040000080000000001000002000000000000000005000001000080000040000000000000000100000000000000000020000040010000200000080000020000000000000002000000000000000006,9⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,63],⟨[0,1,2],[3]⟩⟩,[(43845,.vote 0 1),(16813,.vote 8 9),(269,.successor 6),(7327,.both 7 8),(11939,.nested 8 9),(19805,.late 3 10)],0x10000001330d263e10000001200648e0100000010fa323ce100000010fa323ce10000000ec39215e10000001020bc7fe10000000f1a8a2ec10000000ceb9c3ec10000000c9677c3010000000b229023110000000a853004f100000008ca77bb9100000008104948b1000000070860dbf100000005464dfee1000000046534fff100000001c2189c0100000005dc464f1100000004653a359100000002a32355f100000001c21cc6e100000001c211ca61000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,63],⟨[0,1,2,3],[5]⟩⟩,[(63224,.vote 0 1),(10995,.vote 8 9),(176,.successor 6),(4802,.both 7 8),(7824,.nested 8 9),(12979,.late 5 10)],0x10000000c9388e2410000000b2033d9410000000a58b2b92100000009acded0410000000b593b7b0100000009e5e6720100000008779a7901000000083fce8bb1000000074c144c6100000006e4fd36e100000005c2d989210000000548c6a5a1000000049bd3bea10000000374e94f4100000002e16cc4910000000126f8b20100000003d72a366100000002e16bcc2100000001ba6601a10000000126f7eb410000000126f7eb41000000000000000,0x200000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,127,63],⟨[0,1,2,3,5],[]⟩⟩,[(2371,.height 9),(81977,.vote 0 1),(6582,.vote 3 4),(2913,.vote 7 8),(3819,.vote 8 9),(32,.successor 6),(877,.both 7 8),(1429,.nested 8 9)],0x1000000020858a2a1000000020858a2a100000001c482e9a10000000238a0412100000001f4ca882100000001b1df2f210000000182854e3100000001792fc77100000001785b14810000000143588a6100000000f729a11100000000d78e32d100000000a1b03aa10000000086b72c610000000035e6d40100000000bc87e17100000000a1a40e610000000050cd20d10000000035e292a10000000035dee921000000000000000,0x44008220000,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,95],⟨[0,1,2],[3]⟩⟩,[(58013,.vote 0 1),(8090,.vote 7 8),(7145,.vote 8 9),(5073,.both 7 8),(8116,.nested 8 9),(13562,.late 3 10)],0x10000000ce68e92a10000000c16174ee10000000b628b84a10000000b628b84a100000009de8876a10000000b233803e10000000a6fac39a100000008eba92ba10000000865305b71000000077251107100000008f6532241000000074d9922e10000000547d459d10000000454f50ed100000003a6cd8da1000000030b0c038100000001379f640100000004b3a5444100000003a6baf6e100000001378ec5a100000001379d6ba1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,95],⟨[0,1,2,3],[5]⟩⟩,[(69089,.vote 0 1),(6325,.vote 7 8),(5245,.vote 8 9),(3668,.both 7 8),(5868,.nested 8 9),(9805,.late 5 10)],0x100000009539d7681000000083b177f8100000007a4603fa1000000072291888100000008a408bb81000000078b82c4810000000672fccd810000000611c229c100000005622d6ec1000000067ab7c7010000000547a65f8100000003d1490b410000000321b4504100000002a3cece8100000002333c322100000000e146e60100000003663fa20100000002a3d1ad8100000000e141028100000000e14fa881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,95],⟨[0,1,2,3,5],[]⟩⟩,[(1042,.height 7),(1876,.height 9),(85572,.vote 0 1),(6440,.vote 3 4),(2392,.vote 7 8),(1844,.vote 8 9),(834,.nested 8 9)],0x1000000026637fd81000000026637fd810000000212bbeb81000000028407d38100000002308bc18100000001dd0faf8100000001bf3fd9810000000189939d8100000001bf3fd9810000000165ccae01000000011847b58100000000e29b798100000000b2e6570100000000950f2e01000000003b9fac0100000000ee90ff8100000000b2edaa01000000003ba6ff01000000003b9fac01000000000000000,0x900048048000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,127],⟨[0,1,2],[3]⟩⟩,[(62997,.vote 0 1),(7901,.vote 7 8),(6489,.vote 8 9),(4288,.both 7 8),(6861,.nested 8 9),(11464,.late 3 10)],0x10000000ae7a8efc10000000a37716cc1000000099fac17c1000000099fac17c10000000857af3fc1000000096a22d4c100000008d25d7fc1000000078a60a7c10000000718b6c3c1000000064b682bc10000000731408341000000062c5f41010000000476b45bc100000003a965c3c100000003162e6581000000029279f881000000010762c201000000031636fb01000000010768e1810000000107653801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,127],⟨[0,1,2,3],[5]⟩⟩,[(71415,.vote 0 1),(6402,.vote 7 8),(4965,.vote 8 9),(3265,.both 7 8),(5224,.nested 8 9),(8729,.late 5 10)],0x1000000084da726a10000000753ea0ba100000006cdbceb41000000065a2cf0a100000007b1539ea100000006b79683a100000005bdd968a100000005674d7b7100000004caf9f3710000000579fc084100000004b357a6e1000000036617f9d100000002c9c471d10000000259abfda100000001f564858100000000c88ec6010000000259ab54e100000000c88e71a100000000c88e71a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,127],⟨[0,1,2,3,5],[]⟩⟩,[(1017,.height 7),(1831,.height 9),(85695,.vote 0 1),(6914,.vote 3 4),(2243,.vote 7 8),(1484,.vote 8 9),(814,.nested 8 9)],0x100000002577c048100000002577c0481000000020600a481000000027494bf810000000223195f8100000001d19dff8100000001b48544810000000180229f8100000001a8e04f81000000015d376a0100000001118e848100000000dd2bdf8100000000ae9bb50100000000917ba701000000003a31760100000000aea30801000000003a38c901000000003a317601000000000000000,0x5002408c000,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,175],⟨[0,1,2],[3]⟩⟩,[(28508,.vote 0 1),(43183,.vote 6 7),(2656,.late 3 9),(17988,.late 3 10),(7666,.slope 8 9)],0x100000012c9aa6a01000000115773d6e1000000107b093e01000000107b093e010000000e2c6812010000000f3db5e4810000000e2c6812010000000bddc6e6010000000bddc6e601000000098f25ba010000000740848e0100000004f1e3620100000004f1e3620100000003ca92cc0100000002a34236010000000375f1c201000000024ea12c01000000049d4258010000000375f1c201000000024ea12c01000000000000000,0x1040000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,175],⟨[0,1,2,3],[5]⟩⟩,[(53860,.vote 0 1),(27602,.vote 6 7),(1815,.late 5 9),(11753,.late 5 10),(4969,.slope 8 9)],0x10000000c6303c9010000000aded4c9010000000a0e45e901000000095aa5c9010000000aded4c901000000095aa5c90100000007d676c90100000007d676c901000000065247c90100000004ce18c9010000000349e9c9010000000349e9c9010000000287d2490100000001c5bac901000000024646800100000001842f000100000003085e0001000000024646800100000001842f0001000000000000000,0x20800000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,175],⟨[0,1,2,3,5],[]⟩⟩,[(1577,.height 8),(1577,.height 9),(87089,.vote 0 1),(6694,.vote 3 4),(3062,.vote 6 7)],0x100000002ff02fb0100000002a4c66501000000024a89cf0100000002a4c66501000000024a89cf0100000001f04d390100000001f04d3901000000019610a3010000000187068a01000000012cc9f4010000000168f25801000000012cc9f40100000000e197770100000000875ae101000000005a3c960100000000b4792c0100000000875ae101000000005a3c9601000000000000000,0x3003000808000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,191],⟨[0,1,2],[3]⟩⟩,[(41519,.vote 0 1),(33300,.vote 6 7),(2087,.late 3 9),(16091,.late 3 10),(7002,.slope 8 9)],0x100000010671f96010000000f21222cc10000000e5f0bf0010000000e5f0bf0010000000c56f84a010000000d47a071410000000c56f84a010000000a4ee4a4010000000a4ee4a4010000000846d0fe01000000063ebd58010000000436a9b201000000053ab3850100000003329fdf01000000022e960c01000000030c1d7901000000020813a601000000030c1d7901000000020813a601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,191],⟨[0,1,2,3],[5]⟩⟩,[(60957,.vote 0 1),(21966,.vote 6 7),(1485,.late 5 9),(10890,.late 5 10),(4702,.slope 8 9)],0x10000000b33dc5d0100000009d1cf2801000000091396ce61000000086fc1f30100000009d1cf2801000000086fc1f301000000070db4be01000000070db4be0100000005aba7890100000004499a540100000002e78d1f010000000398901001000000023682db0100000001857fea0100000002131ecc010000000162148801000000021308d301000000016205e201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,127,191],⟨[0,1,2,3,5],[]⟩⟩,[(1514,.height 8),(1514,.height 9),(87054,.vote 0 1),(6885,.vote 3 4),(3033,.vote 6 7)],0x100000002e05ebe010000000289bd020100000002331b46010000000289bd020100000002331b460100000001dc798a0100000001dc798a010000000185d7ce0100000001776784010000000120c5c80100000001776784010000000120c5c80100000000d89456010000000081f29a010000000056a1bc010000000081f29a010000000056a1bc01000000000000000,0x1002000808000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,255],⟨[0,1,2],[3]⟩⟩,[(83097,.vote 0 1),(3345,.vote 8 9),(6779,.late 3 9),(6779,.late 3 10)],0x10000000ce120f1010000000bf2f3c5410000000b5d3b2f010000000b5d3b2f0100000009d9556d010000000a8cd3a8c100000009d9556d0100000008556fab0100000008556fab0100000006d189e90100000006d189e901000000054da427010000000761172d8100000005dd316b8100000004594ba9810000000245d8a3010000000183e5c2010000000183e5c201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,255],⟨[0,1,2,3],[5]⟩⟩,[(87632,.vote 0 1),(2338,.vote 8 9),(5015,.late 5 9),(5015,.late 5 10)],0x100000009872a45010000000868345b0100000007ce07b7c100000007493e71010000000868345b0100000007493e7101000000062a488701000000062a488701000000050b529d01000000050b529d0100000003ec5cb301000000056fa8a6010000000450b2bc010000000331bcd20100000001ae70df01000000011ef5ea01000000011ef5ea01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,255],⟨[0,1,2,3,5],[]⟩⟩,[(1430,.height 8),(1430,.height 9),(89414,.vote 0 1),(7189,.vote 3 4),(537,.vote 8 9)],0x100000002b783c2010000000265b07e010000000213dd3a010000000265b07e010000000213dd3a0100000001c209f60100000001c209f601000000017036b201000000017036b201000000011e636e010000000187425a8100000001356f168100000000e39bd281000000007abce6010000000051d344010000000051d34401000000000000000,0x800400008,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,383],⟨[0,1,2],[3]⟩⟩,[(54788,.vote 7 8),(82,.wait 7 8 7),(45130,.late 3 10)],0x10000003266a1e9c10000002f5dd71da10000002d5b73ebc10000002d5b73ebc1000000285045edc10000002aa817500100000028529e83c100000023477085c100000023455045810000001e3c7add810000001e3e9b1dc10000001933a57581000000192e839e010000001425ae36010000000f1cd8ce010000000a209fab010000000a165bfc01000000000521d781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,383],⟨[0,1,2,3],[5]⟩⟩,[(42865,.vote 0 1),(11320,.vote 7 8),(14809,.wait 7 8 7),(31006,.late 5 10)],0x10000001c2fdfcce100000018b8c912e100000016dc2ea5a10000001541b258e10000001a60796de100000016e962b3e100000013724bf9e100000011f25993c10000001022f334c100000011a2e59ae10000000e538cd5c10000000ab4b0360100000008e549d7010000000715e378010000000d304c98b100000006ee2d7401000000039edc9fc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,383],⟨[0,1,2,3,5],[]⟩⟩,[(3726,.height 9),(86681,.vote 0 1),(804,.vote 3 4),(3509,.vote 7 8),(160,.successor 5),(777,.successor 6),(2172,.both 7 8),(1395,.successor 8),(777,.slope 4 5)],0x100000002a386358100000002a3863581000000023d800b8100000002f7e5548100000002a38635810000000269f5e181000000024f1d2441000000020c6c634100000001ce62dc0100000001c9c9bd81000000014d7878c1000000010ac7b7c100000000c81baa81000000014d7f8661000000008561820100000000856ae981000000000000000,0x2800480200a6024014c00020,8⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,511],⟨[0,1,2],[3]⟩⟩,[(35079,.vote 0 1),(39145,.vote 7 8),(3639,.successor 1),(1819,.successor 3),(20318,.late 3 10)],0x100000015c58d970100000015bdc9031100000013b0d61a0100000013b993a68100000011a850ed81000000139f8599c1000000118e3ce7010000000f7d08d4010000000fe51e56010000000d9fd0dc010000000d9fd0dc010000000b5a8362010000000b5a836201000000091535e80100000006cfe86e0100000006cfe86e01000000048a9af401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,511],⟨[0,1,2,3],[5]⟩⟩,[(83325,.vote 0 1),(2354,.successor 2),(1177,.successor 4),(13144,.late 5 10)],0x10000000c81ed06710000000b301acc410000000b39bb0d0100000009e358e7010000000b1ec9580100000009c8686b010000000872077e0100000008f1fdcb010000000709b0e901000000075843a80100000005e03620010000000779f04301000000059cdcea010000000468289801000000046828980100000002f01b1001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127,511],⟨[0,1,2,3,5],[]⟩⟩,[(3299,.height 9),(87233,.vote 0 1),(1573,.vote 3 4),(7895,.vote 7 8)],0x10000000351776101000000035177610100000002f314c801000000035177610100000002f314c8010000000294b22f010000000294b22f0100000002364f960100000002364f960100000001d7ecfd0100000001d7ecfd0100000001798a6401000000011b27cb01000000011b27cb0100000000bcc53201000000000000000,0x10000080000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,175],⟨[0,1,2],[]⟩⟩,[(5108,.height 8),(72689,.vote 0 1),(6634,.vote 5 6),(15555,.vote 6 7),(1,.successor 4),(14,.both 6 7)],0x100000005b4c972a100000005b4d0c5a10000000522aca9a10000000522a556a10000000490888da1000000052280b7a1000000049063eea100000003fe4eaf01000000036c401f4100000002da060a410000000247645b6100000001b5ae52c10000000126666c610000000125e3398100000001244838010000000001427a610000000000cd80c1000000000000000,0xd6000240000006b00004800008000000480000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,191],⟨[0,1,2],[]⟩⟩,[(6061,.height 8),(85825,.vote 0 1),(6554,.vote 6 7),(1560,.both 6 7)],0x10000000599530e010000000599530e0100000004ebeaf70100000004ebeaf701000000043e82e00100000004ebeaf701000000043e82e001000000039462948100000003cadbbf01000000031d73a801000000023302cf8100000001b5844c0100000002f1388f81000000021a767c01000000015ad02e01000000005fd32701000000000000000,0x48004000460000000000080000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,255],⟨[0,1,2],[3]⟩⟩,[(48340,.vote 6 7),(5470,.successor 1),(5470,.gap 6 7),(40721,.late 3 9)],0x1000000254a58bf0100000024e2148b61000000210b8ef9010000002292cdaa010000001e05c4270100000020bd5d9ea10000001cccc533010000001978baa4010000001a153a1e010000001588309b01000000105ea79e010000000c6e1d95010000001409a47a010000000ee01b7d01000000091a130601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,255],⟨[0,1,2,3],[5]⟩⟩,[(21684,.vote 0 1),(44758,.vote 6 7),(4737,.successor 2),(2369,.successor 4),(26452,.late 5 9)],0x10000001935044eb10000001689ca680100000016974e878100000013e64f11010000001675620a8100000013c45ce181000000111357b8810000001200907b010000000e406f06010000000bd330f00100000008de64b4010000000c16f803010000000856d68e0100000005e9987801000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,255],⟨[0,1,2,3,5],[]⟩⟩,[(4313,.height 8),(85104,.vote 0 1),(4035,.vote 3 4),(6548,.vote 6 7)],0x1000000045690330100000003db2ad801000000035fc57d0100000003db2ad801000000035fc57d0100000002e460220100000002e46022010000000268fac70100000001ed956c01000000017230110100000001ed956c01000000017230110100000000f6cab601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,3],⟨[0,1,2],[]⟩⟩,[(7958,.height 8),(56505,.vote 0 1),(7465,.vote 6 7),(20223,.vote 7 8),(108,.successor 5),(2944,.both 6 7),(4797,.nested 7 8)],0x100000007fcbce40100000007aba6394100000006f63b5a4100000006f7c6dc4100000005f4e02c8100000006b010b4c100000005eeb2248100000004f1fc4cc10000000533af84c1000000043d2a850100000002d3712d41000000021e99c58100000001c423ff8100000000b4dfb60100000004745e560100000003c84ca74100000003c9d829410000000321615481000000031b334c810000000278ed4fc100000002baa087c1000000021e8b6301000000010f41e64100000000b4da598100000000b4d6b001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,5],⟨[0,1,2],[]⟩⟩,[(4560,.height 8),(61038,.vote 0 1),(12669,.vote 3 4),(4918,.vote 6 7),(12318,.vote 7 8),(62,.successor 5),(1687,.both 6 7),(2749,.nested 7 8)],0x100000004dbb8dd21000000052c253e210000000496053c6100000003d6cbfd210000000369c538e100000003fc5906a100000003663904e100000002d56b46d100000002fb0a9581000000026dc90121000000019e86bbf10000000136e48ae1000000010310b3310000000067a0520100000002f2337b21000000028fe3a26100000001cb43f0e1000000022a0795a100000001c7b7bce1000000016aba27d100000001905976810000000136e80b21000000009b75eef10000000067a3e6e10000000067a03d61000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,7],⟨[0,1,2],[]⟩⟩,[(5764,.height 8),(73006,.vote 0 1),(3577,.vote 6 7),(11966,.vote 7 8),(78,.successor 5),(2133,.both 6 7),(3475,.nested 7 8)],0x1000000058ef171e1000000058e3303e1000000050acd51e100000004da3522610000000450628aa100000004d7f9d861000000044bebf6a10000000394dfcc7100000003c4884d810000000311f86561000000020be947d10000000188f684a100000001477fe2210000000082fa460100000002bd6716e100000002447972a1000000024002dea100000001ca73d77100000001fa1c5881000000018909936100000000c47798d1000000008301f8a1000000008305a221000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,11],⟨[0,1,2],[]⟩⟩,[(6102,.height 8),(75462,.vote 0 1),(3126,.vote 6 7),(9291,.vote 7 8),(83,.successor 5),(2258,.both 6 7),(3679,.nested 7 8)],0x100000005d0e0698100000005be8acf010000000514be7c610000000557b79101000000049132a4c100000005036757c10000000454d2f5c100000003c7ae7ca100000003f8859841000000033b7fc541000000022aa4dd61000000019ff9efc1000000015aae8b11000000008aa52a0100000002e7d0540100000002669dfcc100000001e56b60210000000217c5bac100000001a0127cc100000000d007f461000000008aaf9bc1000000008ab34541000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,15],⟨[0,1,2],[]⟩⟩,[(5082,.height 8),(72781,.vote 0 1),(4093,.vote 6 7),(14818,.vote 7 8),(44,.successor 5),(1210,.both 6 7),(1971,.nested 7 8)],0x1000000051f91fcc1000000051a739001000000048b9d186100000004934abb8100000004114053c10000000483ef754100000003f289c74100000003730ac0a1000000038e224fc100000002f4fca5c1000000022c7215e100000001ae5648c1000000013b6c525100000000b2034a010000000149332bc10000000103ff3da1000000011f16ccc100000000def2c7c1000000006f69dce1000000004a4fb4c1000000004a535e41000000000000000,0x4000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,21],⟨[0,1,2],[]⟩⟩,[(3425,.height 8),(57802,.vote 0 1),(28262,.vote 3 4),(3564,.vote 6 7),(3570,.vote 7 8),(47,.successor 5),(1267,.both 6 7),(2065,.nested 7 8)],0x100000003976ceae10000000398c527e10000000336c7b4e100000002d37204e10000000272cccee100000002fe692a21000000028da696610000000220e65011000000021f84000100000001d2f80ba100000001375c8db100000000e97b1c6100000000c28ef791000000004dd1e00100000001a038ba2100000001565f1661000000011087c01100000000e9826ba10000000074cfddb1000000004dd75c61000000004dd3b2e1000000000000000,0x10000400000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,23],⟨[0,1,2],[]⟩⟩,[(3429,.height 8),(58543,.vote 0 1),(28187,.vote 3 4),(3484,.vote 6 7),(2975,.vote 7 8),(47,.successor 5),(1269,.both 6 7),(2067,.nested 7 8)],0x1000000039876be210000000399cefb210000000337b43c2100000002d441402100000002737ebe2100000002e1b1cd61000000028e5fd8a100000002217fb071000000022025c70100000001d38257610000000137b1dbd100000000e9bf2ea100000000c2dae6a1000000004def2c010000000156a328a10000000110ba967100000000e9b4d3610000000074dbedd1000000004de0d6a1000000004df32621000000000000000,0x2080040000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,31],⟨[0,1,2],[]⟩⟩,[(2352,.height 8),(60604,.vote 0 1),(25907,.vote 3 4),(3850,.vote 6 7),(5924,.vote 7 8),(19,.successor 5),(511,.both 6 7),(833,.nested 7 8)],0x100000002a44abd6100000002a4d5e66100000002618b5661000000021db59d6100000001daf63661000000021d2a746100000001d9dfe461000000019e28d851000000019d96ca010000000162f2d42100000001086cb07100000000cd3d23e10000000093e220710000000056eafa01000000006df26d51000000005e31e621000000002f213f71000000001f672fe1000000001f638661000000000000000,0x1000000000000001000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,47],⟨[0,1,2],[3]⟩⟩,[(51682,.vote 0 1),(12140,.vote 6 7),(26440,.vote 7 8),(6,.both 6 7),(10,.nested 7 8),(9722,.late 3 9)],0x10000000adc7eff410000000a2e26403100000009c658f14100000009c658f14100000008b032e3410000000930e84d8100000008b032e341000000079a101021000000079a887b010000000684569341000000056dbd7e610000000457d8ecc1000000022c765381000000022bb9a00100000000017ecb01000000000129b341000000000065acc100000000005e59c1000000000000000,0x1000000100000002000002000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,63,47],⟨[0,1,2,3],[5]⟩⟩,[(78492,.vote 0 1),(2665,.vote 6 7),(3398,.vote 7 8),(2929,.both 6 7),(4686,.nested 7 8),(7830,.late 5 9)],0x100000006e67bb3210000000606771121000000058e1b8ee10000000526726f2100000006067711210000000526726f21000000044c9691f100000004eb1892b100000003f5e127d100000002803bc451000000021bb0dca100000001c1c5df8100000000b3e6b00100000002b6f5dbc1000000021bb1c8e100000000b3e37ca100000000b3eacfa1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,47],⟨[0,1,2,3,5],[]⟩⟩,[(1046,.height 6),(1883,.height 8),(83914,.vote 0 1),(9461,.vote 3 4),(1289,.vote 6 7),(1570,.vote 7 8),(837,.nested 7 8)],0x10000000286748dc10000000232a7eac100000001dedb47c10000000232a7eac100000001dedb47c1000000018b0ea4c100000001bc628321000000016299486100000000e3755ec100000000b39275810000000095a1aa01000000003bda440100000000ef7237c100000000b3961f01000000003bdded81000000003bda4401000000000000000,0x4080209008,9⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,63],⟨[0,1,2],[3]⟩⟩,[(52185,.vote 0 1),(31253,.vote 3 4),(5296,.vote 6 7),(4480,.vote 7 8),(1134,.both 6 7),(1815,.nested 7 8),(3837,.late 3 9)],0x100000004001db10100000003c522df21000000039256aa0100000003248fa30100000002b6c89c0100000002e994d12100000002b6c89c01000000024b640c6100000002882ee841000000022c282d41000000016b110fa1000000012d19874100000000e7b240710000000073b3240100000000d10ec1410000000045b33f410000000045a842c1000000000000000,0x9001200004040240024000480000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,63],⟨[0,1,2,3],[5]⟩⟩,[(81485,.vote 0 1),(2389,.vote 6 7),(3482,.vote 7 8),(2398,.both 6 7),(3836,.nested 7 8),(6410,.late 5 9)],0x100000005a61e57c100000004eeba19c1000000048c326001000000043755dbc100000004eeba19c1000000043755dbc10000000384fc882100000003d8c92b210000000346eaaee1000000020c1e376100000001b9d04ac100000001703b53f1000000009349140100000001b9c90e4100000000933e22c100000000934cc8c1000000000000000,0x1000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,63],⟨[0,1,2,3,5],[]⟩⟩,[(969,.height 6),(1745,.height 8),(83904,.vote 0 1),(9995,.vote 3 4),(1277,.vote 6 7),(1335,.vote 7 8),(775,.nested 7 8)],0x100000002570ffc4100000002096a0e4100000001bbc4204100000002096a0e4100000001bbc42041000000016e1e32410000000194442061000000014c2943a100000000d2d2564100000000a670a481000000008ab02681000000003780fc0100000000a64faf0100000000376eac810000000037725601000000000000000,0x100904818,10⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,95],⟨[0,1,2],[3]⟩⟩,[(60726,.vote 0 1),(33975,.vote 3 4),(2306,.late 3 8),(2764,.late 3 9),(229,.slope 7 8)],0x100000004aa390751000000045c4a481100000004192b3d5100000003881d735100000002f70fa95100000003385ccd4100000002f53dc28100000002642ff8810000000269a5ad0100000001d897e30100000001cdac7a01000000015a415b8100000000d994af0100000000910dca0100000000d994af0100000000910dca01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,95],⟨[0,1,2,3],[5]⟩⟩,[(78397,.vote 0 1),(15721,.vote 3 4),(1049,.vote 7 8),(2416,.late 5 8),(2416,.late 5 9)],0x10000000497145001000000040cd5b001000000033850dc0100000002f8587001000000038297100100000002f8587001000000026e19d001000000026e19d00100000001e3db30010000000208d6f6010000000186a1388100000000cf5df001000000008a3ea00100000000cf5df001000000008a3ea001000000000000000,0x8000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,95],⟨[0,1,2,3,5],[]⟩⟩,[(1206,.height 7),(1206,.height 8),(85968,.vote 0 1),(10785,.vote 3 4),(835,.vote 7 8)],0x100000002058f1e0100000001c08d1a01000000017b8b160100000001c08d1a01000000017b8b16010000000136891201000000013689120100000000f1870e01000000011408100100000000cf060c010000000067830601000000004502040100000000678306010000000045020401000000000000000,0x40041020000d8,11⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,127],⟨[0,1,2],[3]⟩⟩,[(59468,.vote 0 1),(34258,.vote 3 4),(2375,.vote 7 8),(647,.late 3 8),(3252,.late 3 9)],0x100000003fe62f50100000003c27429e1000000038ed5d401000000032636fdc100000002b6a9dcc100000002ee70c5e100000002bad27001000000024b454f0100000002402e710100000001d0a1500100000001ec5a7b01000000017ccd5a0100000001171f140100000000ba14b8010000000025058a01000000000000000,0x820000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,127],⟨[0,1,2,3],[5]⟩⟩,[(76810,.vote 0 1),(17660,.vote 3 4),(1015,.vote 7 8),(2257,.late 5 8),(2257,.late 5 9)],0x10000000449bef30100000003c8996d010000000302110c4100000002c64e6101000000034773e70100000002c64e6101000000024528db01000000024528db0100000001c403550100000001ef927481000000016e6cee8100000000c1b8490100000000812586010000000081258601000000000000000,0x20000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,127],⟨[0,1,2,3,5],[]⟩⟩,[(1211,.height 7),(1211,.height 8),(86094,.vote 0 1),(10649,.vote 3 4),(836,.vote 7 8)],0x10000000207b46f0100000001c2692d01000000017d1deb0100000001c2692d01000000017d1deb010000000137d2a9010000000137d2a90100000000f287670100000001152d080100000000cfe1c6010000000067f0e30100000000454b420100000000454b4201000000000000000,0x4208410040d8,10⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,191],⟨[0,1,2],[]⟩⟩,[(2593,.height 8),(64016,.vote 0 1),(26504,.vote 3 4),(4412,.vote 6 7),(382,.successor 5),(1435,.both 6 7),(658,.successor 7)],0x1000000029184cae10000000299c1c3c1000000024f9210c100000001fd2564e100000001bde38be100000001f2378ae100000001a807d7e1000000016bca7fd10000000166151dc1000000013faf9ca100000000bb8663f1000000008f733ae100000000f895cd51000000006eb8ba0100000000582583e1000000000000000,0x200a6001200000d0034c0005300100014c0000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,3,5,15,15,0,0,0,0,0,0] [0,0,1,3,5,15,31,63,191,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.all validated4)) (Vetted.join (Vetted.all validated5) (Vetted.join (Vetted.all validated6) (Vetted.all validated7)))) (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.all validated9)) (Vetted.join (Vetted.all validated10) (Vetted.join (Vetted.all validated11) (Vetted.all validated12))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated13) (Vetted.all validated14)) (Vetted.join (Vetted.all validated15) (Vetted.join (Vetted.all validated16) (Vetted.all validated17)))) (Vetted.join (Vetted.join (Vetted.all validated18) (Vetted.all validated19)) (Vetted.join (Vetted.all validated20) (Vetted.join (Vetted.all validated21) (Vetted.all validated22)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated23) (Vetted.all validated24)) (Vetted.join (Vetted.all validated25) (Vetted.join (Vetted.all validated26) (Vetted.all validated27)))) (Vetted.join (Vetted.join (Vetted.all validated28) (Vetted.all validated29)) (Vetted.join (Vetted.all validated30) (Vetted.join (Vetted.all validated31) (Vetted.all validated32))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated33) (Vetted.all validated34)) (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37)))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.all validated39)) (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42)))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,3,5,15,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,15,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,21,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,21,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,85],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,87],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,21,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,23,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,23,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,87],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,23,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,31],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,5,15,31,47,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,175],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,47,255],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,31,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,191],false⟩ [⟨[0],[1]⟩],.reserve],.reserve,.reserve],.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,3,5,15,15,0,0,0,0,0,0] [0,0,1,3,5,15,31,63,191,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,1],⟨[0],[]⟩⟩,[(15047,.height 7),(15863,.vote 4 5),(18974,.vote 5 6),(27919,.vote 6 7),(4684,.both 4 5),(7495,.nested 5 6),(10018,.nested 6 7)],0x10000000f4b8873410000000f423c14410000000ddb6410c10000000d5f3af6810000000bef1694010000000cea2a44410000000b3d521281000000095f39d60100000007ef15738100000006be665c01000000059ea633a1000000035f330101000000059ec28be100000002cf67eb8100000002cf5a2fe1000000011fc2fe01000000091cd7fe41000000083c951ac100000007c06c008100000006e0291d0100000007db3ccd4100000006be461a8100000004e02dde0100000003ffeafa81000000035f1d620100000002cf3eb8a1000000011fad0501000000035f3f0b81000000011fc35801000000011fb85b81000000000000000,0x42200000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,2],⟨[0],[1]⟩⟩,[(7654,.vote 5 6),(17144,.vote 5 7),(8290,.vote 6 7),(8415,.both 4 5),(13465,.nested 5 6),(17999,.nested 6 7),(27033,.late 1 8)],0x1000000183a70c0b100000018b199199100000016caf8c7b10000001546b731e10000001336303091000000136fe7dc41000000106d7259210000000f187be3810000000d848ebcc10000000b61287a710000000a18983c11000000060ec64a810000000a18aa9751000000060ed4f9e1000000050c49d9f10000000204edfc010000000f409c48e10000000e5c72f5010000000bbfdeba510000000c189ff4b10000000a18a16f91000000072fbceb31000000060ecda6e1000000050c4546110000000204ea5281000000050c57a1510000000204f901e10000000204e6b261000000000000000,0x60000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,3],⟨[0],[1]⟩⟩,[(5369,.vote 5 6),(14603,.vote 6 7),(10993,.gap 4 6),(8794,.nested 5 6),(24624,.nested 6 7),(35617,.late 1 8)],0x10000001e62a0bc410000001d5ce99ea10000001c3581cb010000001a121474010000001761ef23b100000017c049f48100000013540da901000000127198a341000000106138f7410000000d2f7fcec10000000c491f5e01000000075f12d2010000000b0e913e81000000062486874100000006248faf010000000275064601000000126168b3010000000ec8592eb10000000f26b3ff810000000bf4fad7010000000902262541000000070af01fc100000006248faf01000000027506460100000006248687410000000274fef3010000000275064601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,5],⟨[0],[1]⟩⟩,[(14794,.vote 5 6),(18211,.vote 6 7),(8426,.both 4 5),(13481,.nested 5 6),(18021,.nested 6 7),(27066,.late 1 8)],0x10000001957be227100000017aaf48bc10000001644a1898100000016f3ed5a0100000013d9cd44610000001330e2ca01000000112f474ec100000010db98ed610000000e45680da10000000c215b98c10000000a1bd5dbb10000000610b103810000000919013701000000050dddc131000000050deb7cd100000002058f1e010000000ddae953010000000bc390cc610000000a1bd265c100000008c55c75610000000731f324a10000000610ae3ec1000000050df010b1000000020592c781000000050de37301000000020588afc1000000020593ac41000000000000000,0x50000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,7],⟨[0],[1]⟩⟩,[(16328,.vote 5 6),(21521,.vote 6 7),(7817,.both 4 5),(12507,.nested 5 6),(16718,.nested 6 7),(25109,.late 1 8)],0x1000000172fe72de100000015f4d1c86100000014a8675c41000000143df9bca1000000126a5195b100000011cd9e0cd10000000ff12711310000000eb457a0910000000d3d30cf110000000b40c7f9210000000960b01a0100000005a061cb010000000870b054a100000004b05d14e100000004b061a8c100000001e0230a010000000ae9c56db10000000960ac6e3100000006acb62c1100000005a05edb2100000004b058810100000001e01bb70100000004b06724b100000001e0276d2100000001e02b16a1000000000000000,0x1400000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,11],⟨[0],[1]⟩⟩,[(17098,.vote 4 5),(15495,.vote 5 6),(13183,.vote 6 7),(6820,.both 4 5),(10912,.nested 5 6),(14586,.nested 6 7),(21907,.late 1 8)],0x100000013d2a04c0100000013450223e10000001222fbcf01000000116e340c410000000fbe8f8f4100000012cd6e2281000000105d1200810000000c6bfde7c10000000abc596ac100000009d16c9281000000082e89d7e100000004e8b44f01000000082e9ce2e100000004174bf8a100000004174bf8a100000001a2e936010000000b7054af8100000009d16d288100000004e8b0f081000000041742d0e100000001a2e1e30100000004e8c77f8100000001a2ed2a8100000001a2ed2a81000000000000000,0x494400000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,15],⟨[0],[1]⟩⟩,[(2792,.vote 0 1),(16473,.vote 4 5),(21827,.vote 5 6),(12900,.vote 6 7),(5786,.both 4 5),(9258,.nested 5 6),(12376,.nested 6 7),(18587,.late 1 8)],0x100000010d19ca2c1000000105971a1a10000000f635f4fc10000000eca0028e10000000d5bc2d5e10000000f42f19e010000000de23cf4c10000000a8a1c18a1000000091bdec5a1000000085489434100000006f1127fd1000000042a3efc0100000006f11c6c7100000003788bbb11000000037882935100000001636572010000000854a72cc1000000042a58ed41000000037894e2d10000000163741801000000042a4ae4c1000000016370bd410000000163696a41000000000000000,0xc4800000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,21],⟨[0],[1]⟩⟩,[(66028,.vote 0 1),(10139,.vote 5 6),(7491,.vote 6 7),(2537,.nested 5 6),(5317,.both 6 7),(8488,.late 1 8)],0x10000000761c6940100000006df4dcd01000000066eee9c01000000066eee9c01000000057c16a401000000057c16a40100000004a6925bd10000000662799e7100000005647359610000000483c0c42100000002863b0c31000000024d0cda61000000026bbfe10100000001e195d181000000011b59981100000000cbcecc2100000003333e6df1000000029b1f8ef10000000220545fc100000000b56f422100000000b575db81000000000000000,0x12000000000002200000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,23],⟨[0],[1]⟩⟩,[(65485,.vote 0 1),(8614,.vote 5 6),(7034,.vote 6 7),(226,.successor 4),(2929,.nested 5 6),(6139,.both 6 7),(9574,.late 1 8)],0x100000008658c0d8100000007cf262a410000000750665881000000076090878100000006482f2f81000000063b40a3810000000551a9cf3100000006ddd8c73100000005df4eca2100000004e8cf26e100000002dd2f2fd100000002746001a100000002ba459b81000000020bac0e31000000013a3427f100000000d17073e1000000030245349100000002747dcb4100000000d17f19e100000000d17f9781000000000000000,0x18000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,31],⟨[0],[1]⟩⟩,[(64518,.vote 0 1),(8724,.vote 5 6),(6181,.vote 6 7),(246,.successor 4),(3194,.nested 5 6),(6695,.both 6 7),(10442,.late 1 8)],0x100000009286e8941000000088467c68100000007fa2a2a41000000080bc28f4100000006d9f94f4100000006cbe5cb4100000005cd1c9171000000076f4cd301000000064b971701000000055ae1fbe1000000031fb10d1100000002ad75422100000002f99085c1000000023b2c61f10000000156b96bb100000000e47c6b6100000002ad6cb9c100000000e47c6b6100000000e473e301000000000000000,0xc000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,3,5,15,15,47],⟨[0],[1]⟩⟩,[(84791,.vote 0 1),(2653,.vote 4 5),(4832,.vote 6 7),(18,.both 4 5),(18,.both 6 7),(7688,.late 1 8)],0x1000000072a45930100000006b413ffb1000000064e4c22b1000000064e645c4100000005726613a1000000057252b26100000004967b2c41000000056642b241000000048ad1f04100000003af748f8100000002f835804100000002f571df210000000377e0c201000000029167abe100000001b92affc100000001b6f4e5410000000002c3a12100000000011b0d4100000000011b0d41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,63],⟨[0],[1]⟩⟩,[(84191,.vote 0 1),(3125,.vote 4 5),(3548,.vote 6 7),(168,.wait 6 7 6),(8968,.late 1 8)],0x1000000086f0bfce100000007f3d79471000000077d1d9771000000075a983291000000066de4cce10000000690ad250100000005908cf801000000061123e2010000000510904a010000000410701d010000000410701d01000000031ad50581000000047530c68100000002f34f600100000002f34f600100000001f78a4001000000000a83c601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,79],⟨[0],[1]⟩⟩,[(7128,.gap 4 6),(20638,.nested 5 6),(13883,.successor 6),(18670,.late 1 5),(39681,.late 1 8)],0x10000002beeba99010000002b4fe23061000000284b614e0100000025694b1c0100000021c5f1d101000000241b8b0bc10000001fb6eafe41000000185e6c220100000014bb12d701000000133888fb81000000133893f80100000008a642960100000019f2bcc5810000000e6a65d2410000000e6a6efa0100000005c42c64010000000e6a65d24100000005c425110100000005c42c6401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,95],⟨[0],[1]⟩⟩,[(27115,.nested 5 6),(13557,.successor 6),(5938,.late 1 6),(53389,.late 1 8)],0x1000000353af1ecc100000031ab02b4210000002e9995ffc10000002e9995ffc100000027f83a12c100000027f83a12c1000000239cada10100000028aa2ba9810000002208cfbc810000001dad434ac100000011ce56d0810000000d5ac032010000001dad5461c10000001641fed4210000000d5aced80100000008e734900100000008e730e681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,111],⟨[0],[1]⟩⟩,[(32617,.gap 4 6),(1075,.late 1 5),(66308,.late 1 8)],0x100000032a6be1581000000325ee99be10000002ee2d5d4810000002b1ee64081000000275afdff810000002b1eed9381000000239715be810000001c0f369681000000184b4e558100000014876614810000001df65fb9010000000ef0e6ce010000002677cb2801000000163b42e4010000001bf08eb0010000000ed22c98010000000787df2801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15,127],⟨[0],[1]⟩⟩,[(38258,.vote 5 6),(5951,.nested 0 1),(5951,.nested 5 6),(49841,.late 1 8)],0x10000002f154e5cc10000002f4e1ad4e10000002b109da2c100000029bc18c8c1000000257ea73fc1000000257ea73fc10000002017417801000000247f439c410000002041d213410000001ada6c4b81000000149e337b810000000f615e4f01000000185be920a1000000125f89398100000010b5e329010000000b23ecc601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,1],⟨[0],[]⟩⟩,[(19399,.height 7),(26851,.vote 3 4),(33867,.vote 6 7),(33,.both 1 2),(487,.both 3 4),(487,.successor 4),(7110,.both 5 6),(11766,.nested 6 7)],0x1000000136a4d88c100000012b56aec6100000010e09a3961000000110fa3d6b10000000e80834e910000000d1fbbc0210000000ace2864910000000bf13c1e310000000ace2251910000000887cb932100000006d31307c1000000051e4bd0c100000006d2f8b7d100000005afd983710000000443e135b100000001b4c386010000000ae27beac100000009332a5e61000000096233fbb100000007ad75369100000007270f6b2100000005afddd29100000006d2f9f69100000005afdb61910000000443e2c421000000028f2a38c100000001b4c4c4c100000003697a1631000000028f1f3c4100000001b4bd71c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,21,2],⟨[0],[1]⟩⟩,[(20565,.vote 3 4),(6524,.vote 5 6),(36423,.vote 6 7),(6478,.nested 5 7),(8097,.wait 6 7 7),(21913,.late 1 8)],0x1000000143182b261000000137f7e78e10000001219537fe1000000119132e3210000000f625396810000000ee81a89210000000c311a9fc10000000e6585a1c10000000cebc444c10000000a24a83621000000073d53da61000000056dffcd81000000074fb0cfc1000000060879b62100000004865b47f100000001cf57b3c10000000a72c7f62100000009f448d7010000000824f4c7810000000824f4c7810000000655a0b801000000073d4c9481000000056df8850100000002b6f8990100000001cf50660100000002b703958100000001cf57b901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,3],⟨[0],[1]⟩⟩,[(18920,.vote 5 6),(34667,.vote 6 7),(8240,.nested 5 7),(10300,.wait 6 7 7),(27873,.late 1 8)],0x100000019af802c81000000181fea52a100000017057c5f81000000165854268100000013917450010000001391745001000000101d6c4081000000140afb8b0100000011441bb4810000000dd013a50100000009355c218100000006e8038601000000094caf2d0100000007ac7eca8100000005c15d84c1000000024d524f010000000ca989fc010000000a5c2b14010000000a5c2b1401000000080ecc2c0100000009357ba00100000006e81cb80100000003740e5c01000000024d5ee80100000003740e5c01000000024d5ee801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,5],⟨[0],[1]⟩⟩,[(9719,.vote 5 6),(10719,.vote 5 7),(8969,.vote 6 7),(59,.wait 1 2 1),(875,.both 3 4),(875,.successor 4),(12778,.both 5 6),(21145,.nested 6 7),(34862,.late 1 8)],0x100000020ee61fce10000001e2e0cb9410000001c640afd710000001e50e7fbf100000019a584e681000000177d22fd0100000014811f2fd100000019d28bd48100000015972e0c5100000010f59a7d010000000c39931171000000092b2bd9310000000f54828a510000000c439863010000000932b088410000000310e49e0100000010dd10bd510000000dcc2277510000000abb367de10000000f176bab810000000c43a83e610000000932bd37c100000004996256410000000310eaf5c10000000621d4b05100000004995cd8010000000310e74c41000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,7],⟨[0],[1]⟩⟩,[(34100,.vote 3 4),(29053,.vote 6 7),(335,.successor 4),(9128,.both 6 7),(9463,.late 1 6),(17920,.late 1 8)],0x100000017f6405e81000000164958dfa100000014ded38041000000150062790100000011fa8fa78100000010580774810000000d655fdd010000000f3616f4010000000d6564f8810000000a937013c10000000875ebf00100000006587919010000000904004301000000070cea86810000000549afb9c1000000021d78d1010000000984ac6381000000070cf56a01000000070d007f810000000549c20941000000032c3de581000000021d877701000000032c373f01000000021d7a2a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,3,5,15,21,11],⟨[0],[1]⟩⟩,[(56838,.vote 0 1),(6494,.vote 3 4),(8829,.vote 5 6),(10404,.vote 6 7),(318,.successor 4),(2922,.both 5 6),(5740,.both 6 7),(8454,.late 1 8)],0x100000007af90bbc1000000072b14332100000006bb283d6100000006cbddfc8100000005d0e5f08100000005d6d7c40100000004e824e8610000000618855a21000000051d887e410000000434c2a64100000002cdc6c8a1000000021a5ae6c100000002f0ef5bd1000000024fb00fd100000001c0a7c7b100000000b36fe381000000030918360100000002741d4c21000000021a72fbc1000000010d2f0fe100000000b37b1fc100000000b37cbc41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,15],⟨[0],[1]⟩⟩,[(42159,.vote 3 4),(35104,.vote 6 7),(297,.successor 4),(2724,.both 5 6),(5352,.both 6 7),(14363,.late 1 8)],0x10000000e64f849010000000d83f164610000000cc5cae2810000000cdb091e010000000b379c120100000009fda1ed01000000087c2f04c1000000093e1993c100000007ee5bdec100000006d190d301000000063c59604100000004db97538100000005f7458c4100000004a787d7410000000368c5b001000000021a1f5b01000000022dd0f3c100000001a256ba0100000000fb0afcc100000000a7589d8100000000a7532a81000000000000000,0x20c0000000020000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,21],⟨[0],[1]⟩⟩,[(33729,.vote 3 4),(6552,.vote 6 7),(11553,.both 3 4),(10704,.nested 6 7),(13380,.late 1 6),(24083,.late 1 8)],0x10000001c1a820381000000199b77057100000017c3ca3de1000000188159eb31000000145186b631000000115b4800f10000000e8e48d2c10000001a97828bb100000015bdbeb9010000000e8e56df0100000008931d2721000000089322588100000010f946dbc10000000d33e111910000000779f3ec8100000002fd8d720100000010f9607e410000000d33f70a91000000077a063c0100000002fd9c180100000009f31d9cd100000007421231a100000002fd9c1801000000000000000,0x1800000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,23],⟨[0],[1]⟩⟩,[(57918,.vote 3 4),(6029,.vote 6 7),(12018,.late 1 6),(12018,.late 1 7),(12018,.late 1 8)],0x10000001e8f2ab6810000001c64f81c410000001a87a754810000001a87a75481000000168023f28100000014d257df0100000010cad47d0100000013079b59010000000fc8f3a4810000000d1946b8810000000a6999cc8100000007b9ece0810000000ba3ed540100000008f440680100000006b7304e0100000002afacec0100000008f440680100000006b7304e0100000002afacec01000000040783620100000002afacec01000000000000000,0x18000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,31],⟨[0],[1]⟩⟩,[(56709,.vote 3 4),(9103,.vote 6 7),(10533,.both 6 7),(2588,.late 1 6),(16707,.late 1 8),(4359,.slope 5 6)],0x100000010a5e2bd410000000f7d4bc8a10000000e7dd9f0410000000e7dd9f0410000000c55d123410000000a3ebc94410000000816b3c74100000008c74ee531000000074fe9d231000000061af7706100000005ddb6bc4100000004a8bbbe6100000006ba802e1100000005431b1b1100000003e1dc4321000000018d93ea21000000023909f521000000018d93ea21000000018d82b201000000000000000,0x200200000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,47],⟨[0],[1]⟩⟩,[(56171,.vote 0 1),(30486,.vote 3 4),(7195,.vote 6 7),(3074,.late 1 7),(3074,.late 1 8)],0x100000005d71d060100000005789c4881000000052737ba01000000052737ba010000000477526e0100000003c76d2201000000031787d601000000031787d60100000002bf9530010000000267a28a0100000002bf953001000000020fafe40100000001b7bd3e01000000015fca98010000000107d7f20100000000afe54c010000000107d7f20100000000afe54c01000000000000000,0x200400000008002100000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,21,63],⟨[0],[1]⟩⟩,[(50906,.vote 0 1),(37960,.vote 3 4),(1399,.vote 6 7),(4867,.late 1 7),(4867,.late 1 8)],0x1000000093f2e890100000008a98eacc10000000828b097010000000828b09701000000071232a50100000005fbb4b30100000004e536c10100000004e536c1010000000459f7c80100000003c8551101000000040ac2ae8100000002f444bc8100000002b83add01000000022cfbe40100000001a1bceb0100000001167df20100000001167df201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,85],⟨[0],[1]⟩⟩,[(18394,.vote 5 6),(66,.wait 1 2 1),(980,.both 3 4),(980,.successor 4),(14320,.both 5 6),(17819,.late 1 6),(47440,.late 1 8)],0x1000000351c61abc100000031181f3e210000002dbc1d00810000002e1b23bf4100000026afe556c10000002633b959c10000001f44ace0010000002a659400c100000022fa5201810000001b8f15f401000000106e2d97810000000cb88f7e0100000020dc305c410000001d269149010000001687373a010000000a9a89e0010000000ed66f66c10000000b20d2ae81000000076b3be801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,87],⟨[0],[1]⟩⟩,[(18131,.vote 5 6),(550,.successor 3),(550,.successor 4),(14966,.both 5 6),(17935,.late 1 6),(47868,.late 1 8)],0x10000003594dc20c10000003199834ea10000002e4216b8c10000002e59b133c100000026ff0da2c100000026a0a3b6c10000001f84f16fa10000002a9c9f79210000002341fbe6410000001bc7dfb1410000001090b901e10000000cd3a73fc1000000265b511fe10000001d643b9ee100000016b86361310000000ab30768010000000b371f54e1000000077a14e5c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,95],⟨[0],[1]⟩⟩,[(18176,.vote 5 6),(543,.successor 4),(14773,.both 5 6),(18209,.late 1 6),(48299,.late 1 8)],0x1000000363a30122100000032341aab210000002ec39c67a10000002eea730821000000276c1ad721000000274d08bd21000000200cd366310000002b1bb37771000000239d5ca0610000001c3e16896100000010d20184110000000d03475b21000000290f3455910000001ff9bc82910000001703556fa10000000acbb0e201000000079d604421000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,21,127],⟨[0],[1]⟩⟩,[(11507,.height 0),(45659,.vote 5 6),(42834,.late 1 8)],0x10000002b156a46010000002b156f8b41000000264becb001000000264becb00100000021826f1a0100000021826f1a010000001cb8f1840100000021826f1a010000001cb8f1840100000017ef73ee010000001325f658010000000e5c78c20100000017ef73ee010000001325f658010000000e5c78c2010000000992fb2c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,1],⟨[0],[]⟩⟩,[(18980,.height 7),(27307,.vote 3 4),(34292,.vote 6 7),(476,.both 3 4),(476,.successor 4),(6957,.both 5 6),(11512,.nested 6 7)],0x100000012ff27ce2100000012510ff7e1000000108561a4a100000010af3cdf610000000e3041c5610000000cd8e946e10000000a926a91310000000cf4233dd10000000a9267e0210000000858a916d100000006ad4c68110000000501fc912100000005906b8381000000042c548b6100000001ab5288010000000aa68b262100000009026e40a1000000092c497b610000000782f7a5610000000701486ae1000000059072f931000000071c8512e1000000059072f931000000042c5ac2d10000000280fe141100000001ab5781210000000280fe141100000001ab578121000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,3,5,15,23,2],⟨[0],[1]⟩⟩,[(9082,.vote 5 6),(36238,.vote 6 7),(378,.successor 3),(378,.successor 4),(10297,.both 5 6),(16475,.nested 6 7),(27151,.late 1 8)],0x100000019e43b80a10000001951d06ee1000000177f57464100000016c2ffbd310000001436d3f821000000137404c0e10000001020aa8ef1000000138c2f46e100000011248255710000000d74249ab1000000098b757c110000000728a1ff2100000007f4364ec100000005f733acc10000000262e2b8010000000d9abb94010000000cf9b3c7610000000abcbb7b210000000a7bd827210000000859ef5131000000098b6b942100000007289956e100000003943eb0110000000262dc8f210000000394442e510000000262e038a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,3],⟨[0],[1]⟩⟩,[(6360,.vote 5 6),(27283,.vote 6 7),(459,.successor 3),(459,.successor 4),(12496,.both 5 6),(19993,.nested 6 7),(32948,.late 1 8)],0x10000001ea35f96c10000001ce9ec83810000001bd1dc8ec10000001ac0d9cf8100000017bfac05410000001715e44681000000130cc83ec100000016addd6a8100000013c2c1f0410000000f8b688d610000000b951ce44100000008afdb378100000009a6fcd001000000073d429e8100000002e54a82010000000fbf03a9c10000000d07b501810000000cb8ea1b810000000a227354c10000000b12e26a41000000084e2e48610000000457e29f4100000002e54633810000000457f31a0100000002e5513001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,5],⟨[0],[1]⟩⟩,[(28614,.vote 6 7),(885,.both 3 4),(885,.successor 4),(12932,.both 5 6),(21400,.nested 6 7),(35283,.late 1 8)],0x10000001faf1c32110000001d19d800410000001b4898af710000001ce3e7d8d1000000184e96526100000016afd2454100000013a7206791000000181480c42100000013a709e4710000000f83f55cc10000000c69956761000000094f3420810000000a57e3b7d100000007c1f186a1000000031a644201000000107f4133c10000000d724b7d810000000a57f3a1910000000d38337e410000000a57eebf9100000007c1fab7c100000004a79ac261000000031a6b9c8100000004a784c961000000031a5cf681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,7],⟨[0],[1]⟩⟩,[(16899,.vote 5 6),(22292,.vote 6 7),(754,.both 3 4),(754,.successor 4),(11016,.both 5 6),(18229,.nested 6 7),(30055,.late 1 8)],0x10000001c6246a6810000001a6fa6796100000018e3572aa10000001966d599210000001677c409e100000015165dffe10000001280c3f7c10000001693dc862100000013d31d92010000000fdc1b9e010000000a92bc4c0100000007ee102e8100000008cf945021000000069bb31f4100000002a4b06c010000000be50259e100000009405a7dc10000000a92b4180100000007ee0a5a0100000003f7033e0100000002a4af568100000003f6fdbfc100000002a4abad01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,11],⟨[0],[1]⟩⟩,[(55185,.vote 0 1),(4569,.vote 3 4),(9326,.vote 5 6),(9614,.vote 6 7),(389,.successor 4),(3570,.both 5 6),(7014,.both 6 7),(10331,.late 1 8)],0x10000000964871a0100000008c29ec2310000000839d95851000000084e4c3961000000071b9899610000000722d60d2100000005ff26a8e10000000746760f010000000640465c810000000523d4fa81000000036d3c09e10000000291eb788100000002d30528c100000002243cf34100000000db4c8fc100000003b5a3ce2100000002ff9ab1c10000000291ef4b410000000148fca28100000000db52590100000000db4a9941000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,15],⟨[0],[1]⟩⟩,[(60279,.vote 0 1),(6438,.vote 3 4),(7681,.vote 5 6),(8152,.vote 6 7),(319,.successor 4),(2924,.both 5 6),(5745,.both 6 7),(8462,.late 1 8)],0x100000007ad8a72310000000726e7c47100000006b6e0b1b100000006cdb1c23100000005d277cb3100000005c036f13100000004e9789cc100000005f5773211000000051eb8dda10000000435bfc0a100000002ce8f1da1000000021ae26461000000025035e35100000001c10cc0e100000000b3a137a10000000274c45a11000000021adc19c1000000010d7c129100000000b39ff52100000000b39c2f81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,21],⟨[0],[1]⟩⟩,[(38463,.vote 3 4),(6572,.vote 6 7),(9707,.both 3 4),(10057,.nested 6 7),(12572,.late 1 6),(22629,.late 1 8)],0x10000001ada9728a1000000188869f07100000016cacdaec1000000176a135931000000137af7863100000010fde0dc710000000e38e6cc61000000193df8d7c1000000142171d6a10000000dbf2a5f41000000085d4c648100000008206cce610000000c158f4c31000000070670640100000002cf6028010000000fe6281a410000000c157ed171000000070662a86100000002cf552b81000000068b53c1e100000002cf602801000000000000000,0x1800000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,23],⟨[0],[1]⟩⟩,[(53143,.vote 3 4),(4179,.vote 6 7),(9484,.nested 6 7),(11855,.late 1 6),(21339,.late 1 8)],0x10000001bfe554c810000001a0018f6c10000001848a52e810000001848a52e810000001492f510810000001361b350010000000fac03320100000012b81d01810000000f46429c810000000c9fe962810000000971e4b681000000075336ee8100000008d5296c01000000069fdf110100000002a6593a0100000008d5296c01000000069fdf110100000002a6593a0100000003f985d70100000002a6593a01000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,31],⟨[0],[1]⟩⟩,[(54851,.vote 3 4),(13014,.vote 6 7),(2665,.both 5 6),(9910,.both 6 7),(16906,.late 1 8),(2654,.slope 5 6)],0x10000000f43d28d210000000e3ff473610000000d60234f210000000d60234f210000000b7c7411210000000a00845fa100000008226fc7f10000000942ad3bf100000007796f7e2100000006686e3db100000005cbcbb0d100000004af9251e100000004f8d663c100000003b2f222f100000001b9fe2bc100000002370e45a1000000013b95fa61000000013b9056a1000000000000000,0x80080000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,47],⟨[0],[1]⟩⟩,[(55025,.vote 0 1),(30827,.vote 3 4),(7558,.vote 6 7),(3296,.late 1 7),(3296,.late 1 8)],0x1000000064316a00100000005ddc2b80100000005867d600100000005867d600100000004c9e42001000000040d4ae0010000000350b1a00100000003aefe400100000002f2650001000000029418600100000002f26500010000000235cbc0010000000179328001000000011ae5e00100000000bc994001000000011ae5e00100000000bc994001000000000000000,0x100400000010000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,23,63],⟨[0],[1]⟩⟩,[(51645,.vote 0 1),(37493,.vote 3 4),(1329,.vote 6 7),(4767,.late 1 7),(4767,.late 1 8)],0x1000000090e8b5d01000000087bfe83c100000007fdc6430100000007fdc6430100000006ed01290100000005dc3c0f0100000004cb76f5010000000553d98201000000044314680100000003b3418f0100000003f3baaf8100000002e2f5958100000002218a3401000000019927a7010000000110c51a010000000110c51a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,87],⟨[0],[1]⟩⟩,[(18886,.vote 5 6),(619,.successor 3),(619,.successor 4),(16838,.both 5 6),(14682,.late 1 6),(48357,.late 1 8)],0x100000033ae8c67c10000002fdcb366a10000002cabd7d3410000002cc6685cc100000025bad8efc1000000255096c9c10000001e8bdb25a100000028e80ee96100000022235345410000001af4587641000000102deb7de10000000c966ec4c10000001cc484d7e1000000167d7e54310000000acf027e010000000ac68037e1000000072efc2bc1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,3,5,15,23,95],⟨[0],[1]⟩⟩,[(19025,.vote 5 6),(610,.successor 4),(16608,.both 5 6),(14966,.late 1 6),(48791,.late 1 8)],0x10000003458ed8501000000307c2c1a210000002d30196b010000002d5bbada01000000262a2cdd0100000026074551010000001f1b8b7601000000296bc3c501000000228009ea010000001b7163790100000010729650010000000cc8643f010000001fa3ccd18100000016cb7690810000000ae7d7ea01000000075486f001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,23,127],⟨[0],[1]⟩⟩,[(10885,.height 0),(48593,.vote 5 6),(40521,.late 1 8)],0x100000028c1d6030100000028c1d1bea1000000243a855801000000243a8558010000001fb334ad010000001fb334ad010000001b2be402010000001fb334ad010000001b2be4020100000016a4935701000000121d42ac010000000d95f20101000000121d42ac010000000d95f20101000000090ea15601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,1],⟨[0],[]⟩⟩,[(20174,.height 7),(16012,.vote 5 6),(43914,.vote 6 7),(274,.successor 4),(7464,.both 5 6),(12162,.nested 6 7)],0x1000000144218af01000000139032b10100000011a601308100000011b99a47810000000f19975e010000000f09e9b2010000000c89468d010000000fc0232b010000000d2fcded810000000abedce1010000000729dc8901000000055f6a0401000000047a2b434100000001ca7348010000000b4dd847010000000996fa6c8100000009aa93838100000007efca3e0100000007e01c92010000000644b311010000000896560b0100000006eb3a7181000000055f83090100000002afbc550100000001ca83740100000001ca7c2101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,2],⟨[0],[1]⟩⟩,[(34781,.vote 6 7),(11980,.wait 5 6 5),(20068,.nested 6 7),(33172,.late 1 8)],0x10000001dea7c88810000001d53dd69110000001b0d2a959100000019e2e9a10100000016d67ded8100000016b15e1b01000000128cebea8100000015ef1a734100000012c99512410000000ea522e1c10000000bb75a790100000008c9820601000000075285c24100000002edd120010000001025b059110000000f55e615910000000c9621fd810000000c71022b0100000009c3788a810000000a0021b24100000007529811c10000000464cfa90100000002eddfc60100000002edcd1501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,3],⟨[0],[1]⟩⟩,[(30118,.gap 5 6),(33317,.nested 6 7),(36566,.late 1 8)],0x10000001c9887c9410000001ab5e5844100000019c01abc4100000017e3803cc100000014bba41a8100000014bba41a810000000fb72d78c1000000159fde4fe10000001278022da10000000d738b8be100000005ae4035410000000407786581000000082f2f300100000000b9e8c601000000167b83414100000011d401028100000011d40102810000000d2c7ec3c1000000104a47dba10000000ba2c59ce100000003dd7a46410000000293a6d98100000006bb5da401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,5],⟨[0],[1]⟩⟩,[(29921,.vote 6 7),(10072,.wait 5 6 5),(20259,.nested 6 7),(4236,.late 1 6),(35512,.late 1 8)],0x100000023260fd4e10000002054564f510000001e461df8d10000001fc4550cf10000001aadecfc21000000195cbe630100000015977a42410000001af4fcdf2100000015f2e27ce1000000110bcfafa10000000da30700c10000000a3a478a810000000885f108010000000368c89e0100000012213294f10000000ebf2ed3210000000b5d2068410000000f063eb6210000000bb888a2e10000000885da24a1000000051d1175c10000000368b64e810000000368c50201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,7],⟨[0],[1]⟩⟩,[(8536,.vote 5 6),(32603,.vote 6 7),(403,.successor 4),(10963,.both 5 6),(17863,.nested 6 7),(29632,.late 1 8)],0x10000001b963083c100000019a8d31d910000001820878591000000187d3c0f3100000015ac8483c1000000144aa22f21000000119d346fd100000014efcdbd71000000122b5247b10000000e9569fc510000000a85aebe3100000007e441816100000006938da21100000002a16d76010000000ba83fbb610000000934f122910000000a2968fa0100000007e43769a100000003f21d173100000002a166956100000002a16a3ee1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,11],⟨[0],[1]⟩⟩,[(29493,.vote 0 1),(16035,.vote 5 6),(20246,.vote 6 7),(234,.successor 4),(6375,.both 5 6),(10387,.nested 6 7),(17230,.late 1 8)],0x1000000103cdb94210000000f3d0b72410000000e58f037810000000e44874d610000000c50e125610000000cd813bde10000000ab4ee02510000000c94d6e9810000000aae947d81000000092d6cf121000000061e3ba8710000000496b259e100000003d2f071b100000001878f420100000006b9d6b5e1000000055a789b510000000496bf2b21000000024b558371000000018793d5e10000000187977f61000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,15],⟨[0],[1]⟩⟩,[(47669,.vote 0 1),(13170,.vote 5 6),(12550,.vote 6 7),(182,.successor 4),(4957,.both 5 6),(8076,.nested 6 7),(13397,.late 1 8)],0x10000000c8cdcc4210000000bbc5448410000000b0af7b4210000000b17fc392100000009937ca821000000098912a42100000008532d30b100000009c8522341000000084e3c96410000000722c3a36100000004c1cddb9100000003915f552100000002f9330e61000000013078560100000004298803b100000003915aa16100000001c8a1049100000001306ea92100000001307d4f21000000000000000,0x1000000,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,21],⟨[0],[1]⟩⟩,[(50260,.vote 3 4),(6002,.vote 6 7),(4809,.both 5 6),(13349,.nested 6 7),(22046,.late 1 8),(3534,.slope 5 6)],0x1000000134f31cf6100000011fc51822100000010d874156100000010d87415610000000e61b65b610000000d1d6a92610000000ab0c9acb10000000e147127c10000000b796beea100000008b76d1d8100000006f360591100000005d4ec282100000004dc13cac100000001f1a576010000000781e3444100000005a47d858100000003db516f6100000001f1a13c2100000001f19d92a1000000000000000,0x400000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,23],⟨[0],[1]⟩⟩,[(4496,.vote 0 1),(52923,.vote 3 4),(4703,.vote 6 7),(2609,.both 5 6),(11596,.nested 6 7),(19035,.late 1 8),(4638,.slope 5 6)],0x100000010935676010000000f6ebe9ee10000000e72bdf5010000000e72bdf5010000000c522574010000000a6b75814100000008505981110000000ab197c91100000008e3f031110000000682b1e91100000005eadf703100000004f20af601000000042823f30100000001a9a9ba0100000003f9444241000000026588b6e100000001a9b4e1a100000001a9a63ba1000000000000000,0x20000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,31],⟨[0],[1]⟩⟩,[(64375,.vote 0 1),(15230,.vote 3 4),(2645,.vote 5 6),(3826,.vote 6 7),(2640,.both 5 6),(4225,.nested 6 7),(7059,.late 1 8)],0x1000000063891bac100000005cc1026a1000000056e9c11c1000000056e9c11c100000004a4a668c100000004a4a668c100000003e03df0c10000000507044821000000043d0e9f21000000039c6b8ce10000000241383cc100000001e68fe981000000019568e98100000000a229ac0100000001e6a3650100000000a23c918100000000a22a4201000000000000000,0x1000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,1],⟨[0],[]⟩⟩,[(24929,.height 8),(48349,.vote 6 7),(3481,.vote 7 8),(101,.gap 6 7),(23140,.nested 7 8)],0x10000001f424f4f010000001df74a19010000001bd39341010000001bd39341010000001864d733010000001864d7330100000014f61b25010000001864d7330100000014f61b250100000011875f1701000000118a42d6010000000e1b86c8010000000aa9e6fb01000000073e0eac010000000074d0c9010000000071ed0a0100000000665e0e010000001d0f4a020100000019d3bcfb0100000019d3bcfb0100000016982ff40100000016982ff401000000135ca2ed0100000016982ff401000000135ca2ed01000000102115e6010000001023f9a5010000000ce86c9e0100000009a9fbd80100000006715290010000000008ab3d010000000005c77e01000000000000000,0xc,3⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,2],⟨[0],[1]⟩⟩,[(30935,.gap 6 7),(34079,.nested 7 8),(34985,.late 1 9)],0x10000001f0ccabf410000001f7d0816e10000001cba1dcf010000001a815c9cc100000017dd6f80c100000017dd6f80c10000001300c1328100000015f5ee7a410000001300c132810000000e2412e4410000001131d7f2c10000000c68811ea1000000046ab647c1000000030316ae810000000ae0c6d5010000000751cc62010000000033d77c010000001e5fe6ece10000001bb6e8630100000016f425d2c100000016f425d2c1000000123163428100000012316342810000000d6ea0b2410000001096517ec10000000be6e668a100000003e91b91c1000000029b67b6810000000a5f2c1f0100000006ea1d6a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,3],⟨[0],[1]⟩⟩,[(31906,.gap 6 7),(33170,.nested 7 8),(34924,.late 1 9)],0x10000001eb116cb810000001d366d88010000001c555296010000001a2bbd0e810000001780e37c810000001780e37c8100000012ac74630100000015a663518100000012ac7463010000000dd80549810000001168dbcf810000000c908a72c1000000042f27168100000002eb8e83010000000bad6cf80100000007ea67c40100000000645d5c010000001a5f7fca0100000015bd3f5e8100000015bd3f5e81000000111afef301000000111afef3010000000c78be87810000001009950d810000000b6754a20100000003343db0810000000222d3cb010000000ab28392010000000721ad0c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,5],⟨[0],[1]⟩⟩,[(6668,.vote 6 7),(28488,.gap 6 7),(31618,.nested 7 8),(33226,.late 1 9)],0x10000001dd293e7810000001b3d1574c100000019853538810000001b94e3e40100000016fc231c810000001537d68981000000126362550100000016fc231c8100000012636255010000000dcaa18d8100000010f9ade5810000000c60ed1e0100000004991ffe81000000032f6b8f010000000a732bc00100000007161e1001000000005c02b00100000019c8d67401000000155e17048100000010f3579501000000155e17048100000010f35795010000000c889825810000000fb7a47d810000000b4ce50e0100000003b31946810000000277662f01000000098d250801000000065e18b001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,7],⟨[0],[1]⟩⟩,[(49371,.vote 6 7),(205,.gap 6 7),(24598,.nested 7 8),(25826,.late 1 9)],0x10000001e13a59e810000001c830088710000001b2d1815310000001b30c25881000000193874c88100000017d894378100000015a5a13a0100000017d894378100000015a5a13a010000001212cdab810000001218ab22810000000e85d794010000000aed268e8100000007603077010000000063979b01000000005dba2401000000004644480100000017fc418481000000148c901a01000000148c901a01000000111cdeaf810000001122bc26810000000db30abc010000000a3d7bda8100000006d3a7e7010000000011986501000000000bbaee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,11],⟨[0],[1]⟩⟩,[(36187,.vote 7 8),(38,.successor 4),(38,.successor 5),(1039,.both 6 7),(14617,.nested 7 8),(16193,.late 1 7),(31888,.late 1 9)],0x10000002de5a1ad210000002b2316c8c100000028a68c9321000000285e73e8e1000000231044ccf100000024031463710000001e3d18bdb100000022c40c44a10000001d6586d3a10000001872d38e910000001872c67f21000000134d3332d10000000f70f6dc710000000b94bddfe10000000cde17454100000009a6974f7100000003dc412a0100000014921c2ea100000010ba411de10000000cde1010910000000cde0ed81100000009a69049d100000005ca53f37100000003dc3b8be100000005ca4e753100000003dc37e261000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,15],⟨[0],[1]⟩⟩,[(23343,.vote 7 8),(380,.successor 4),(380,.successor 5),(10350,.both 6 7),(21381,.nested 7 8),(6027,.late 1 7),(38138,.late 1 9)],0x10000002b43f9d44100000028b17e2e610000002668cbec410000002645c9a481000000216fb4ca410000002197d01fc10000001d56ea308100000020c8847f410000001be3d1944100000017b8af5c6100000017b8b305e100000012ba4427410000000efb544ca10000000b3c873c410000000c7c2bf881000000095d28f17100000003bed7de01000000103af6a7810000000c7c27c2610000000c7c2b6be1000000095d287c41000000059e38a1a100000003bed78041000000059e491c6100000003bee27cc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,21],⟨[0],[1]⟩⟩,[(23953,.vote 6 7),(38824,.vote 7 8),(8954,.wait 7 8 8),(8954,.late 1 7),(19314,.late 1 9)],0x10000001c5f41cf010000001aa4bb1241000000192e7e4ac1000000193e834b410000001609be86e100000015fdbac68100000012d4f9c2810000001645d148c1000000130508c4010000000fc4403f4100000010945e4bc10000000d83a4c8810000000942af35c1000000070213bf0100000007b2111e2100000005a184a8e10000000280dcd1810000000b01ef9a010000000901957e0100000007013b620100000006010e54010000000300872a0100000002005a1c0100000002005a1c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,23],⟨[0],[1]⟩⟩,[(24183,.vote 6 7),(39614,.vote 7 8),(8568,.wait 7 8 8),(8568,.late 1 7),(19066,.late 1 9)],0x10000001bda4bc8810000001a2db1524100000018bfd9450100000018c783600100000015ad10dc8100000015a191b401000000128af43e0100000015b890050100000012b8f0e0010000000f8b55190100000010527a5f010000000d52db3a0100000009301d8b0100000006f7a3ac010000000797adea81000000058d30ad810000000286afee01000000089e31280100000006b3ed580100000005becb700100000002df65b80100000001ea43d00100000001ea43d001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,31],⟨[0],[1]⟩⟩,[(26063,.vote 6 7),(39422,.vote 7 8),(252,.successor 5),(6855,.both 7 8),(7107,.late 1 7),(20300,.late 1 9)],0x10000001ca7585ed10000001b0343d63100000019986d1fd1000000199605e3d100000016871aa4d1000000168ab57ed10000001381cc55d100000016837fcad1000000137360edd10000001078e2058100000011275e1fe10000000e1e74f6e10000000a2d64622100000007d2f9a221000000081f9d150100000005e207fdb1000000031e28bf61000000058f5367b100000004c3fab8c10000000261fe83b10000000196a823610000000196aa7201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,47,47],⟨[0],[1]⟩⟩,[(15489,.vote 0 1),(26966,.vote 4 5),(12237,.vote 7 8),(581,.both 4 5),(8482,.both 6 7),(13571,.nested 7 8),(22676,.late 1 9)],0x1000000164df83ca100000014f6bf2d5100000013ca8a94d100000013c116b19100000011403a23610000001147510dd10000000ec0fe9bf10000001090db62810000000e18b6c5810000000bb3a10b310000000ce3b23af10000000a2d012d41000000071f601001000000061afca9c100000006c8b44551000000051682e0910000000208fe060100000006c8b828f10000000516861e410000000209009dc1000000030d8a77c10000000209044741000000000000000,0x800000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,63],⟨[0],[1]⟩⟩,[(69880,.vote 0 1),(7546,.vote 6 7),(5564,.vote 7 8),(5670,.late 1 7),(5670,.late 1 8),(5670,.late 1 9)],0x10000001079b854010000000f7440fb410000000e930f5e010000000e930f5e010000000cac6668010000000cac6668010000000ac5bd72010000000cabffde010000000ac556e80100000008deadf20100000009814cce01000000079a0a09010000000511c2900100000003cd51ec01000000046f8a3e01000000032b199a01000000014470a40100000003cd51ec01000000014470a401000000014470a401000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,95],⟨[0],[1]⟩⟩,[(84845,.vote 0 1),(4509,.vote 7 8),(5323,.late 1 8),(5323,.late 1 9)],0x10000000984ad100100000008e1086dc10000000854176e010000000854176e01000000072381cc01000000072381cc0100000005f2ec2a0100000007bbcc9d01000000068b36fb01000000055aa1590100000004c2568801000000042a0bb70100000004c25688010000000391c0e60100000002612b440100000001c8e07301000000013095a20100000001c8e07301000000013095a201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,127],⟨[0],[1]⟩⟩,[(89400,.vote 0 1),(5300,.late 1 8),(5300,.late 1 9)],0x1000000097a25c00100000008d7362101000000084ae10801000000084ae10801000000071b9c5001000000071b9c500100000005ec5798010000000794eb00010000000665a64801000000053661900100000004bd12e00100000003f2e51001000000042570840100000002f62bcc01000000025e89700100000001c6e71401000000012f44b801000000012f44b801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,175],⟨[0],[1]⟩⟩,[(17047,.vote 6 7),(5144,.gap 6 7),(33761,.late 1 7),(44048,.late 1 9)],0x100000046242e3a0100000041782740a10000003d720c17010000003d720c170100000034bfe9f40100000034bfe9f4010000002c0dc7d10100000034bfe9f4010000002c0dc7d101000000235ba5ae0100000027b4ba69010000001f0298460100000011f76168010000000d9e5400010000001eb5f79301000000172d42cb8100000009d87260010000000d0b3e310100000008b2297601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,191],⟨[0],[1]⟩⟩,[(17062,.vote 6 7),(5115,.wait 6 7 6),(33557,.late 1 7),(44266,.late 1 9)],0x1000000464fbf73a100000041a38163010000003d9d36c6a10000003d9d36c6a100000034eaae19a100000034eaae19a10000002c38256ca100000034eaae19a10000002c38256ca1000000239356d04100000027d806efa10000001f333853410000001212d155010000000db2b2d8010000002085a749f1000000174e814c9100000009e4ebbc0100000008c0488141000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,47,255],⟨[0],[1]⟩⟩,[(26514,.vote 6 7),(7082,.nested 0 1),(7082,.gap 6 7),(59321,.late 1 9)],0x10000003d6b49f2510000003e205f8fa100000039147be60100000036b248f601000000322eb6f3a100000032a9a57e010000002c087583010000002f4291e3010000002a369e240100000023956e29010000002631e3a6010000001ef69b6d010000001824e59201000000124e53b5010000001ce49a46010000001578cc2d010000000d425ff601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,1],⟨[0],[]⟩⟩,[(34802,.height 8),(32218,.gap 6 7),(32980,.nested 7 8)],0x100000020e73937010000001f0f70d9010000001c17a392010000001c17a3920100000017480ded0100000017480ded01000000127878480100000017480ded0100000012787848010000000da8e2a3010000001142a651010000000c7310ac010000000409b7590100000002d3e5620100000008040a440100000000684174010000001ea9d139010000001a0e5c4e010000001a0e5c4e010000001572e763010000001572e7630100000010d77278010000001572e7630100000010d77278010000000c3bfd8d010000000fd5c13b010000000b3a4c5001000000030513b7010000000203627a010000000733875c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,2],⟨[0],[1]⟩⟩,[(9103,.gap 6 7),(44796,.nested 7 8),(46102,.late 1 9)],0x10000002c3f4928010000002cad73c8c1000000290ab4cc010000002639caf6c100000022a34fbd0100000022a34fbd010000001c3beaae0100000020227fe3010000001c3beaae0100000015d4859f0100000015d4859f010000000f6d209001000000107398f2010000000b10a44001000000029e567201000000004abadc010000002b12700ec100000027950e8001000000215306df01000000215306df010000001b10ff3e010000001b10ff3e0100000014cef79d0100000014cef79d010000000e8ceffc010000000fb8c5cc010000000a7b2e88010000000208e0ba01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,3],⟨[0],[1]⟩⟩,[(7672,.wait 6 7 6),(44913,.nested 7 8),(47415,.late 1 9)],0x10000002dcc7172010000002ba4b51fe10000002a723a414100000027a285029100000023e5cda5c100000023e25f30410000001d54933281000000216a2e3f410000001d5ede930100000016e5a9564100000016bc7bd441000000104346978100000011a61025410000000bf3c38f8100000002fe811a01000000008f2a640100000027a6664d4100000021618ee3c1000000215e206e410000001b17e9a2810000001b2235030100000014f094f84100000014c76776410000000e95c76b810000001040262b410000000ad56ec78100000001e02c5201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,5],⟨[0],[1]⟩⟩,[(8299,.gap 6 7),(44637,.nested 7 8),(47064,.late 1 9)],0x10000002d063a1c81000000296c228e8100000026fd0f1f8100000029fb4dd081000000237985fec100000020fafc6b410000001cf7be2d01000000237985fec10000001cf7be2d010000001675f65b410000001675f65b410000000ff42e89810000001147e824410000000bb390038100000002f09ee601000000008adfc2010000002744ef068100000021089715c10000001acc3f250100000021089715c10000001acc3f2501000000148fe73441000000148fe734410000000e538f43810000000fecb8bf410000000a9dd07f8100000001dadf6201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,7],⟨[0],[1]⟩⟩,[(9607,.gap 6 7),(42946,.nested 7 8),(47447,.late 1 9)],0x10000002d75ac62810000002a87df3a610000002813b9bf010000002841cd37a100000024744c9a81000000220df3a7810000001df3a7ec01000000220df3a7810000001df3a7ec010000001773033d810000001773033d8100000010f25e8f01000000114ae75a810000000bdd1e710100000003f115320100000001018c9e0100000020250f67810000001a253108010000001a25310801000000142552a881000000142552a8810000000e257449010000000ec707cf8100000009da0535010000000225b78a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,63,11],⟨[0],[1]⟩⟩,[(9445,.gap 6 7),(43078,.nested 7 8),(47477,.late 1 9)],0x10000002c7c9d06a10000002a02b02021000000278e24f80100000026b6763f41000000219b7cad01000000246a6dbf810000001de7fba40100000020ce133a010000001b7fbf4b010000001765898881000000176589888100000010e3176d010000001158610f810000000be428330100000003de33360100000000fbb67a01000000203364d6810000001a2ecdf801000000142a371981000000142a3719810000000e25a03b010000000ee318de8100000009ecbb3f01000000021c727e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,15],⟨[0],[1]⟩⟩,[(9500,.gap 6 7),(43122,.nested 7 8),(47378,.late 1 9)],0x10000002c1edc6001000000296fb9004100000026fc7d5f01000000269ff5bfc10000002187deb40100000021eeae48810000001dd79e300100000020ba3f8b010000001b6ec0b5010000001757b09c810000001757b09c8100000010d7c309010000001143ec3e810000000bd3cabf0100000003d7e7e20100000000f387c0010000001a383ef601000000143215428100000014321542810000000e2beb8f010000000ee318de8100000009ecbb3f01000000021f982801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,21],⟨[0],[1]⟩⟩,[(26427,.vote 7 8),(504,.successor 5),(13703,.both 6 7),(22328,.nested 7 8),(37038,.late 1 9)],0x100000024dc418c71000000227591b651000000208b39ff9100000020ee33c0110000001c80f63f310000001c3eeb53010000001829ac51010000001e2e7007a1000000196b11d3a100000014d2efc45100000013ac809111000000107096d2710000000d26e9f5b100000009dd260b6100000008384b69310000000349b68401000000110795f7a10000000de91305a10000000af5cc385100000008384e887100000004eea1abb10000000349b903610000000349b90361000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,23],⟨[0],[1]⟩⟩,[(29450,.vote 7 8),(483,.successor 5),(13140,.both 6 7),(21411,.nested 7 8),(35516,.late 1 9)],0x1000000234552fea1000000210b09ca810000001f34d861010000001f69fd75e10000001b551516a10000001b15c05dc1000000172b7302c10000001bbea24ac1000000185fa80d0100000013f7d7a40100000012dd890c210000000fc3a3b7e10000000c9c85c20100000009755f310100000007e1cafe2100000003271836010000000d56d350010000000a828f020100000007e1e730e100000004bac93b0100000003272ec501000000032723c881000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,31],⟨[0],[1]⟩⟩,[(18513,.vote 6 7),(24627,.vote 7 8),(389,.successor 5),(10590,.both 6 7),(17256,.nested 7 8),(28624,.late 1 9)],0x10000001dfe0c4c410000001c47ea08c10000001accf6b6c10000001ac94101c100000017982b6c41000000179dbbfbc10000001475ecaac100000017929adcc1000000145faa6cc100000011c98cb42100000011beeac4810000000f3f11f6410000000a2a066561000000079f864ec1000000065a3b46f1000000028a7b700100000008e4dcac21000000079f9fa64100000003cfd1cd61000000028a8f6ec1000000028a80c8c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,47],⟨[0],[1]⟩⟩,[(48018,.vote 0 1),(8662,.vote 6 7),(8710,.vote 7 8),(6563,.both 6 7),(10501,.nested 7 8),(17547,.late 1 9)],0x1000000116ccaf8a1000000105f127f810000000f76c4e7a10000000f76c4e7a10000000d80bed6a10000000d80bed6a10000000b8ab8c5a10000000d80bed6a10000000b8ab8c5a100000009a27fc4110000000b7911c4f1000000095389eb11000000059ad9833100000004b981426100000003efe4e21100000001932ce4010000000615642d8100000004b972c5a10000000193277a61000000019323d0e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,63],⟨[0],[1]⟩⟩,[(59419,.vote 0 1),(7134,.vote 6 7),(7366,.vote 7 8),(4946,.both 6 7),(7913,.nested 7 8),(13222,.late 1 9)],0x10000000d21397a010000000c55fc21c10000000ba6f0a8010000000ba6f0a8010000000a2ca7d6010000000a2ca7d60100000008b25f04010000000a2ca7d60100000008b25f040100000007427cc6a1000000084b9736c1000000071eb4b0c100000004391df961000000038f5674c100000002f77f1c11000000012fc88e01000000038f5b06c1000000012fc558c1000000012fd05541000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,95],⟨[0],[1]⟩⟩,[(85604,.vote 0 1),(3894,.vote 7 8),(5251,.late 1 8),(5251,.late 1 9)],0x100000009f9f309010000000958850cc100000008cd7c170100000008cd7c170100000007a105250100000007a105250100000006748e330100000007a105250100000006748e330100000005481741010000000548174101000000041ba04f0100000004b1dbc801000000038564d60100000001c2b26b01000000012c76f20100000001c2b26b01000000012c76f201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,127],⟨[0],[1]⟩⟩,[(85379,.vote 0 1),(3852,.vote 7 8),(5385,.late 1 8),(5385,.late 1 9)],0x10000000a3b1f9b0100000009959306410000000906fdc5010000000906fdc50100000007d2dbef0100000007d2dbef01000000069eba190100000007d2dbef01000000069eba1901000000056a984301000000056a9843010000000436766d0100000004d0875801000000039c65820100000001ce32c101000000013421d601000000013421d601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,191],⟨[0],[1]⟩⟩,[(54975,.vote 6 7),(124,.gap 6 7),(44901,.late 1 9)],0x10000003223a2da010000002f7172c9210000002d1f021b010000002d1f021b01000000281a615c01000000281a615c010000002315c09d01000000281a615c010000002315c09d010000001e111fde010000001e14ac120100000019100b53010000001407de60010000000f06c9d5010000000a17724e010000000a09417e010000000007186801000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,3,5,15,15,0,0,0,0,0,0] [0,0,1,3,5,15,31,63,191,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated43) (Vetted.all validated44)) (Vetted.join (Vetted.all validated45) (Vetted.all validated46))) (Vetted.join (Vetted.join (Vetted.all validated47) (Vetted.all validated48)) (Vetted.join (Vetted.all validated49) (Vetted.all validated50))))
  exact ⟨tree2,pathCheck2,v⟩

open Balance Cover Insert Tercio
open Balance
theorem crown_formula (d : List ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => List ℕ) d (fun _ v => v ++ [2^v.length-1]) n = raiseBy n d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change crown _ = crown (raiseBy n d)
    exact congrArg crown ih
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H3_R1.H1 := by
  intro tables d s pre c a b3 v low high
  have bounds : Rank.Inputs := by
    intro w t q n
    obtain ⟨x,y⟩ := raise_rare t q 100
    have h := tables (raiseBy 100 w) (orders (raiseBy 100 w))
      ⟨x.earlier,x.transitive,nodup_orders _,fun _ => mem_orders,y⟩
      (by rw [raiseBy_length];omega) ⟨raiseBy 99 w,rfl⟩
    exact (Averages.translate (List.Perm.refl (orders (raiseBy 100 w)))).mp h
  obtain ⟨t,u,nd,all,rare⟩ := pre
  have perm : s.Perm (orders d) :=
    Insert.same nd (nodup_orders d) fun w => (all w).trans mem_orders.symm
  have q : Gap.Rare d := by
    intro x y g h
    rw [← perm.countP_eq,← perm.length_eq]
    exact rare x y g h
  have top : Topological d := ⟨t,u⟩
  obtain ⟨z,g⟩ := raise_rare top q 100
  have long : 13 ≤ (raiseBy 100 d).length := by rw [raiseBy_length]; omega
  have size : 4 ≤ d.length := by obtain ⟨_,_,i,_,j,_⟩ := b3; omega
  obtain ⟨e,f⟩ := Slots.sufficient (Rank.sufficient bounds) d top q size
  refine Parts.clear path0 path1 path2 z long (raiseBy_cross a 100)
    (Gap.unique z (raiseBy_cross b3 100) g e) (f.suffice g) ?_
  rw [← crown_formula]
  exact ⟨Or.inr low,Or.inr high⟩
