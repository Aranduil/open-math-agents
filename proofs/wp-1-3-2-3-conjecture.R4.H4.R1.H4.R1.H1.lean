import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H4_R1_H4_R1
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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,7,15,63,63,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,255],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,383],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,7,15,63,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,255],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255],true⟩ [⟨[],[0]⟩]]]],.leaf ⟨[0,0,1,7,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,5],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,7,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,159],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,223],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,15,15,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,63],true⟩ [⟨[],[0]⟩],.reserve,.reserve],.reserve,.reserve],.reserve]]],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,7,7,15,63,63,127,5,0,0,0] [0,0,1,7,15,15,31,63,31,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,5],⟨[],[0]⟩⟩,[(51399,.height 10),(7382,.nested 8 10),(41219,.nested 9 10)],0x10000003e4105ee0100000038bc6c4221000000380e9cb6c100000032501331c10000003507515f410000002ded28c38100000026d30027c100000026d30027c10000001fb8d78c010000001fb8d78c01000000189eaef041000000118486548100000012d69377c10000000cc46b16810000000350351d0100000000a01a54010000003196c091410000002acca51f81000000240289adc1000000240289adc10000001d386e3c010000001d386e3c01000000166e52ca410000000fa4375881000000114651a5c10000000b84366e810000000210007501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,7],⟨[],[0]⟩⟩,[(51370,.height 10),(7375,.nested 8 10),(41255,.nested 9 10)],0x10000003dbf94b9010000003801df9b010000003801df9b0100000032442a7d0100000032442a7d010000002de2498f8100000026c8c0410100000026c8c041010000001faf36f2810000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df781000000240739050100000024073905010000001d3c1412810000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,15],⟨[],[0]⟩⟩,[(9688,.height 8),(46490,.height 10),(43822,.nested 9 10)],0x1000000405a58dc810000003a1314e6810000003a1314e68100000033cbd0f08100000033cbd0f0810000002d848cfa8100000028df345281000000266c535d81000000215e7fe201000000215e7fe20100000019ddcb7181000000125d17010100000013db4041810000000d6fb8d901000000035bae20010000000098aa08010000002630372e810000001efbd7c2010000001efbd7c20100000017c7785581000000109318e901000000125d972d810000000c3e64c901000000022a5a1001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,23],⟨[],[0]⟩⟩,[(11556,.height 8),(46842,.height 10),(41602,.nested 9 10)],0x100000042eb0c18810000003c64445e810000003c64445e8100000035dd7ca48100000035dd7ca4810000002f56b4ea81000000283b256bc10000002b230c43810000002372b50001000000211f95ed010000001bc25dbc810000001412067901000000145cff96810000000df746ff0100000004b157f201000000012bd5d00100000026195b21810000001efeeec60100000017e4826a8100000010ca160f01000000116f690e810000000b9f9b5f0100000002953d5801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,31],⟨[],[0]⟩⟩,[(11580,.height 8),(46733,.height 10),(41687,.nested 9 10)],0x100000042676f78010000003be3164d010000003be3164d01000000355ebd2201000000355ebd22010000002eda63f701000000282458ef2100000028b96e85c1000000235f408801000000210aea2d810000001bb0bc2fc1000000140237d781000000144a5db0c10000000de727cc8100000004a52f27010000000120bc04010000001f0f36410100000017f10feac100000010d2e99481000000117887a6c10000000ba5afc48100000002969ce801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,47],⟨[],[0]⟩⟩,[(11598,.height 8),(46648,.height 10),(41754,.nested 9 10)],0x100000041ea53e1810000003b67e56f810000003b67e56f8100000034e576fd8100000034e576fd810000002e63088b8100000028126068c1000000277d0d7b0100000020fa9f0901000000234feac0010000001ba2d6728100000013f5c22501000000143bcf7e810000000dda8d7b01000000049b998a0100000001180974010000001f1be2e20100000017fad34e8100000010d9c3bb01000000117fb7dc810000000baa7a93010000000297a49401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,63],⟨[],[0]⟩⟩,[(11494,.height 8),(47126,.height 10),(41379,.nested 9 10)],0x1000000421749e4010000003b8a2830010000003b8a28300100000034fd067c0100000034fd067c010000002e6fe4c80100000027e2c3140100000027e2c314010000002155a160010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127],⟨[],[0]⟩⟩,[(33333,.height 8),(33333,.height 9),(33333,.height 10)],0x10000006ed386f64100000063a688694100000063a6886941000000587989dc41000000587989dc410000004d4c8b4f41000000421f8cc241000000421f8cc24100000036f28e354100000036f28e35410000002bc58fa8410000002186fba7010000001a13a7490100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,191],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000737be76001000000684ee18001000000684ee180010000005d21dba0010000005d21dba00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,255],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000743aa38001000000690d9da001000000690d9da0010000005de097c0010000005de097c00100000052b391e00100000047868c000100000047868c00010000003c598620010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,383],⟨[],[0]⟩⟩,[(50000,.height 8),(50000,.height 10)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511],⟨[],[0]⟩⟩,[(100000,.height 10)],0x10000007aef40a0010000006fc23ac0010000006fc23ac001000000649534e001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000684ee180010000005d21dba0010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc42001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000399923dc01000000327bffb381000000327bffb3810000002b5edb8b010000002441b762810000002441b762810000001d24933a010000001d24933a0100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e401000000362916e4010000002f63f407810000002f63f40781000000289ed12b0100000021d9ae4e8100000021d9ae4e810000001b148b72010000001b148b7201000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa0100000038169daa01000000311676c541000000311676c5410000002a164fe081000000231628fbc1000000231628fbc10000001c160217010000001c160217010000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000037ab9d160100000030b629734100000030b629734100000029c0b5d08100000022cb422dc100000022cb422dc10000001bd5ce8b010000001bd5ce8b0100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,1],⟨[],[0]⟩⟩,[(51512,.height 9),(48488,.nested 8 9)],0x10000003d850dd0010000003991b3900100000036dc13340100000032751e3a0100000032751e3a010000002b5888e401000000243bf38e01000000243bf38e010000001d1f5e38010000001d1f5e38010000001602c8e2010000000ee6338c0100000000ad08e00100000036308730010000002f6a764a010000002f6a764a0100000028a465640100000021de547e0100000021de547e010000001b184398010000001b18439801000000145232b2010000000d8c21cc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,2],⟨[],[0]⟩⟩,[(51501,.height 9),(48499,.nested 8 9)],0x10000003c9a39d881000000362b531861000000398e8de601000000327234fcc10000002fbc6c58410000002b55dc13810000002439832a410000002439832a410000001d1d2a41010000001d1d2a41010000001600d157c10000000ee4786e8100000000abc69c010000003633acda010000002f6d373ec100000028a6c1a38100000021e04c084100000021e04c08410000001b19d66d010000001b19d66d01000000145360d1c10000000d8ceb3681000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,3],⟨[],[0]⟩⟩,[(51464,.height 9),(48536,.nested 8 9)],0x10000003c1a555e01000000362013c30100000036cda7cc0100000032686a46010000002fb21a22010000002b4cdc9c0100000024314ef20100000024314ef2010000001d15c148010000001d15c1480100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000021e6e9c20100000021e6e9c2010000001b1f2168010000001b1f2168010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,5],⟨[],[0]⟩⟩,[(51442,.height 9),(48558,.nested 8 9)],0x10000003b9f457601000000361963b9c1000000356bbb8c810000002fabf71681000000326297cb810000002b4782fb01000000242c6e2a81000000242c6e2a810000001d11595a010000001d11595a0100000015f64489810000000edb2fb90100000000a50618010000002f7bfc5f8100000028b36a9b0100000021ead8d68100000021ead8d6810000001b224712010000001b224712010000001459b54d810000000d91238901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,7],⟨[],[0]⟩⟩,[(51406,.height 9),(48594,.nested 8 9)],0x10000003b1f65dd810000003560a913810000003560a913810000002fa1ec49810000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,15],⟨[],[0]⟩⟩,[(52677,.height 9),(47323,.nested 8 9)],0x10000003b075ce9410000003524430a410000003524430a410000002f41292b410000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,23],⟨[],[0]⟩⟩,[(52626,.height 9),(47374,.nested 8 9)],0x10000003a13d5c5810000003432316f810000003432316f810000002e508d19810000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,31],⟨[],[0]⟩⟩,[(52490,.height 9),(47510,.nested 8 9)],0x10000003972e5d201000000339525940100000033952594010000002db76556010000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,47],⟨[],[0]⟩⟩,[(54850,.height 9),(45150,.nested 8 9)],0x10000003c48000a810000003626baa4810000003626baa4810000003005753e810000003005753e8100000029e42fd88100000023f8bd224100000023574513010000001d35ffad010000001fbbdfea010000001857aa658100000010f374e101000000022b09d801000000193ac2620100000012ec11c9810000000c9d613101000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,63],⟨[],[0]⟩⟩,[(54717,.height 9),(45283,.nested 8 9)],0x10000003bacca2781000000358f52e081000000358f52e0810000002f71db99810000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de010000005c0961de0100000050dc5bfe0100000050dc5bfe0100000045af561e010000003a82503e010000003a82503e010000002f554a5e010000002f554a5e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,23],⟨[],[0]⟩⟩,[(50345,.height 6),(6502,.vote 4 5),(28769,.nested 4 5),(14384,.successor 5)],0x10000002a99b62ec100000024f95463c100000024f95463c10000001f58f298c10000001f58f298c10000001c21ddfa810000000c0e800b01000000141847bae10000000809b476010000000809b81f81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,31],⟨[],[0]⟩⟩,[(42836,.height 6),(57164,.vote 4 5)],0x1000000264c61e0010000002182d5a4010000002182d5a4010000001cb94968010000001cb949680100000017efbd2c010000000e5ca4b4010000000e5ca4b4010000000993187801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,0],⟨[],[0]⟩⟩,[(51406,.height 6),(48594,.nested 5 6)],0x10000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,0],⟨[0],[]⟩⟩,[(51406,.height 5),(48594,.nested 4 5)],0x1000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,1],⟨[],[0]⟩⟩,[(52677,.height 6),(47323,.nested 5 6)],0x1000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,2],⟨[],[0]⟩⟩,[(40401,.height 6),(41643,.vote 5 6),(17956,.nested 5 6)],0x1000000219ce601010000001cd8cd08810000001e19e11401000000191590e6010000001814b41001000000141140b8010000000f0cf08a010000000504502e010000000c8ac873010000000a08a05c0100000007867845010000000504502e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,3],⟨[],[0]⟩⟩,[(38946,.height 6),(43744,.vote 5 6),(17309,.nested 5 6)],0x1000000203dbefc010000001bcedbac610000001c0cc28941000000182e4f3d010000001736b3c9810000001358407d410000000e8231bd8100000004d6143e0100000009ac12830100000007410de24100000004d6094181000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,5],⟨[],[0]⟩⟩,[(17226,.height 6),(68516,.vote 2 3),(14258,.nested 5 6)],0x10000000eefabdd010000000d02d4df010000000b15fde101000000092926e30100000009f51d3e0100000007a24b1281000000054f78e70100000000a9d4900100000007f79f8e0100000005f9b7aa8100000003fbcfc701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,0],⟨[],[0]⟩⟩,[(33273,.height 7),(34583,.nested 5 6),(32144,.nested 6 7)],0x10000001f63571e810000001ac57af7810000001ac57af78100000016279ed08100000016279ed08100000012811e06c10000000cebe6828100000001c1777a010000000f1fdbadc10000000a2ac5d08100000000409a16010000001e2054b08100000019a2c5948100000019a2c5948100000015253678810000001525367881000000119f02b9c10000000c2a1840810000000140434e010000000e7e5a76c100000009a991a481000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,7,0],⟨[0],[]⟩⟩,[(30413,.height 6),(9325,.vote 4 5),(30002,.nested 4 5),(30260,.nested 5 6)],0x100000018b71fa70100000018b71fa7010000001478907901000000147890790100000011109898810000000bfb721d0100000001d12526010000000ca8c0918100000008736b73010000000008c136010000001cc9e8c701000000188fba3401000000188fba340100000014558ba10100000014558ba10100000010f1f45b810000000be12e7b0100000001bfa2ba010000000c92dd8a810000000861e90701000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,7,1],⟨[],[0]⟩⟩,[(33258,.height 7),(34567,.nested 5 6),(32176,.nested 6 7)],0x10000001d46bd90810000001ac213628100000018f5cb5a8100000016246a808100000016246a8081000000127dffafc10000000ce918bc8100000001bf4ad6010000000f176b08c10000000a243fe481000000003de99c0100000019ab782481000000152cc41081000000152cc4108100000011a54e0dc10000000c2f5be8810000000143779e010000000e7ca302c100000009a86cac81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,7,2],⟨[],[0]⟩⟩,[(33252,.height 7),(34555,.nested 5 6),(32193,.nested 6 7)],0x10000001cabbf3841000000188144b9e10000001ac0ec95c100000016235085010000001456ca3b81000000127cdc8c810000000ce818638100000001be9011810000000f12d728c10000000a20c25681000000003c98b20100000019b03d74c10000001530edbd0100000011a8c61d810000000c324e4d8100000001455ead810000000e7b596bc100000009a790f281000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,7,3],⟨[],[0]⟩⟩,[(31332,.height 7),(7323,.vote 6 7),(32262,.nested 5 6),(29083,.nested 6 7)],0x10000001ae63ac181000000174324e82100000017ab27304100000014fac15481000000135ab83401000000119113d4c10000000c59e35c0100000001eb826a810000000ec70f22810000000a04ef89010000000080b0560100000012f7fffc810000000fceaaa7c10000000ad7d25a0100000000ea21be810000000d85564b8100000009038edd01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,7,15,7,5],⟨[],[0]⟩⟩,[(644,.height 5),(40233,.height 7),(10984,.vote 5 6),(11753,.vote 5 7),(12811,.nested 5 6),(23575,.nested 6 7)],0x100000026f1b6b4410000002265d0977100000022280193810000001d96817c810000001e8a4e82e10000001a0942270100000014753d0841000000094eed9a210000000ee4b131c10000000b2b855a8100000003b92dac0100000011df9fdd010000000eddb923010000000b264ada4100000003b92a02810000000595bf03c100000003b92a0281000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,7,7],⟨[],[0]⟩⟩,[(31128,.height 7),(7335,.vote 6 7),(32409,.nested 5 6),(29128,.nested 6 7)],0x10000001a19970f81000000169f02c781000000169f02c78100000013246e7f8100000013246e7f810000001161ffd4410000000c2f45ef8100000001c9d226010000000eb335f54100000009f2f44381000000007270e0010000000fd174c4410000000ad7f34f8100000000e4f066010000000d951bc541000000090e128381000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,7,15],⟨[],[0]⟩⟩,[(27382,.height 6),(15212,.height 7),(34094,.vote 5 6),(11142,.vote 6 7),(12170,.nested 5 6)],0x10000002771269b0100000022ae86d50100000022ae86d5010000001debe70f010000001debe70f0100000019805338810000001466a783010000000a335018010000000be694ed410000000880213bc100000003667008010000000a33576b0100000003667008010000000366775b01000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,7,15,7,31],⟨[],[0]⟩⟩,[(11014,.height 6),(11014,.height 7),(55944,.vote 5 6),(22028,.vote 6 7)],0x1000000162809040100000013b1cf200100000013b1cf2001000000113b953c01000000113b953c010000000ec55b58010000000c4f2174010000000762adac0100000004ec73c80100000003b156d601000000027639e401000000027639e401000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,7,15,7,39],⟨[],[0]⟩⟩,[(40459,.height 7),(49796,.nested 5 6),(9745,.successor 6)],0x1000000239d4770010000001f17bcdf010000001f17bcdf010000001a92324e010000001a92324e010000001887a1730100000011871d2c010000000386149e0100000023cdf6d10100000019f8f2208100000006dd781c0100000014de87fd010000000de9affe01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,7,47],⟨[],[0]⟩⟩,[(38976,.height 7),(49802,.nested 5 6),(11222,.successor 6)],0x1000000229deec9010000001e42d209010000001e42d2090100000019e7b5490100000019e7b549010000001831df1a8100000011317bc9010000000330b526010000002334df88410000001925c43cc1000000063418bc010000000dea1ddb01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,7,63],⟨[],[0]⟩⟩,[(35299,.height 7),(49834,.nested 5 6),(14868,.successor 6)],0x10000002022b328010000001c30c98f010000001c30c98f01000000183edff601000000183edff601000000175ac7a081000000105b0cc401000000025b970b010000001e04c0248100000014c60322010000000491123a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,0],⟨[],[0]⟩⟩,[(34185,.height 7),(33529,.nested 5 6),(32286,.nested 6 7)],0x10000001fa5ae26c10000001aecb64d410000001aecb64d410000001633be73c10000001633be73c1000000117ac69a410000000db1a02f8100000002600d9f010000000a37811781000000006ca962010000001d865f3cc10000001903bc14410000001903bc1441000000148118ebc1000000148118ebc10000000ffe75c3410000000c6ba409810000000186badb01000000095e2e5381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,0],⟨[0],[]⟩⟩,[(28539,.height 6),(5705,.vote 4 5),(39555,.vote 5 6),(9357,.nested 4 5),(16843,.nested 5 6)],0x100000018bf29c20100000018bf29c20100000015162f6cc100000015162f6cc1000000116d3517810000000e0727f00100000007d7cb5c81000000068924e3e1000000029d40200100000010a48387410000000e4a2942010000000e4a2942010000000befcefcc10000000befcefcc1000000099574b781000000077e07a001000000029d4b1c81000000029d43c981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,1],⟨[],[0]⟩⟩,[(34074,.height 7),(33622,.nested 5 6),(32304,.nested 6 7)],0x10000001d6622ac810000001acb586e8100000018fd3ba68100000016156c9c8100000016156c9c81000000115f80ca810000000d9a10b101000000024d419c010000000a2f64ad01000000006547bc01000000190395a08100000014804dac8100000014804dac810000000ffd05b8810000000c6a397d010000000182b224010000000964d53501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,2],⟨[],[0]⟩⟩,[(5878,.height 5),(39122,.height 7),(24095,.vote 5 7),(9358,.nested 5 6),(21547,.nested 6 7)],0x100000028195c6f2100000022c4d7b9010000002446220fa10000001ea48e7b610000001d705302e10000001902fae72100000013a456556100000009d22d74a10000000bc8fa310100000003eda64a01000000148f88e7a100000010e4c878610000000d3a08092100000009d2369c6100000003edb1468100000003edad9d01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,3],⟨[],[0]⟩⟩,[(3507,.height 5),(39727,.height 7),(23284,.vote 5 7),(10956,.nested 5 6),(22526,.nested 6 7)],0x100000026aa23f34100000021ba5a4981000000220ae974c10000001dd71885410000001c94dbd84100000018610ae8c100000013395a5541000000099ca896c10000000b88cdf80100000003d83fc60100000010623950410000000cd84b96c1000000099cbae64100000003d847190100000003d84e6c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,5],⟨[],[0]⟩⟩,[(313,.height 5),(40369,.height 7),(22525,.vote 5 7),(13051,.nested 5 6),(23742,.nested 6 7)],0x1000000249fe975a100000020304b13610000001fdb62a0210000001b4f76c2210000001ca3188f21000000176d5bcaa10000001294f81e61000000094a79c5410000000b26330c8100000003b76792010000000fa12e10210000000c472514a1000000094a75316100000003b7603f0100000003b763e881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,7],⟨[],[0]⟩⟩,[(16146,.height 5),(29063,.height 7),(20345,.vote 5 6),(21528,.vote 6 7),(12917,.nested 6 7)],0x100000029aa4c3461000000249cdb9961000000249cdb99610000001f8f6afe610000001f8f6afe610000001ade5e1f21000000157489c8610000000ad3a8ad810000000905b42e01000000039be1ac010000000e6f8fd7c10000000ad3ac5701000000039be55581000000039be1ac01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,7,15,15,15],⟨[],[0]⟩⟩,[(26330,.height 7),(24644,.vote 5 6),(29381,.vote 6 7),(7016,.nested 5 6),(12629,.nested 6 7)],0x10000001a4a2617410000001758d769410000001758d76941000000146788bb41000000146788bb4100000011763a0d410000000f116e71010000000815caf1810000000647404c81000000030ffa3e0100000005e17fb70100000001f5d6758100000001f5d2cc01000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,0],⟨[],[0]⟩⟩,[(50933,.height 8),(5668,.nested 6 8),(43399,.nested 7 8)],0x100000033dc11b4c10000002ccbe8e9810000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd810000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,0],⟨[0],[]⟩⟩,[(47805,.height 7),(6136,.wait 5 6 5),(46059,.nested 6 7)],0x10000002a2fb21f810000002a2fb21f81000000238e8b4c41000000238e8b4c410000001ced647901000000165cb526c10000000fab16d2810000001238b46dc10000000c471b02810000000247da2a010000000063e82c010000002eab5c00c1000000283c294381000000283c29438100000021ccf6864100000021ccf686410000001b5dc3c90100000014ff088cc10000000e7f5e4e81000000113eefffc10000000b7f4aaa81000000018009d201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,1],⟨[],[0]⟩⟩,[(47333,.height 8),(7848,.wait 6 7 6),(44819,.nested 7 8)],0x10000002e147787810000002a75afab8100000027f48b970100000023eae8624100000023eae862410000001d6021190100000016ea697ac1000000104a928681000000118e969fc10000000be457ce81000000030ae49e01000000008fda2c0100000027a66ccf810000002163929c410000002163929c410000001b20b8690100000014f2ede0c10000000e9b0402810000001026f531c10000000ac4a3768100000001eb304601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,2],⟨[],[0]⟩⟩,[(47327,.height 8),(7796,.wait 6 7 6),(44876,.nested 7 8)],0x10000002d347061010000002749e9df810000002a6c5be60100000023e1583001000000215f635e010000001d56547a0100000016e03cb58100000010404d0e01000000119027a0010000000be42f860100000003006dbf01000000008c3f520100000027af1f4c01000000216a3b3f010000001b2557320100000014f55f16810000000e9b8f180100000010318953010000000acbb0e20100000001e7ef1b01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,3],⟨[],[0]⟩⟩,[(47263,.height 8),(7821,.wait 6 7 6),(44916,.nested 7 8)],0x10000002cb37995810000002735b9c20100000027d65b958100000023cf6aaf81000000214ce361810000001d45f27b8100000016d17765e1000000103302138100000011836c59010000000bd9b6dc0100000002f6176ec100000000864be20100000021731536810000001b2cc2f38100000014fb6dcee10000000ea01e6d810000001033aea4010000000acd1f180100000001e97faac1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,5],⟨[],[0]⟩⟩,[(47703,.height 8),(9115,.wait 6 7 6),(43183,.nested 7 8)],0x10000002d94725fd100000028732192b100000027d8b25b110000002283e7261100000024eda404910000001e63fa605100000017f2c6d8b10000001150a717d100000011914719c10000000c0c65b681000000040c6796110000000102a2f001000000209521d1c10000001a8cc9a581000000149ce795e10000000e7c194d010000000f0aafc1c10000000a071fd681000000023a7cbb41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,7],⟨[],[0]⟩⟩,[(47639,.height 8),(9126,.wait 6 7 6),(43235,.nested 7 8)],0x10000002d1a695b6100000027c772e66100000027c772e66100000022747c716100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,15],⟨[],[0]⟩⟩,[(47423,.height 8),(9163,.wait 6 7 6),(43414,.nested 7 8)],0x10000002ba35037d1000000265687cad1000000265687cad10000002109bf5dd10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,0],⟨[],[0]⟩⟩,[(47726,.height 9),(7075,.gap 6 8),(6590,.nested 7 9),(38609,.nested 8 9)],0x100000033dde849810000002d452ac8410000002d452ac84100000026ac6d470100000026ac6d47010000002013afc5c1000000197af2448100000012e234c341000000146383adc10000000e953105810000000e08ea60810000000a55e3698100000005b0b9c0c100000002f88bb50100000002aec9df010000000090989a01000000307a54ad810000002a29e379410000002a29e3794100000023d972450100000023d97245010000001d890110c100000017388fdc8100000010e81ea84100000012696d92c10000000ce36737810000000c5e5d99810000000934b2358100000004473c3fc100000001d75a81010000000194d5b201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,0],⟨[0],[]⟩⟩,[(31862,.height 8),(5859,.gap 5 7),(30562,.nested 6 7),(31717,.nested 7 8)],0x10000001e27b740e10000001e27b740e100000019b5476f2100000019b5476f210000001542d79d6100000010d067cba10000000d3890ab610000000d042b47410000000a13f4c001000000029e7fa4e100000000c924eb810000000b415d6501000000089a8efb01000000015fd93e0100000000084c060100000022685eeea10000001dfa151fe10000001dfa151fe1000000198bcb5121000000198bcb5121000000151d81826100000010af37b3a10000000d1b8696610000000ce721324100000009fb10ae010000000289c195e100000000b88cdf810000000b287953010000000889f6ef01000000014f413201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,1],⟨[],[0]⟩⟩,[(34180,.height 9),(5566,.gap 6 8),(27900,.nested 7 8),(32354,.nested 8 9)],0x10000002443178ec100000021a5bf04c10000001fd6eb21c10000001cec6f47410000001cec6f474100000018331f89c10000001379cfcc410000000f880e7bc10000000f75ecc2810000000c236a0c0100000004865226c100000002602aeb010000000b81fece01000000089c885a01000000020f754c0100000000687c0c010000001f6714c2c10000001ae2030b410000001ae2030b41000000165cf153c100000011d7df9c410000000e1a5c51c10000000e083a98810000000ae9f5e80100000003811c08c1000000018f32d3010000000a488aaa0100000007cb904201000000013e7d3401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,2],⟨[],[0]⟩⟩,[(33671,.height 9),(6835,.gap 6 8),(27586,.nested 7 8),(31908,.nested 8 9)],0x100000023197170010000001ee3ff0581000000211e8e41010000001c76ff31010000001aae8c9b0100000017cf7021010000001327e111010000000f45a17a810000000e73bf02810000000b550c7501000000046be4678100000002026974010000000bf1f27901000000087edd23010000000250dc76010000000064e132010000001ef3b7ae010000001a7e99370100000016097ac00100000011945c49010000000de48d4b810000000d12aad3810000000a2668df01000000036fb16a810000000138a710010000000ac34ee30100000007b51abf0100000001871a1201000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,3],⟨[],[0]⟩⟩,[(33633,.height 9),(6839,.gap 6 8),(27600,.nested 7 8),(31929,.nested 8 9)],0x100000022bed862210000001ed688fa010000001f48b8d9610000001c6ad925210000001aa219a7a100000017c439f361000000131d9ac1a10000000f3c64abe10000000e6a697bc10000000b4cddbb01000000046454106100000001fc21c9810000000be9473c0100000008791cf801000000024a568a01000000006180f0010000001a83547521000000160d75bb6100000011979701a10000000de72163e10000000d152633c10000000a285aeb01000000037091b86100000001391fe9810000000ac4c46c0100000007b61b1801000000018754aa01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,5],⟨[],[0]⟩⟩,[(33603,.height 9),(6842,.gap 6 8),(27616,.nested 7 8),(31938,.nested 8 9)],0x100000022671f69c10000001ecbce65010000001e599648410000001a98328f410000001c6113024100000017bb3f0fc100000013156b1d410000000f351d92c10000000e62fb04810000000b466dc801000000045e68ddc100000001f739af010000000be4123a010000000875cb5c0100000002460be801000000005f45a6010000001a84b6c441000000160e85a4c100000011985485410000000de7a9cdc10000000d15873f810000000a289cd60100000003703abec10000000138ae63010000000ac641480100000007b74010010000000187809c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,7],⟨[],[0]⟩⟩,[(33565,.height 9),(6846,.gap 6 8),(27630,.nested 7 8),(31959,.nested 8 9)],0x1000000220c5a69e10000001e4c0d02e10000001e4c0d02e10000001a8bbf9be10000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,15],⟨[],[0]⟩⟩,[(34849,.height 9),(8787,.gap 6 8),(24482,.nested 7 8),(31882,.nested 8 9)],0x100000023841f9e410000001f9f15eb410000001f9f15eb410000001bba0c38410000001bba0c384100000017d502854100000014d40281c100000010e03004810000000ec33f2ec10000000ba4ad96c100000005f3d10bc100000002ab1ae0c10000000ca9ca1241000000082aa2a3010000000348b62b0100000000a9c5ea01000000124e11ca010000000e91fae0c10000000c92316c0100000009c882c901000000044b6242c10000000178b5fd010000000ac4ae730100000006d716cf0100000001f6cbd201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,31],⟨[],[0]⟩⟩,[(15948,.height 6),(15948,.height 7),(5465,.height 8),(24334,.height 9),(19889,.vote 7 8),(10030,.vote 8 9),(8386,.nested 8 9)],0x10000003fc4402dc100000038df2480c100000038df2480c100000031fa08d3c100000031fa08d3c10000002b14ed26c1000000242fd179c10000001df7cc1a4100000019ef468a81000000150e6cbb0100000011b8e1a6810000000a97c8eb41000000100a7bc40100000008e961340100000008e961340100000003908d480100000011d2b018810000000ab199320100000008e9580c41000000039085f50100000008e961340100000003908d480100000003908d4801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47],⟨[],[0]⟩⟩,[(20193,.height 7),(20193,.height 8),(20193,.height 9),(27552,.vote 7 8),(11871,.vote 8 9)],0x10000003f30569401000000386b28bb01000000386b28bb0100000031a5fae20100000031a5fae2010000002ae0cd0901000000241b9f30010000001d567157010000002090c36d010000001a8c28e5010000000fcc15a5010000000d461472810000000f0b8254010000000b48a1bf0100000006c52dd901000000048373e601000000120dcf98010000000d8a5bb201000000048373e601000000048373e601000000000000000,0xa,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63],⟨[],[0]⟩⟩,[(9838,.height 7),(28644,.height 8),(20286,.height 9),(25613,.vote 7 8),(7262,.vote 8 9),(8358,.nested 7 8)],0x10000003dd67644410000003745189441000000374518944100000030b3bae44100000030b3bae4410000002a225d34410000002390ff84410000001d3b69c8c10000001f70b905c1000000191b234a410000000fdeb5b6010000000c8d9639010000000f1d345b810000000b55e65a4100000006cd294e010000000488c634010000000d9a4b49010000000488c634010000000488bee101000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95],⟨[],[0]⟩⟩,[(6871,.height 8),(36774,.height 9),(56307,.vote 6 7),(47,.both 6 7)],0x1000000324c4293610000002d6b910c610000002d6b910c61000000288adf8561000000288adf856100000023aa2dfe610000001ec995c49100000019ea8862210000001508001c310000001028c01f610000000b5335b5210000000b4a8c7801000000148a776f210000000c51d89661000000083dffccc1000000083839a401000000018eef92c10000000189296a010000000002e31461000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127],⟨[],[0]⟩⟩,[(2,.height 8),(29944,.height 9),(57672,.vote 6 7),(12382,.vote 8 9)],0x100000024d030c60100000021776db80100000021776db8010000001e1eaaaa010000001e1eaaaa010000001ac5e79c01000000176d248e0100000014145f0f0100000011006fa2010000000da7ac94010000000da7ac94010000000a71485a0100000010bb8608010000000a0a1d38010000000a0a1d380100000006b168d00100000000001d4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,159],⟨[],[0]⟩⟩,[(33333,.height 6),(33333,.height 7),(33333,.height 9)],0x10000005f9d656101000000547066d401000000547066d401000000494368470100000049436847010000003e1669ba0100000032e96b2d0100000028fa500501000000204918420100000018d5c3e40100000018d5c3e4010000000b2cfe8d010000002186fba70100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,223],⟨[],[0]⟩⟩,[(50000,.height 6),(50000,.height 9)],0x10000005efeb1f00100000053d1ac100100000053d1ac100100000048a4a6300100000048a4a630010000003d77a05001000000324a9a70010000002cb41780010000001bf08eb001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a0010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,47],⟨[],[0]⟩⟩,[(22762,.height 7),(22762,.height 8),(54476,.vote 5 6)],0x10000002b3ed7be01000000262864020100000026286402010000002111f046010000002111f046010000001bfb7c8a0100000016e508ce0100000010f581c80100000010f581c8010000000cb821560100000007a1ad9a01000000051673bc0100000007a1ad9a01000000051673bc01000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63],⟨[],[0]⟩⟩,[(3290,.height 7),(22913,.height 8),(63986,.vote 5 6),(9811,.slope 7 8)],0x100000017cd3c2a0100000014df8fa90100000014df8fa90100000011f1e3280100000011f1e328010000000f0436a7010000000c168a2601000000063b312401000000063b312401000000034d84a30100000004648dbe0100000002edb3d40100000002eda52e01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,7,7,15,63,63,127,5,0,0,0] [0,0,1,7,15,15,31,63,31,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3))) (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.all validated5)) (Vetted.join (Vetted.all validated6) (Vetted.all validated7))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.leaf ⟨[0,0,1,7,7,15,63,63,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,127,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,639],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,895],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,1535],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,511,2047],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,639],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,895],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,63,63,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,127,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩]]],.leaf ⟨[0,0,1,7,7,15,63,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,127,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,127,127,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,63,127,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,127,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,127,255,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,1535],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,511,2047],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,127,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩]]]]]],.leaf ⟨[0,0,1,7,7,23],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,31,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,31,63],false⟩ [⟨[0,1,2],[3,5]⟩]]],.split [.split [.leaf ⟨[0,0,1,7,15,3,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,3,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,15,3,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,3,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,3,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,3,35],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,3,39],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,3,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,3,63],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,7,15,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,15,5,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,5,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,5,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,5,31],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,5,37],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,5,39],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,5,47],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,5,63],false⟩ [⟨[0,1,2],[3]⟩]],.split [.leaf ⟨[0,0,1,7,15,7,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,7,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,7,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,15],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,7,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,7,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,7,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,31,39],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,31,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,31,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,31,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,31,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,7,39],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,7,63],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,7],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,15,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,15,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,143],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,15,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,31,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,303],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,31,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,31,95,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,351],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,479],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,31,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,95],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,31,127,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,639],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,895],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,15,31,31,127,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,15,31,31,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,47,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.reserve]]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,7,7,15,63,63,127,5,0,0,0] [0,0,1,7,15,15,31,63,31,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,5],⟨[0,1,2],[3]⟩⟩,[(8617,.wait 7 8 7),(44967,.nested 8 9),(46416,.late 3 10)],0x10000002d87586bc10000002d4120d04100000029990085010000002327668bc10000002327668bc10000001cb5cc92810000001cb5cc9281000000165b5294210000000fd298a00100000010c41d20c10000000b490bf28100000002c124b7c10000000052e996010000002b791c174100000027fa70970100000021b24b68c100000021b24b68c10000001b6a263a810000001b6a263a8100000015392107210000000ed9dbde010000000ff4d529c10000000aa338c681000000021b518bc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,7],⟨[0,1,2],[3,5]⟩⟩,[(7876,.wait 7 8 7),(44793,.nested 8 9),(47331,.late 3 10)],0x10000002e82a486c10000002bab1a44a10000002a78e05c8100000023ee5754c100000023ee5754c10000001d63ce4d010000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000002160d386c10000001b1ee75d010000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,15],⟨[0,1,2],[3,5]⟩⟩,[(7821,.wait 7 8 7),(44916,.nested 8 9),(47263,.late 3 10)],0x10000002cb379958100000029dcfae8e1000000276b45088100000023cf6aaf81000000214ce361810000001d45f27b810000001d45f27b8100000016d17765e1000000103302138100000011836c59010000000bd9b6dc0100000002f6176ec100000000864be20100000021731536810000001b2cc2f3810000001b2cc2f38100000014fb6dcee10000000ea01e6d810000001033aea4010000000acd1f180100000001e97faac1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,23],⟨[0,1,2],[3,5]⟩⟩,[(9114,.wait 7 8 7),(43179,.nested 8 9),(47707,.late 3 10)],0x10000002d2eb1c0210000002a515fe90100000027d9c93f2100000021ea75300100000024ee8ef6a10000001e64cf59610000001bfb2120e100000017f38528e10000001151501ee10000001192142dc10000000c0d157e81000000040ce60ae1000000010318200100000020945951410000001a8c25c401000000149c67a3810000000e7bbea9810000000f0a57ddc10000000a06e53e81000000023a6cb581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,31],⟨[0,1,2],[3,5]⟩⟩,[(9131,.wait 7 8 7),(43260,.nested 8 9),(47609,.late 3 10)],0x10000002caa48b8d100000029ce78847100000027582dfdd100000021d2815b51000000226d3711d10000001e5087c3d10000001be5b0e9d100000017e182b67100000011417b73d1000000117fb433010000000bfd6b7c0100000004016cee9100000000f8da0e010000001a98e3d08100000014a64bca210000000e82b18e810000000f119310010000000a0bb76001000000023b7d1741000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,47],⟨[0,1,2],[3,5]⟩⟩,[(9143,.wait 7 8 7),(43317,.nested 8 9),(47540,.late 3 10)],0x10000002c2e448ad1000000295383db5100000026de232ed100000021c1a51f710000002126bb39910000001bd699dd910000001e4241751100000017d4d5a67100000011365725910000001172c3d2410000000bf263ff8100000003f95a23d100000000f1a45a010000001aa1dbf98100000014ad4257e10000000e879604010000000f16a8f1410000000a0f1b4b81000000023c3d5c41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,63],⟨[0,1,2],[3,5]⟩⟩,[(21334,.vote 8 9),(12752,.wait 7 8 7),(23415,.nested 8 9),(2569,.late 3 8),(39931,.late 3 10)],0x100000029978d8001000000270a45828100000024d79e34010000002017aee8010000002017aee8010000001b57bf9c010000001b57bf9c010000001761833b4100000012756688210000000ec446dac10000000b1333c481000000093ab6d08100000003b10d98010000000c4e5a7341000000093ac48c210000000589a4dec100000003b118948100000003b11e4201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,3],⟨[0,1,2],[5]⟩⟩,[(8159,.gap 7 9),(23940,.nested 8 9),(33679,.nested 9 10),(34221,.late 5 11)],0x1000000253de56901000000256a22de610000002287f4dea10000001dc3feb0610000001dc3feb06100000019000882210000001900088221000000143c1253e100000010235798a10000000ea47911e10000000b752ca3a100000005605946a1000000027a379e810000000ab3160e0100000006ee5966010000000210e38201000000001f0374010000002483d0b10100000021dd61e0a10000001d28ed6c610000001d28ed6c61000000187478f821000000187478f82100000013c00483e10000000fb6cb82a10000000e476eb5e10000000b27a401a10000000512d0a4a1000000023c30b6810000000a560bb20100000006b0527e0100000001d2dc9a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,5],⟨[0,1,2],[3]⟩⟩,[(6215,.gap 7 9),(26231,.nested 8 9),(33232,.nested 9 10),(34322,.late 3 11)],0x1000000251cb872c100000024e888960100000022347438c10000001d70ccc6c10000001d70ccc6c100000018ad2554c100000018ad2554c100000013e97de2c10000000fe174d6010000000f763f28410000000c2006208100000004e2e9278100000002851a7c010000000ad68c6c8100000007d0ed8c8100000001e05da201000000003e5ecc0100000023724fce0100000020dd6ad6c10000001c38f2cac10000001c38f2cac100000017947abec100000017947abec100000012f002b2c10000000f07290c010000000e9bf35e410000000b64e9bc810000000446fc298100000002085ce4010000000a1b70088100000007542ff4810000000163a00a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,7],⟨[0,1,2],[3,5]⟩⟩,[(5591,.gap 7 9),(27875,.nested 8 9),(32348,.nested 9 10),(34186,.late 3 11)],0x1000000249401ab41000000228685c18100000021a94ee2410000001cefde2f410000001cefde2f4100000018366d7c4100000018366d7c41000000137cfcc9410000000f8aecbc810000000f74ee3e410000000c22d3e68100000004894a0a0100000002611c9e010000000b8520ce81000000089c1e2681000000021243120100000000692bd4010000001f66ddd4410000001ae2030b410000001ae2030b41000000165d284241000000165d28424100000011d84d79410000000e1ad356810000000e04d4d8410000000ae7506a8100000003825c7801000000018ec4f6010000000a499d528100000007c9c67e81000000013feb6a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,15],⟨[0,1,2],[3,5]⟩⟩,[(6839,.gap 7 9),(27600,.nested 8 9),(31929,.nested 9 10),(33633,.late 3 11)],0x100000022bed8622100000020b9dc8ec10000001efc98ef210000001c6ad925210000001aa219a7a100000017c439f36100000017c439f361000000131d9ac1a10000000f3c64abe10000000e6a697bc10000000b4cddbb01000000046454106100000001fc21c9810000000be9473c0100000008791cf801000000024a568a01000000006180f0010000001a83547521000000160d75bb61000000160d75bb6100000011979701a10000000de72163e10000000d152633c10000000a285aeb01000000037091b86100000001391fe9810000000ac4c46c0100000007b61b1801000000018754aa01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,23],⟨[0,1,2],[3,5]⟩⟩,[(6846,.gap 7 9),(27636,.nested 8 9),(31934,.nested 9 10),(33583,.late 3 11)],0x10000002212f38fc1000000200ebc7d210000001e522252c10000001a1f1ca2810000001c5a22e2c100000017b4e8bf4100000015ec16f241000000130fae9bc10000000f301f7f410000000e5d7cc4810000000b41cb4201000000045a552a4100000001f3bc21010000000be3368001000000087564d201000000024471c001000000005e5b46010000001a825a84c1000000160c4e044100000011964183c10000000de5e00a410000000d133d4f810000000a26b97001000000036e70fb4100000001370595010000000ac824ae0100000007b8ae46010000000187bb3401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,31],⟨[0,1,2],[3,5]⟩⟩,[(6787,.gap 7 9),(27327,.nested 8 9),(31928,.nested 9 10),(33957,.late 3 11)],0x1000000225b50f3c100000020515a2ae10000001e8fcc74c10000001a9e384ec10000001b106743c1000000182940aec1000000166084dac100000013795e45c10000000f8cf118010000000ebc4412c10000000b92045e0100000004a641cf81000000022fb007810000000c07973e81000000088ac7ac81000000026c8e4e01000000007419ae01000000161ecd1fc100000011a8f78dc10000000df69737010000000d2a13de410000000a39e100810000000384019c81000000014ba658010000000aab4a348100000007a294508100000001845af201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,47],⟨[0,1,2],[3,5]⟩⟩,[(11934,.vote 8 10),(8013,.nested 8 9),(19845,.nested 9 10),(16793,.late 3 8),(6777,.late 3 9),(36638,.late 3 11)],0x10000003d3b316351000000399db761510000003680a0d3510000002fd01041210000002f96c202c100000028dc3172c100000029be1b9da100000022af922a810000001c26d1118100000017f34b34c100000012c48d35c100000010e415f1410000000962469ae100000012c488a1e10000000b42b94b81000000096242070100000003c0e736010000001af4772a41000000158c68ed8100000010e41b6f810000000cb09592c100000009624b2ec10000000962469ae100000003c0eadf810000000962469ae100000003c0eadf8100000003c0e73601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,63],⟨[0,1,2],[3,5]⟩⟩,[(11340,.vote 8 10),(9296,.nested 8 9),(20673,.nested 9 10),(16546,.late 3 8),(4926,.late 3 9),(37219,.late 3 11)],0x10000003bbf050e110000003838dc87f1000000352fdb55110000002ea0b19c110000002ea0b19c11000000281187e311000000281187e31100000022163b8ed10000001bbcb55f410000001784e7da31000000127dcb806100000010a4663b41000000093edee261000000127dd93c010000000b184f2401000000093eec9e0100000003b2c50c01000000152494a6b100000010a4663b410000000c6ca37821000000093edee261000000093edee26100000003b2ba0f81000000093eec9e0100000003b2c50c0100000003b2c50c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,127],⟨[0,1,2],[3,5]⟩⟩,[(21895,.vote 8 9),(14759,.vote 9 10),(11017,.nested 9 10),(13771,.late 3 8),(13771,.late 3 9),(24788,.late 3 11)],0x1000000367b5c4ac10000003356faad0100000030a22fecc10000002ac9038ec10000002ac9038ec100000024efd730c100000024efd730c10000001f16aad2c10000001a29e408c100000016784ef1410000001277ed1f010000000f63eebde1000000093bf68f810000000dd9ec590100000007b1f5150100000007b1f515010000000313fba2010000000f63f351c1000000093bfa390100000007b1f9a8e10000000313ff4b8100000007b1f515010000000313fba2010000000313fba201000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,191],⟨[0,1,2],[3,5]⟩⟩,[(7512,.vote 7 8),(26665,.vote 8 9),(17080,.vote 9 10),(10832,.nested 8 9),(24371,.late 3 10),(13540,.late 3 11)],0x10000002b125a950100000028cb9c936100000026d5b62001000000229911ab01000000229911ab010000001e5c6d36010000001e5c6d36010000001a1fc8c10100000016309e48010000001617a43d01000000122879c4010000000a979ece0100000009143ce2010000000aed7858010000000790e99c01000000048a25c4010000000306c3d8010000000b7ff6c90100000009142e3c010000000306b532010000000306c3d801000000000000000,0xd00,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,255],⟨[0,1,2],[3,5]⟩⟩,[(9337,.vote 7 8),(27875,.vote 8 9),(17774,.vote 9 10),(10003,.nested 8 9),(22507,.late 3 10),(12504,.late 3 11)],0x10000002894da8241000000267ab02c2100000024ab2e494100000020c182104100000020c18210410000001cd7d5d7410000001cd7d5d74100000018ee299e41000000154c096f81000000146704e54100000010c4e4b68100000009c832380100000008627430010000000a5c0f9cc100000006fcb1942100000004313a180100000002cb7c1001000000086270868100000002cb7c100100000002cb786681000000000000000,0xe00,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,383],⟨[0,1,2],[3,5]⟩⟩,[(46857,.vote 7 8),(14661,.vote 9 10),(66,.both 7 8),(71,.late 3 10),(38345,.late 3 11)],0x10000002f2e58cde10000002cdfd797e10000002ae3419de100000026982a6de100000026982a6de1000000224d133de1000000224d133de10000001e021f958100000019b7c108b100000015a5149c81000000115c045a210000000d3b0b2aa10000000d30e88681000000156a5a38c10000000cd7adc441000000089a3a0c8100000008921e5601000000000a255e910000000004100a0100000000040ddb41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,3],⟨[0,1,2],[5]⟩⟩,[(7726,.nested 9 11),(41730,.nested 10 11),(50544,.late 5 12)],0x10000003ee28043010000003f27f495010000003ae39de90100000033dbcdf50100000033dbcdf5010000002cd3fe01010000002cd3fe010100000025cc2e0d010000001ec45e19010000001ec45e190100000017bc8e250100000017bc8e250100000010b4be3101000000180c4abe010000001218c86e810000001218c86e810000000c25461f0100000002a51e4901000000003e4180010000003d4dd68301000000396e14e901000000328565b501000000328565b5010000002b9cb681010000002b9cb6810100000024b4074d010000001dcb5819010000001dcb58190100000016e2a8e50100000016e2a8e5010000000ff9f9b1010000001751863e01000000117d24ae81000000117d24ae810000000ba8c31f0100000002289b4901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,5],⟨[0,1,2],[3]⟩⟩,[(6809,.nested 9 11),(42593,.nested 10 11),(50598,.late 3 12)],0x10000003efded4e010000003eb6debcc10000003ab7a83f8100000033aeafaa0100000033aeafaa010000002ca5b714810000002ca5b71481000000259cbe7f010000001e93c5e9810000001e93c5e981000000178acd5401000000178acd54010000001081d4be81000000189a48d7010000001284d283410000001284d283410000000c6f5c2f81000000026fe3938100000000446f88010000003cfa09c8c1000000391d0b0f8100000032364a3e0100000032364a3e010000002b4f896c810000002b4f896c810000002468c89b010000001d8207c9810000001d8207c981000000169b46f801000000169b46f8010000000fb486268100000017ccfa3f0100000011d9bbaf4100000011d9bbaf410000000be67d1f8100000001e7048381000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,7],⟨[0,1,2],[3,5]⟩⟩,[(5302,.nested 9 11),(44072,.nested 10 11),(50627,.late 3 12)],0x10000003e9eb9f7810000003b9485c1610000003a576d3d01000000334dd38581000000334dd385810000002c4439ce010000002c4439ce01000000253aa016810000001e31065f010000001e31065f0100000017276ca78100000017276ca781000000101dd2f0010000001977a45201000000132ba7dd01000000132ba7dd010000000cdfab6801000000020a9f81010000000047b27e0100000038a93e490100000031c37dd08100000031c37dd0810000002addbd58010000002addbd580100000023f7fcdf810000001d123c67010000001d123c6701000000162c7bee81000000162c7bee810000000f46bb760100000018a08cd801000000127869a201000000127869a2010000000c50466c01000000017b3a8501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,15],⟨[0,1,2],[3,5]⟩⟩,[(6344,.wait 9 10 9),(45849,.nested 10 11),(47807,.late 3 12)],0x100000039f2c4a9410000003713e950a1000000349affbc4100000030f87ad8410000002e689acac10000002a58c5e4810000002a58c5e48100000023b910f0c10000001d300f31010000001d0e026301000000167f53d641000000167f53d6410000000fce987b810000001818da1301000000122ea5f741000000122ea5f7410000000c4471db81000000026d21c601000000007009a4010000002e9045d241000000282895b081000000282895b08100000021c0e58ec10000001b6fe8a1010000001b4ddbd30100000014f732184100000014f73218410000000e7e7b8f8100000016c8bd270100000011168ddd4100000011168ddd410000000b645e9381000000018d0e7e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,23],⟨[0,1,2],[3,5]⟩⟩,[(6380,.wait 9 10 9),(45823,.nested 10 11),(47797,.late 3 12)],0x10000003918faf041000000363a46f16100000033c17f41410000002dc6235ca100000030f98468c10000002a5a484e8100000027cac7780100000023bb0c34410000001d32a448010000001d106603010000001682490b410000001682490b410000000fd1edce810000001813c25d01000000122b0ec6c1000000122b0ec6c10000000c425b308100000002713755010000000070f404010000002e8c4652c10000002825843a8100000021bec222410000001b6ed438010000001b4c95f30100000014f6f2fd4100000014f6f2fd410000000e7f11c28100000016c0e651010000001110acbcc10000001110acbcc10000000b60732881000000018f4f4d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,31],⟨[0,1,2],[3,5]⟩⟩,[(6384,.wait 9 10 9),(45862,.nested 10 11),(47754,.late 3 12)],0x10000003898daa70100000035bacfdd41000000334299e9010000002db5ad32410000002e59b11c810000002a4b78330100000027bb688a0100000023ad2fa0810000001d25bee6010000001d037b2201000000167654718100000016765471810000000fc6e9fd01000000180acde20100000012232b1f8100000012232b1f810000000c3b885d010000000268151401000000006c42d801000000282e29fb0100000021c602d4810000001b74b386010000001b526fc20100000014fb6a7d8100000014fb6a7d810000000e8221750100000016c6055a01000000111484038100000011148403810000000b6302ad01000000018f8f6401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,47],⟨[0,1,2],[3,5]⟩⟩,[(7650,.wait 9 10 9),(44937,.nested 10 11),(47413,.late 3 12)],0x100000038522a5dc100000035795d6ee10000003305ab2ec10000002deebdaee10000002d4e08a18100000028018972810000002a845da80100000023f6745e410000001d83ea99810000001d5adb520100000016e179ac0100000016e179ac01000000103f08be810000001759d9970100000011a6ce934100000011a6ce93410000000bf3c38f8100000002fa26e381000000008dad880100000027bffa00010000002178e77a410000001b4d3479810000001b2425320100000014f19a500100000014f19a50010000000e9600268100000015b0d0ff0100000010449cbf4100000010449cbf410000000ad8687f8100000001decbd381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,63],⟨[0,1,2],[3,5]⟩⟩,[(7655,.wait 9 10 9),(44973,.nested 10 11),(47372,.late 3 12)],0x100000037d509724100000034fcddd9c10000003289b68e410000002d3e63aa410000002d3e63aa4100000027f310c64100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,127],⟨[0,1,2],[3,5]⟩⟩,[(41748,.nested 10 11),(11470,.late 3 10),(46783,.late 3 12)],0x100000042507eaa810000003ed111b2a10000003bcddcf381000000354b3b3c81000000354b3b3c810000002ec89985810000002ec89985810000002845f7ce81000000235179eb8100000020fc442d810000001ba43d55810000001ba43d558100000013f700bf810000001ab46a1201000000144f564601000000144f5646010000000dea427a01000000049c87938100000001201ae2010000001f050e280100000017e7df030100000017e7df030100000010caafde010000001754196c01000000117f131101000000117f1311010000000baa0cb6010000000290519401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,191],⟨[0,1,2],[3,5]⟩⟩,[(19329,.vote 10 11),(26890,.late 3 10),(26890,.late 3 11),(26890,.late 3 12)],0x10000005b3fa0cee100000056679fa1a1000000523ba414e10000004937a75ae10000004937a75ae10000004033aaa0e10000004033aaa0e1000000372fade6e10000002dd444b1810000002ed33901010000002610d5bc010000002610d5bc010000001e0d4a6c010000001e0d4a6c01000000180aa1f001000000180aa1f0010000001207f974010000000f06a536010000000602a87c010000001a0b84c4010000001408dc48010000000f06a536010000000903fcba010000000602a87c010000000602a87c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,255],⟨[0,1,2],[3,5]⟩⟩,[(17267,.vote 10 11),(27578,.late 3 10),(27578,.late 3 11),(27578,.late 3 12)],0x10000005d954d11d1000000589d91ee9100000054564327d10000004b17393dd10000004b17393dd100000041d82f53d100000041d82f53d100000038992569d10000002f00726581000000300935f00100000026ca2c0601000000270a29dc010000001ea222ab810000001e9889650100000018681c9a0100000018781c0f81000000124e1573810000000f69108601000000062a069c01000000148c1608010000000f69108601000000093f09ea01000000062a069c01000000062a069c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,383],⟨[0,1,2],[3,5]⟩⟩,[(16868,.vote 10 11),(305,.wait 7 8 7),(27609,.late 3 10),(27609,.late 3 11),(27609,.late 3 12)],0x10000005dac9b6b3100000058b3725211000000546ae85a310000004b293549310000004b2935493100000041e782383100000041e782383100000038a6a0b1110000002f10535821000000303a029d010000002701096f0100000026d6d857010000001e98fe95010000001e91937341000000185bbe1901000000186d76df6100000012416529010000000f6d7fc701000000062bccb60100000014a84507610000000f6d7fc7010000000954c9eac1000000062bccb601000000062bccb601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,511],⟨[0,1,2],[3,5]⟩⟩,[(14437,.vote 10 11),(28521,.late 3 10),(28521,.late 3 11),(28521,.late 3 12)],0x1000000607357e3010000005b502077e100000056e35dc2010000004d5363a1010000004d5363a10100000043c369800100000043c36980010000003a336f5f010000003051dbd681000000316f74c0c100000027df7a9fc100000027df7a9fc10000001f1b8001810000001f1b80018100000018bb83eb8100000018bb83eb81000000125b87d5810000000feff63701000000065ffc16010000000feff63701000000065ffc1601000000065ffc1601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,639],⟨[0,1,2],[3,5]⟩⟩,[(2987,.vote 10 11),(48507,.late 3 11),(48507,.late 3 12)],0x10000006d6c4de70100000067991220c10000006294b6250100000057bd1e630100000057bd1e63010000004ce586a1010000004ce586a101000000420deedf010000003736571d010000003a535989810000002f7bc1c7810000002f7bc1c78100000024796f4d010000002c5ebf5b0100000024cee4be0100000024cee4be010000001b9b2b8e81000000104363a3010000000ad797c20100000015af2f8401000000104363a301000000104363a3010000000ad797c201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,767],⟨[0,1,2],[3,5]⟩⟩,[(3498,.height 11),(50000,.late 3 11),(46502,.late 3 12)],0x100000073d299fa210000006e073cf3e100000068a5941a210000005d788e3a210000005d788e3a21000000524b885a21000000524b885a21000000471e827a210000003c11ff94010000003b9aca0001000000306dc42001000000312c8040010000002540be4001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,895],⟨[0,1,2],[3,5]⟩⟩,[(4341,.height 11),(50000,.late 3 11),(45659,.late 3 12)],0x10000007404249b610000006e45bcd64100000068d71ebb610000005daa18db610000005daa18db61000000527d12fb61000000527d12fb6100000047500d1b610000003c11ff94010000003c59862001000000312c804001000000306dc420010000002540be4001000000312c804001000000271d9490010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(6291,.height 11),(50000,.late 3 11),(43709,.late 3 12)],0x10000007476dee8610000006ed67080810000006949d908610000005e1cd328610000005e1cd3286100000052efcd486100000052efcd486100000047c2c768610000003cab4476d10000003c59862001000000312c804001000000312c8040010000002540be4001000000324a9a7001000000271d949001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,1535],⟨[0,1,2],[3,5]⟩⟩,[(56131,.vote 9 10),(167,.wait 9 10 9),(43702,.late 3 12)],0x10000003a893a3f2100000037e97850e100000035a6e73d2100000030c4943b2100000030c4943b210000002be24139210000002be241392100000026ffee3721000000221e0df0410000002222625a210000001d408213410000001d408213410000001862f636410000001858827601000000137af69901000000137af699010000000e9d6abc0100000009d98d848100000009c4a60401000000000a73c041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,511,2047],⟨[0,1,2],[3,5]⟩⟩,[(11297,.height 7),(4594,.height 11),(42054,.late 3 12),(42054,.late 5 12)],0x100000073d13432c100000073d13432c10000006b2aa29a010000005ffda40d010000005ffda40d0100000054d0a5800100000054d0a5800100000049a3a6f3010000003f1bef7ea10000003b7ab51c010000003190ec4201000000348314390100000027a723680100000034b8f2818100000027a72368010000002a2d8ece010000001dbd5a8e010000001dbd5a8e0100000013d391b401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,639],⟨[0,1,2],[3,5]⟩⟩,[(2456,.nested 8 9),(1228,.successor 9),(32719,.late 3 8),(29649,.late 3 9),(33947,.late 3 11)],0x10000005c8cc03d0100000056c44311e100000051c9281c0100000047058ffb0100000047058ffb010000003c41f7da010000003c41f7da01000000317e5fb9010000002839143f010000001f47733a010000001860a76c010000001860a76c010000000af84b570100000020e8e2050100000012487d910100000012487d91010000000750323a0100000012487d91010000000750323a010000000750323a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,767],⟨[0,1,2],[3,5]⟩⟩,[(1038,.nested 8 9),(519,.successor 9),(48313,.late 3 9),(50130,.late 3 11)],0x1000000634723a2810000005d5df0a9610000005846a991810000004d462f80810000004d462f80810000004245b56f810000004245b56f8100000037453b5e810000002c5b0735010000002fe0b5490100000024f6811f81000000162d87440100000010a225730100000024f6811f810000001bb8dfed4100000010a22573010000000b16c3a2010000000b16bc4f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,895],⟨[0,1,2],[3,5]⟩⟩,[(50000,.late 3 8),(50000,.late 3 11)],0x10000005efeb1f00100000058fd90140100000053d1ac100100000048a4a6300100000048a4a630010000003d77a050010000003d77a05001000000324a9a70010000002cb41780010000001bf08eb001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127,1023],⟨[0,1,2],[3,5]⟩⟩,[(873,.height 7),(49564,.late 3 11),(49564,.late 5 11)],0x10000006c8a35a4010000006c8a35a401000000645705af810000005929f87c810000005929f87c810000004dfceb49810000004dfceb498100000042cfde168100000037af4de90100000037645fc8010000002c504ca0010000002c8ebdbb81000000213c3978010000002c8ebdbb81000000213c397801000000216e2d8e010000001628265001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,191],⟨[0,1,2],[3,5]⟩⟩,[(57436,.vote 6 7),(12531,.late 3 9),(24199,.late 3 10),(5834,.slope 8 9)],0x100000022e441b70100000020afab03410000001ec96729010000001aae8c9b010000001aae8c9b010000001693b20d010000001693b20d010000001278d77f010000000c98a8b2010000000b1b6d7b0100000008a1daa801000000062847d501000000041ada8e01000000062847d501000000041ada8e01000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,255],⟨[0,1,2],[3,5]⟩⟩,[(70330,.vote 6 7),(428,.late 3 9),(23248,.late 3 10),(5994,.slope 8 9)],0x100000015e6674201000000147a78cf810000001341070e01000000109ba6da01000000109ba6da010000000df646a6010000000df646a6010000000b50e672010000000606260a010000000606260a010000000360c5d60100000005c8ec360100000003db482401000000016f784401000000000000000,0x2000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,383],⟨[0,1,2],[3,5]⟩⟩,[(55461,.vote 7 8),(73,.gap 7 8),(44466,.late 3 10)],0x100000031ab8f1b010000002f000eca410000002cb360650100000027bb31af0100000027bb31af0100000022c302f90100000022c302f9010000001dcad4430100000018d4bc380100000013da76d7010000000ee45ecc0100000009f8b8180100000009f05d6c0100000000042d5601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,3],⟨[0,1,2],[5]⟩⟩,[(49424,.nested 9 10),(50576,.late 5 11)],0x10000003c84fd16010000003ccb6484010000003885e8e001000000317d692401000000317d6924010000002a74e968010000002a74e96801000000236c69ac010000001c63e9f0010000001c63e9f001000000155b6a3401000000155b6a34010000000e52ea78010000000041eb00010000003b1a709601000000373c51e0010000003054c7a4010000003054c7a401000000296d3d6801000000296d3d68010000002285b32c010000001b9e28f0010000001b9e28f00100000014b69eb40100000014b69eb4010000000dcf147801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,5],⟨[0,1,2],[3]⟩⟩,[(49057,.nested 9 10),(50943,.late 3 11)],0x10000003d418462410000003cf038cb2100000038eee8c20100000031de89084100000031de8908410000002ace294e810000002ace294e8100000023bdc994c10000001cad69db010000001cad69db01000000159d0a2141000000159d0a21410000000e8caa6781000000006beaf4010000003a9eac8d2100000036d351fe010000002ff8e7be410000002ff8e7be41000000291e7d7e81000000291e7d7e810000002244133ec10000001b69a8ff010000001b69a8ff01000000148f3ebf41000000148f3ebf410000000db4d47f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,7],⟨[0,1,2],[3,5]⟩⟩,[(48485,.nested 9 10),(51515,.late 3 11)],0x10000003df99fbb410000003ae1c5302100000039928f4a010000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,15],⟨[0,1,2],[3,5]⟩⟩,[(48536,.nested 9 10),(51464,.late 3 11)],0x10000003c1a555e0100000039034383010000003659efc60100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c148010000001d15c1480100000015fa339e0100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001b1f2168010000001457590e010000001457590e010000000d8f90b401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,23],⟨[0,1,2],[3,5]⟩⟩,[(48562,.nested 9 10),(51438,.late 3 11)],0x10000003b2a27c58100000038137c3a41000000356a809b810000002efd2d9ac1000000326188cc810000002b4689f501000000288fda9a01000000242b8b1d810000001d108c46010000001d108c460100000015f58d6e8100000015f58d6e810000000eda8e970100000000a490e8010000002f7cfcb88100000028b446550100000021eb8ff1810000001b22d98e010000001b22d98e01000000145a232a81000000145a232a810000000d916cc701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,31],⟨[0,1,2],[3,5]⟩⟩,[(48613,.nested 9 10),(51387,.late 3 11)],0x10000003aa51bb681000000378f38db6100000034e6ea15810000002eeec4f1e10000002f9c9f79c10000002b3a22e8810000002882b8c90100000024203c37c10000001d065587010000001d0655870100000015ec6ed64100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c10000001b2a253b010000001b2a253b01000000145f9bec41000000145f9bec410000000d95129d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,47],⟨[0,1,2],[3,5]⟩⟩,[(47268,.nested 9 10),(52732,.late 3 11)],0x10000003bfbc4a90100000038d1352681000000361717f501000000306ac44d810000002fc1b9280100000029dd0c74010000002c81390a01000000254a760b010000001e13b30c010000001e13b30c0100000016dcf00d0100000016dcf00d010000000fa62d0e010000000138a71001000000279e9cca0100000021042d53010000001a69bddc010000001a69bddc0100000013cf4e650100000013cf4e65010000000d34deee01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,63],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 9 10),(52688,.late 3 11)],0x10000003b7bf76001000000385215020100000035988cf0010000002fb52280010000002fb522800100000029d1b8100100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,127],⟨[0,1,2],[3,5]⟩⟩,[(47510,.nested 9 10),(52490,.late 3 11)],0x10000003972e5d201000000364c0e984100000033952594010000002db76556010000002db765560100000027d9a5180100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,191],⟨[0,1,2],[3,5]⟩⟩,[(22031,.vote 9 10),(38984,.late 3 10),(38984,.late 3 11)],0x100000055c46637510000005115ed91510000004d0db78751000000445708d751000000445708d7510000003ba05a27510000003ba05a275100000032e9ab77510000002ac5906101000000297bc4474100000021f83b5a010000002230db3381000000197a2c838100000008b6aeb001000000116d5d60010000000d1206080100000008b6aeb001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,255],⟨[0,1,2],[3,5]⟩⟩,[(86301,.late 3 10),(13699,.late 3 11)],0x100000067a511d20100000061a3eff6010000005c780bf201000000514b061201000000514b061201000000461e003201000000461e0032010000003af0fa52010000002fc3f472010000002fc3f472010000002496ee92010000002496ee92010000001969e8b201000000030fdcf2010000001cef463501000000134a2ece01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,383],⟨[0,1,2],[3,5]⟩⟩,[(15575,.vote 9 10),(42213,.late 3 10),(42213,.late 3 11)],0x10000005bf21c236100000056e05ee1a10000005282a9a561000000491337276100000049133727610000003fa3c4a9610000003fa3c4a9610000003634522b610000002ca60e3d010000002d11eb468100000023a278c88100000022eeb30e010000001a33064a81000000096f727e010000000e272bbd01000000096f727e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,511],⟨[0,1,2],[3,5]⟩⟩,[(10769,.vote 9 10),(44615,.late 3 10),(44615,.late 3 11)],0x1000000608a9e23810000005b2f08dc410000005691ba19810000004c98d60f810000004c98d60f81000000429ff20581000000429ff2058100000038a70dfb810000002eae29f1810000002eae29f18100000024b545e78100000024b545e7810000001abc61dd8100000009f8e40a0100000009f8e40a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,191],⟨[0,1,2],[3,5]⟩⟩,[(28827,.nested 6 7),(14414,.successor 7),(3155,.late 3 7),(53603,.late 3 9)],0x100000034279dea8100000030bf2bdc410000002dcfc1e8810000002777e5e6810000002777e5e681000000212009e481000000212009e4810000001d32c0fcc10000000d23ad130100000015e603772100000008c2699e0100000008c265f481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,255],⟨[0,1,2],[3,5]⟩⟩,[(43189,.vote 6 7),(6727,.nested 6 7),(25042,.late 3 9),(25042,.late 5 9)],0x10000002f8e7f46810000002f8e7f46810000002b7682d74100000025dd98ab4100000025dd98ab410000002044ae7f410000002044ae7f410000001adbe1d4810000000f49d27a0100000012abe590810000000b31d45801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,3],⟨[0,1,2],[5]⟩⟩,[(49731,.nested 7 8),(50269,.late 5 9)],0x10000002e2776bae10000002e64c1d4410000002a2a40db81000000232857864100000023285786410000001c266e31010000001c266e3101000000152484dbc10000000e229b8681000000001ec8dc010000002d9ceedce100000029af1d6b8100000022bc98844100000022bc9884410000001bca139d010000001bca139d0100000014d78eb5c10000000de509ce81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,5],⟨[0,1,2],[3]⟩⟩,[(49196,.nested 7 8),(50804,.late 3 9)],0x10000002ef9fec9010000002eacd333810000002aac5bbe01000000239ef79101000000239ef791010000001c919364010000001c9193640100000015842f37010000000e76cb0a01000000005c02b0010000002d0ec71b81000000293c50fe01000000225cee2901000000225cee29010000001b7d8b54010000001b7d8b5401000000149e287f010000000dbec5aa01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,7],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 7 8),(51406,.late 3 9)],0x10000002fa1ec49810000002c8bbeaa410000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,15],⟨[0,1,2],[3,5]⟩⟩,[(47323,.nested 7 8),(52677,.late 3 9)],0x10000002f41292b410000002c17721661000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,23],⟨[0,1,2],[3,5]⟩⟩,[(47374,.nested 7 8),(52626,.late 3 9)],0x10000002e508d19810000002b279eb4c1000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,31],⟨[0,1,2],[3,5]⟩⟩,[(33008,.vote 7 8),(20613,.nested 7 8),(46379,.late 3 9)],0x10000002b93e6a50100000028cafe8fe10000002664fcb401000000211d802c61000000216737f0410000001ccbbd87010000001ba4de77810000001709640e4100000011470a958100000005c257a4010000000b84b69b0100000008a388f44100000005c25b4d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,47],⟨[0,1,2],[3,5]⟩⟩,[(34670,.vote 7 8),(20102,.nested 7 8),(45229,.late 3 9)],0x10000002a4f59ed8100000027981f29a1000000254156d681000000204b4a644100000020036676010000001af5635f010000001c14f31801000000167728248100000010d95d3101000000059dc74a010000000b3b9d3a01000000086cb5eb81000000059dce9d01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,63],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 7 8),(54717,.late 3 9)],0x10000002f71db99810000002c28c8ffa100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,3],⟨[0,1,2],[5]⟩⟩,[(31428,.nested 7 8),(34030,.nested 8 9),(34542,.late 5 10)],0x10000002331b61841000000235ddd4e81000000207502ef010000001ba55afa810000001ba55afa8100000016d5b3060100000016d5b3060100000012060b11810000000e172d800100000002b648d10100000009027fde01000000001d4c000100000022909418410000001fe286ef010000001b2184fa810000001b2184fa8100000016608306010000001660830601000000119f8111810000000dbf498001000000027bb0d10100000008c7e7de01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,127,5],⟨[0,1,2],[3]⟩⟩,[(33434,.nested 7 8),(32723,.nested 8 9),(33843,.late 3 10)],0x10000002226cae84100000021f2afeca10000001f4896f9810000001a9647d6410000001a9647d64100000015e3f8b30100000015e3f8b3010000001131a98fc10000000d6e7de801000000022b98aa8100000009d78f530100000000401640010000002092358ca10000001e0827b9810000001975e3b6410000001975e3b64100000014e39fb30100000014e39fb30100000010515bafc10000000cae3b280100000001ab6c2a81000000095762d301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,7],⟨[0,1,2],[3,5]⟩⟩,[(42015,.nested 7 9),(6631,.nested 8 9),(51354,.late 3 10)],0x10000003208a81d010000002ef3471d410000002da759ab81000000268e284101000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de650100000023d4de65010000001d0926f6810000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,15],⟨[0,1,2],[3,5]⟩⟩,[(33622,.nested 7 8),(32304,.nested 8 9),(34074,.late 3 10)],0x10000002135001a810000001f293ceac10000001d6622ac810000001acb586e8100000018fd3ba68100000016156c9c8100000016156c9c81000000115f80ca810000000d9a10b101000000024d419c010000000a2f64ad01000000006547bc01000000190395a08100000014804dac8100000014804dac810000000ffd05b8810000000c6a397d010000000182b224010000000964d53501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,23],⟨[0,1,2],[3,5]⟩⟩,[(32209,.nested 7 8),(32152,.nested 8 9),(35639,.late 3 10)],0x100000022ae04d3c1000000208a3346210000001eb260fec10000001a43c120c10000001c82ad4dc100000017a11166c100000015d52142c100000012bf757fc10000000ec43a09810000000334415a010000000a8ed29b8100000000c7871a0100000019244760c100000014a66f06c1000000102896acc10000000c911ec38100000001c8ad2e0100000008ffc46781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,31],⟨[0,1,2],[3,5]⟩⟩,[(32233,.nested 7 8),(32190,.nested 8 9),(35577,.late 3 10)],0x100000022505ed401000000202d813fa10000001e568119010000001a3643c2410000001aa96295810000001795c2810100000015c947340100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,47],⟨[0,1,2],[3,5]⟩⟩,[(32224,.nested 7 8),(32212,.nested 8 9),(35564,.late 3 10)],0x100000022016e16810000001fdec3aa010000001e07ef92810000001a34d7610100000019c1a4698100000015c825e5810000001794f1c38100000012b50d50810000000ebba4c581000000032ee40f810000000a8072300100000000bfcd900100000014b28eaa01000000103290ff010000000c990f3c0100000001cc1c16010000000900d71001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,63],⟨[0,1,2],[3,5]⟩⟩,[(32258,.nested 7 8),(32258,.nested 8 9),(35484,.late 3 10)],0x1000000219e2dc3410000001f7cbe24c10000001da6f92f4100000019afc49b4100000019afc49b4100000015b890074100000015b890074100000012a8159cc10000000eb0e108c100000003278f3ac10000000a7475570100000000b897dc01000000103916eb010000000c9e2e450100000001cd7453010000000903459f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,127],⟨[0,1,2],[3,5]⟩⟩,[(26526,.vote 7 8),(17684,.vote 8 9),(10724,.nested 8 9),(15916,.late 3 8),(2510,.late 3 9),(26640,.late 3 10)],0x10000002e3a3fdf010000002b858685410000002930e6a10100000024278d630100000024278d63010000001f1e3425010000001f1e3425010000001a14dae701000000155835e4010000000aac1af20100000008e4cd5401000000038eb888010000000aac0c4c01000000038ea9e201000000038eb88801000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,3],⟨[0,1,2],[5]⟩⟩,[(2335,.vote 8 10),(7680,.nested 8 10),(40754,.nested 9 10),(49231,.late 5 11)],0x1000000366347116100000036a32b5501000000327d1605810000002ba2261b010000002ba2261b0100000024c736308100000024c73630810000001dec4646010000001711565b8100000010366671010000001186710d810000000bbe29a3010000000280869c01000000002d9ace010000003551a63d6100000031824298810000002abe2015010000002abe20150100000023f9fd918100000023f9fd91810000001d35db0e010000001671b88a810000000fad96070100000011146e0a810000000b62f407010000000225510001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,5],⟨[0,1,2],[3]⟩⟩,[(6626,.nested 8 10),(42928,.nested 9 10),(50446,.late 3 11)],0x100000037a8cf500100000037664383c10000003367f9db810000002c62443c010000002c62443c01000000255c8e9c81000000255c8e9c810000001e56d8fd010000001751235d81000000104b6dbe01000000127d46c0010000000c6487f8010000000240027f0100000000330a680100000036340513c1000000324f409f810000002b631034010000002b631034010000002476dfc8810000002476dfc8810000001d8aaf5d01000000169e7ef1810000000fb24e860100000011fdacbc010000000bfe73280100000001d9edaf01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,7],⟨[0,1,2],[3,5]⟩⟩,[(5668,.nested 8 10),(43399,.nested 9 10),(50933,.late 3 11)],0x1000000382e51c781000000351f6970a100000033dc11b4c10000002ccbe8e9810000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd810000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,15],⟨[0,1,2],[3,5]⟩⟩,[(7848,.wait 8 9 8),(44819,.nested 9 10),(47333,.late 3 11)],0x1000000335eacc68100000030871aa5a10000002e147787810000002a75afab8100000027f48b970100000023eae8624100000023eae862410000001d6021190100000016ea697ac1000000104a928681000000118e969fc10000000be457ce81000000030ae49e01000000008fda2c0100000027a66ccf810000002163929c410000002163929c410000001b20b8690100000014f2ede0c10000000e9b0402810000001026f531c10000000ac4a3768100000001eb304601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,23],⟨[0,1,2],[3,5]⟩⟩,[(7796,.wait 8 9 8),(44876,.nested 9 10),(47327,.late 3 11)],0x1000000327e79ae010000002fa6ff29610000002d347061010000002749e9df810000002a6c5be60100000023e1583001000000215f635e010000001d56547a0100000016e03cb58100000010404d0e01000000119027a0010000000be42f860100000003006dbf01000000008c3f520100000027af1f4c01000000216a3b3f010000001b2557320100000014f55f16810000000e9b8f180100000010318953010000000acbb0e20100000001e7ef1b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,31],⟨[0,1,2],[3,5]⟩⟩,[(14291,.vote 9 10),(19046,.nested 9 10),(23808,.late 3 9),(42855,.late 3 11)],0x100000045d413d9a100000041d3610a010000003e60d574a100000036f97cf1a100000036d7c6f1510000002fecc2d0d10000002faeb28d0100000028c3ae6c8100000021598096010000001a57b79a0100000014eec95d810000000fb319c5410000000d4dd54f8100000005525ca6010000001c618b3f81000000170f40e90100000011bcf692810000000d4db9d84100000007fb6a0381000000055246ad0100000005524e0001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,47],⟨[0,1,2],[3,5]⟩⟩,[(13699,.vote 9 10),(19178,.nested 9 10),(23973,.late 3 9),(43151,.late 3 11)],0x1000000463bf7b44100000042342ed4c10000003ebb88d841000000372dece7b1000000375816c3010000002fd7a7e70100000030138721d100000028e0650281000000216d075d810000001a68b6300100000014ec4c28810000000fb13a08c10000000d655d7b01000000055bbefe010000001c93e5df8100000017382a8b0100000011dc6f36810000000d655453410000000809938081000000055bb7ab01000000055bbefe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,63],⟨[0,1,2],[3,5]⟩⟩,[(12964,.vote 9 10),(19341,.nested 9 10),(24177,.late 3 9),(43518,.late 3 11)],0x100000046bc8b5a8100000042abfb8fe10000003f2bc65d81000000379b016081000000379b016081000000300a3c6381000000300a3c63810000002903cdd4410000002185166c410000001a7dad024100000014e91fc7c10000000faed935610000000d828c2f0100000005676b4601000000176ab737810000001203516fc10000000d827e7361000000081b106e41000000056760498100000005676b4601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,127],⟨[0,1,2],[3,5]⟩⟩,[(9163,.wait 8 9 8),(43414,.nested 9 10),(47423,.late 3 11)],0x100000030f018a4d10000002e17245c310000002ba35037d1000000265687cad1000000265687cad10000002109bf5dd10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,255],⟨[0,1,2],[3,5]⟩⟩,[(28640,.vote 8 9),(36119,.vote 9 10),(3857,.both 8 9),(6172,.nested 9 10),(25211,.late 3 11)],0x10000001f5fa9cda10000001ddc230a810000001c8e5eeca100000019bd140ba100000019bd140ba100000016ebc92aa100000016ebc92aa1000000141a7e49a100000011514fbf710000000f8b2334e10000000b9e814fd1000000096fd18da1000000061b43014100000004416b9a0100000002c6e066e100000000ecfa59a100000000ecebb3a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,383],⟨[0,1,2],[3,5]⟩⟩,[(31225,.vote 7 8),(34387,.late 3 10),(34387,.late 3 11)],0x10000004904944b0100000044e36e92c10000004154f0790100000039a54ca70100000039a54ca70100000031f5a8d50100000031f5a8d5010000002a460503010000002296613101000000199eccbc01000000199eccbc010000001337198d010000000b8775bb0100000007afa3d2010000000b8775bb0100000007afa3d201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,511],⟨[0,1,2],[3,5]⟩⟩,[(44849,.vote 7 8),(26776,.late 3 10),(27842,.late 3 11),(533,.slope 9 10)],0x100000039fd04b50100000036b577ad4100000033e26287010000002dc7c059010000002dc7c0590100000027ad1e2b0100000027ad1e2b0100000021927bfd010000001b77d9cf01000000143f5ceb010000001537181b810000000f1c75ed810000000927f34501000000061aa22e01000000061aa22e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,767],⟨[0,1,2],[3,5]⟩⟩,[(13091,.wait 8 9 8),(29750,.late 3 9),(57159,.late 3 11)],0x1000000594a4165a100000054125963c10000004f93c4dea100000045dd4857a100000045dd4857a10000003c26cbd0a10000003c26cbd0a100000032704f49a100000028dcf46e4100000022c8c42be10000001529b80901000000103cec5d010000001c4862dd110000000cc6aa0a0100000009d9a50d41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,383],⟨[0,1,2],[3,5]⟩⟩,[(13263,.nested 7 8),(6632,.successor 8),(28448,.late 3 8),(51658,.late 3 10)],0x10000004d32ce9081000000486378c2c1000000443ef4b2810000003b4b1ad4810000003b4b1ad481000000325740f681000000325740f6810000002963671881000000218c28b9c10000000f18ab780100000019291319a10000000a10688c010000000a10738881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,511],⟨[0,1,2],[3,5]⟩⟩,[(22277,.vote 7 8),(9203,.nested 7 8),(34260,.late 3 10),(34260,.late 5 10)],0x100000046fb7f566100000046fb7f56610000004161bef9e100000039b95f81e100000039b95f81e100000032110009e100000032110009e10000002a68a091e10000002302144c2100000014ea84d601000000198b5e5e810000000f50bef001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,3],⟨[0,1,2],[5]⟩⟩,[(49579,.nested 8 9),(50421,.late 5 10)],0x1000000355286bf210000003594549d810000003154640ac10000002a4f37bf810000002a4f37bf81000000234a0b7441000000234a0b74410000001c44df2901000000153fb2ddc10000000e3a86928100000000302dfc010000003461a0d321000000307b951cc1000000298e7fcf81000000298e7fcf8100000022a16a824100000022a16a82410000001bb455350100000014c73fe7c10000000dda2a9a81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,5],⟨[0,1,2],[3]⟩⟩,[(49114,.nested 8 9),(50886,.late 3 10)],0x10000003620051d0100000035d06a8fc100000031cf7356810000002ac04cb9010000002ac04cb90100000023b1261b8100000023b1261b810000001ca1ff7e010000001592d8e0810000000e83b24301000000006565080100000033d57167c100000030072cb281000000292ab89901000000292ab89901000000224e447f81000000224e447f810000001b71d0660100000014955c4c810000000db8e83301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,7],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 8 9),(51473,.late 3 10)],0x100000036d05bef8100000033b926aa21000000326acc03c10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,15],⟨[0,1,2],[3,5]⟩⟩,[(48613,.nested 8 9),(51387,.late 3 10)],0x100000034e6ea158100000031d1073a610000002f28b874810000002b3a22e8810000002882b8c90100000024203c37c100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,255,23],⟨[0,1,2],[3,5]⟩⟩,[(47247,.nested 8 9),(52753,.late 3 10)],0x100000035ad01c10100000032821f9ba10000002fc7bb3e0100000029397ccf610000002c86546981000000254f1e0f4100000022ab3e60c10000001e17e7b50100000016e0b15ac10000000fa97b0081000000013b0e4c01000000279a1b398100000021006c05410000001a66bcd10100000013cd0d9cc10000000d335e6881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,31],⟨[0,1,2],[3,5]⟩⟩,[(47323,.nested 8 9),(52677,.late 3 10)],0x10000003524430a4100000031fa8bf5610000002f41292b410000002925a576e100000029cee2f701000000253e44184100000022994e17c10000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,47],⟨[0,1,2],[3,5]⟩⟩,[(47368,.nested 8 9),(52632,.late 3 10)],0x100000034a50ef401000000317c08f3010000002ec33eac010000002919e5f50100000028707f4201000000228eaefa01000000253449c6010000001dffac180100000016cb0e6a010000000f9670bc01000000012d35600100000021160ef6010000001a780bf80100000013da08fa010000000d3c05fc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,63],⟨[0,1,2],[3,5]⟩⟩,[(47458,.nested 8 9),(52542,.late 3 10)],0x10000003417280c8100000030ef8433410000002e37eaf2810000002858add8810000002858add881000000227970be81000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,127],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 8 9),(54717,.late 3 10)],0x1000000358f52e08100000032464046a10000002f71db9981000000295464528100000029546452810000002336ed0b810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,3],⟨[0,1,2],[5]⟩⟩,[(38832,.nested 8 10),(10769,.nested 9 10),(50398,.late 5 11)],0x1000000387c29c44100000038bd4c9001000000347e2cbac10000002d79809c010000002d79809c010000002674d47d410000002674d47d410000001f70285e81000000186b7c3fc10000001166d02101000000035d77e3810000000b34b0c401000000002d9ace01000000376a88f0410000003383594dc10000002c957a96010000002c957a960100000025a79bde4100000025a79bde410000001eb9bd268100000017cbde6ec100000010ddffb70100000003024247810000000ad97b2801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,5],⟨[0,1,2],[3]⟩⟩,[(41784,.nested 8 10),(7374,.nested 9 10),(50842,.late 3 11)],0x1000000388297440100000038344afd4100000034339852810000002d256368010000002d2563680100000026172e7d8100000026172e7d810000001f08f9930100000017fac4a88100000010ec8fbe0100000002d025e9010000000c6d57d40100000000605bf80100000035f2232d4100000032219e7e810000002b439790010000002b43979001000000246590a181000000246590a1810000001d8789b30100000016a982c4810000000fcb7bd601000000020f6df9010000000bac9fe401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,7],⟨[0,1,2],[3,5]⟩⟩,[(41902,.nested 8 10),(6688,.nested 9 10),(51410,.late 3 11)],0x1000000393bba490100000036257cec4100000034d86b25810000002dbe061d010000002dbe061d0100000026a3a1148100000026a3a114810000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b010000002a98a55b0100000023ceee9e8100000023ceee9e810000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,15],⟨[0,1,2],[3,5]⟩⟩,[(33553,.nested 8 9),(32282,.nested 9 10),(34165,.late 3 11)],0x1000000260dd414c10000002400aacde1000000223c5c25c10000001f9ec1b0c10000001dd0f579c10000001ae663a6410000001ae663a641000000162e059bc10000001175a791410000000dad46e781000000025c9011010000000a3763cb81000000006bbf02010000001d8406a6c10000001901881d410000001901881d41000000147f0993c10000000ffc8b0a410000000c6a09e1810000000185120d01000000095fe5c781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,23],⟨[0,1,2],[3,5]⟩⟩,[(33603,.nested 8 9),(32277,.nested 9 10),(34119,.late 3 11)],0x10000002561abd0c10000002355378d21000000219184cbc10000001d4def4ce10000001f8f17ae410000001ad813b581000000190a59ce0100000016210fbcc1000000116a0bc4010000000da360b9810000000254a6eb810000000a364626810000000069666c010000001d8017924100000018fdc6cf81000000147b760cc10000000ff9254a010000000c672d75810000000181da13810000000963794e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,31],⟨[0,1,2],[3,5]⟩⟩,[(32308,.nested 8 9),(32159,.nested 9 10),(35533,.late 3 11)],0x1000000271d106be100000024fadffc01000000232474f4e10000001f058358010000001f7885c9a10000001c65ef35e10000001a99e56f6100000017874edba100000012a8ae81610000000eb123de210000000325b7bba10000000a88f8ce0100000000c10fd40100000019211310c100000014a2faa0810000001024e230410000000c8ddf770100000001c38328810000000906d92601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,47],⟨[0,1,2],[3,5]⟩⟩,[(32277,.nested 8 9),(32165,.nested 9 10),(35558,.late 3 11)],0x100000026da25af2100000024b792dee100000022e0d31d210000001f0dd885c10000001e9ad095e10000001aa17e03e10000001c6d9dc361000000178e3b51a100000012aed8dfe10000000eb65361e10000000329d496e10000000a88edd18100000000c2262601000000192420ed0100000014a5d18e410000001027822f810000000c900fc48100000001c5b71f810000000904a18581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,63],⟨[0,1,2],[3,5]⟩⟩,[(32273,.nested 8 9),(32187,.nested 9 10),(35540,.late 3 11)],0x100000026892ceca10000002466e0f12100000022905e30a10000001e978f74a10000001e978f74a10000001a9ec0b8a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,127],⟨[0,1,2],[3,5]⟩⟩,[(16967,.vote 9 10),(8911,.nested 9 10),(25450,.late 3 9),(14312,.late 3 10),(34361,.late 3 11)],0x10000004e2569cda100000049b20b748100000045dcbcbca10000003d940faba10000003d940faba1000000354b629aa1000000354b629aa10000002d02b589a100000024f9c4ffe10000001c715b67a10000001110d330810000000e38a6d60100000005b042bc0100000013e8fccbe10000000e38b491a100000005b04db88100000005b042bc01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,255],⟨[0,1,2],[3,5]⟩⟩,[(49937,.late 3 9),(25031,.late 3 10),(25031,.late 3 11)],0x10000006494f2f5010000005e93d508610000005967f468010000004e3af5db010000004e3af5db01000000430df74e01000000430df74e0100000037e0f8c1010000002cb3fa34010000002186fba7010000000dfcb6990100000014f22114010000000598490a0100000014f22114010000000598490a010000000b296b0601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,3],⟨[0,1,2],[5]⟩⟩,[(7590,.nested 9 11),(41860,.nested 10 11),(50550,.late 5 12)],0x10000003edb369c410000003f20d883810000003adc4ae90100000033d459ff8100000033d459ff810000002ccc6916010000002ccc69160100000025c4782c810000001ebc87430100000017b496598100000010aca5700100000012287271010000000c2ff20e01000000029cc39d01000000003ef148010000003d421648410000003962a33901000000327a2af381000000327a2af3810000002b91b2ae010000002b91b2ae0100000024a93a68810000001dc0c2230100000016d849dd810000000fefd19801000000118b173d010000000bb20f7e01000000021ee10d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,5],⟨[0,1,2],[3]⟩⟩,[(7024,.nested 9 11),(42373,.nested 10 11),(50603,.late 3 12)],0x10000003f0f7c8b410000003ec847fda10000003ac909b60100000033bff5a94100000033bff5a9410000002cb6e19c810000002cb6e19c8100000025adcd8fc10000001ea4b98301000000179ba576410000001092916981000000126ea63e410000000c60c4d581000000028069500100000000450204010000003d07bae3a1000000392afd9e0100000032446a934100000032446a93410000002b5dd788810000002b5dd788810000002477447dc10000001d90b1730100000016aa1e68410000000fc38b5d8100000011c22134410000000bd6c0cd8100000001f6654801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(5626,.nested 9 11),(43436,.nested 10 11),(50938,.late 3 12)],0x10000003f3da800810000003c2eabfcc10000003aeb3a270100000033daf5e48100000033daf5e4810000002ccab1a2010000002ccab1a20100000025ba6d5f810000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f5081000000318c8f50810000002ab1f74a010000002ab1f74a0100000023d75f43810000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(5685,.nested 9 11),(43375,.nested 10 11),(50940,.late 3 12)],0x10000003d6ee052810000003a5fdc700100000037bd789e8100000033dff04e8100000031222138810000002ccfa10f810000002ccfa10f8100000025bf51d0810000001eaf029181000000179eb35281000000108e641381000000133a919cc10000000cf5921881000000026dc59581000000006b93100100000031904776810000002ab5c1bf810000002ab5c1bf8100000023db3c08810000001d00b651810000001626309a810000000f4baae381000000122da1f4c10000000c1e6bf88100000001969f7581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,23],⟨[0,1,2],[3,5]⟩⟩,[(43667,.nested 10 11),(9717,.late 3 10),(46616,.late 3 12)],0x10000004240739c410000003ede89f4610000003bf4c06541000000350ce2d9210000003819b682c10000003095aea1810000002e25054d010000002911a6c041000000218d9edf010000001a0996fdc100000012858f1c8100000013f2d194c10000000d84cb2281000000037d7f5a0100000000a8be3e010000003479a02dc10000002d49f76b81000000261a4ea9410000001eeaa5e70100000017bafd24c1000000108b546281000000124cf5f9c10000000c334ea681000000022c02de01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(43706,.nested 10 11),(9722,.late 3 10),(46572,.late 3 12)],0x100000041c66371010000003e651340c10000003b7bcddf0100000034fd1e49c100000035996c5381000000308772d5010000002e163aae010000002904412f8100000021810f8a0100000019fddde481000000127aac3f0100000013eb2132810000000d7e159b01000000037448f40100000000a3fe6c010000002d537ab90100000026224849810000001ef115da0100000017bfe36a81000000108eb0fb0100000012512524810000000c3618c301000000022c4c1c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,47],⟨[0,1,2],[3,5]⟩⟩,[(43743,.nested 10 11),(9704,.late 3 10),(46552,.late 3 12)],0x1000000414dfe84c10000003ded43dcc10000003b047f44c100000034ef2552a10000003452b569010000002e09362901000000307af5cf8100000028f896bc41000000217637a90100000019f3d895c1000000127179828100000013e6f207c10000000d7a352c81000000036cbb5c0100000000a0bb76010000002d574c818100000026254b29410000001ef349d10100000017c14878c1000000108f47208100000012551d60c10000000c38be4081000000022b447001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(43783,.nested 10 11),(9710,.late 3 10),(46507,.late 3 12)],0x100000040d36bbc010000003d734a8ba10000003a8b0a21010000003442a886010000003442a886010000002dfa46eb010000002dfa46eb0100000028eb0e6141000000216983b50100000019e7f908c100000012666e5c8100000013df13dec10000000d73575c810000000363590401000000009bde5801000000262da5d5410000001efa0a550100000017c66ed4c10000001092d3548100000012596802c10000000c3b9aac81000000022b9c5401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(41651,.nested 10 11),(11570,.late 3 10),(46779,.late 3 12)],0x100000042d878d8c10000003f57921ce10000003c531801c100000035cdb72ac100000035cdb72ac10000002f485653c10000002f485653c100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(12275,.vote 10 11),(29242,.late 3 10),(29242,.late 3 11),(29242,.late 3 12)],0x1000000629b3e82010000005d56c78ec100000058cd6218010000004eff85ae010000004eff85ae010000004531a944010000004531a944010000003b63ccda010000003195f0700100000027c81406010000001f785e6b810000001887d99a010000001265e3338100000010571a060100000006893d9c0100000015c978080100000010571a060100000009cddc6a0100000006893d9c0100000006893d9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(206,.vote 10 11),(33265,.late 3 10),(33265,.late 3 11),(33265,.late 3 12)],0x10000006ea27d404100000068a4821421000000637b54d74100000058542c6e4100000058542c6e410000004d2d0405410000004d2d0405410000004205db9c4100000036deb333410000002bb78aca41000000217e506a010000001a0ee02401000000129f6fde01000000129698af01000000076f704601000000129698af01000000076f704601000000076f704601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,767],⟨[0,1,2],[3,5]⟩⟩,[(2024,.height 11),(50000,.late 3 11),(47976,.late 3 12)],0x1000000737be760010000006d99e21301000000684ee180010000005d21dba0010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(5267,.height 11),(50000,.late 3 11),(44733,.late 3 12)],0x1000000743aa380010000006e8a779821000000690d9da0010000005de097c0010000005de097c00100000052b391e00100000052b391e00100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,1535],⟨[0,1,2],[3,5]⟩⟩,[(9680,.height 11),(50000,.late 3 10),(40320,.late 3 12)],0x10000006fc23ac0010000006a55e44201000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,511,2047],⟨[0,1,2],[3,5]⟩⟩,[(11319,.height 8),(4406,.height 11),(42137,.late 3 12),(42137,.late 5 12)],0x10000007507aa46a10000007507aa46a10000006c625f4a01000000613560bd01000000613560bd01000000560862300100000056086230010000004adb63a3010000003fae651601000000348166890100000027a49ee0010000002a2c4c8a010000001dbb7728010000001dbb77280100000013d24f7001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,767],⟨[0,1,2],[3,5]⟩⟩,[(50000,.late 3 9),(50000,.late 3 11)],0x1000000684ee18001000000624dbfa4010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(873,.height 8),(49564,.late 3 11),(49564,.late 5 11)],0x10000006ca32faf010000006ca32faf01000000646fffba810000005942f287810000005942f287810000004e15e554810000004e15e5548100000042e8d8218100000037bbcaee810000002c8ebdbb81000000213c397801000000216e2d8e010000001628265001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,3],⟨[0,1,2],[5]⟩⟩,[(49424,.nested 9 10),(50576,.late 5 11)],0x10000003c84fd16010000003ccb6484010000003885e8e001000000317d692401000000317d6924010000002a74e968010000002a74e96801000000236c69ac010000001c63e9f001000000155b6a34010000000e52ea78010000000041eb00010000003b1a709601000000373c51e0010000003054c7a4010000003054c7a401000000296d3d6801000000296d3d68010000002285b32c010000001b9e28f00100000014b69eb4010000000dcf147801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,5],⟨[0,1,2],[3]⟩⟩,[(49057,.nested 9 10),(50943,.late 3 11)],0x10000003d418462410000003cf038cb2100000038eee8c20100000031de89084100000031de8908410000002ace294e810000002ace294e8100000023bdc994c10000001cad69db01000000159d0a21410000000e8caa6781000000006beaf4010000003a9eac8d2100000036d351fe010000002ff8e7be410000002ff8e7be41000000291e7d7e81000000291e7d7e810000002244133ec10000001b69a8ff01000000148f3ebf410000000db4d47f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(48485,.nested 9 10),(51515,.late 3 11)],0x10000003df99fbb410000003ae1c5302100000039928f4a010000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(48536,.nested 9 10),(51464,.late 3 11)],0x10000003c1a555e0100000039034383010000003659efc60100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c1480100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001457590e010000000d8f90b401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,23],⟨[0,1,2],[3,5]⟩⟩,[(48562,.nested 9 10),(51438,.late 3 11)],0x10000003b2a27c58100000038137c3a41000000356a809b810000002efd2d9ac1000000326188cc810000002b4689f501000000288fda9a01000000242b8b1d810000001d108c460100000015f58d6e810000000eda8e970100000000a490e8010000002f7cfcb88100000028b446550100000021eb8ff1810000001b22d98e01000000145a232a810000000d916cc701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(48613,.nested 9 10),(51387,.late 3 11)],0x10000003aa51bb681000000378f38db6100000034e6ea15810000002eeec4f1e10000002f9c9f79c10000002b3a22e8810000002882b8c90100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,47],⟨[0,1,2],[3,5]⟩⟩,[(47268,.nested 9 10),(52732,.late 3 11)],0x10000003bfbc4a90100000038d1352681000000361717f501000000306ac44d810000002fc1b9280100000029dd0c74010000002c81390a01000000254a760b010000001e13b30c0100000016dcf00d010000000fa62d0e010000000138a71001000000279e9cca0100000021042d53010000001a69bddc0100000013cf4e65010000000d34deee01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 9 10),(52688,.late 3 11)],0x10000003b7bf76001000000385215020100000035988cf0010000002fb52280010000002fb522800100000029d1b8100100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(47458,.nested 9 10),(52542,.late 3 11)],0x100000039f665268100000036cec14d410000003417280c810000002e37eaf2810000002e37eaf2810000002858add8810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 9 10),(54717,.late 3 11)],0x10000003bacca27810000003863b78da1000000358f52e0810000002f71db99810000002f71db9981000000295464528100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(10769,.vote 9 10),(44615,.late 3 10),(44615,.late 3 11)],0x1000000608a9e23810000005b2f08dc410000005691ba19810000004c98d60f810000004c98d60f81000000429ff20581000000429ff2058100000038a70dfb810000002eae29f18100000024b545e7810000001abc61dd8100000009f8e40a0100000009f8e40a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,23],⟨[0,1,2],[3,5]⟩⟩,[(35802,.vote 3 4),(19753,.nested 3 4),(9877,.successor 4),(34568,.late 3 6)],0x100000015862a6ac10000001372cf4fc1000000135108f48100000008474d81010000000dcc1800e10000000584d492010000000584d83b81000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,7,7,31,3],⟨[0,1,2],[5]⟩⟩,[(23795,.height 6),(39244,.vote 3 4),(26385,.vote 5 6),(10575,.nested 5 6)],0x100000014aef779810000001417b0ab0100000011ba8c49410000000bd1b5e8c10000000bd1b5e8c100000008dd4ab88100000002f474580100000008dd2619810000000762f51541000000046e930cc1000000046e930cc100000002f4620881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,31,5],⟨[0,1,2],[3]⟩⟩,[(19681,.vote 3 4),(35259,.vote 5 6),(6548,.wait 1 2 1),(11850,.nested 5 6),(26662,.late 3 7)],0x10000001509ca35010000001729fab6c100000013da6bda810000000d3e3d9c810000000d3e3d9c8100000009eead4b01000000034f8ca80100000009eeba7bc10000000846f1f38100000004f75df88100000004f75df881000000034f93fb01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,31,7],⟨[0,1,2],[3,5]⟩⟩,[(12850,.vote 3 4),(37891,.vote 5 6),(15156,.nested 5 6),(34102,.late 3 7)],0x10000001ab71a8c0100000018aae92dc10000001753d7810100000010f04f370100000010f04f37010000000cb43d3e01000000043c194c010000000a961a9f01000000065a0ff901000000065a0ff901000000043c0aa601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,31,15],⟨[0,1,2],[3,5]⟩⟩,[(55340,.vote 3 4),(16359,.vote 5 6),(8708,.nested 5 6),(19593,.late 3 7)],0x1000000104d0f39010000000f1fe39ea10000000e1c7fce0100000009bb60f801000000093ecf5201000000074c88ba01000000026ed83e0100000003a6445d01000000026ed83e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,31,23],⟨[0,1,2],[3,5]⟩⟩,[(34892,.vote 3 4),(21703,.nested 3 4),(21703,.late 3 6),(21703,.late 3 7)],0x10000001b4970184100000018ae3af101000000170ad06f810000000c20a39901000000173e8ee5410000000c20a3990100000004d9db0a010000000d571a5b8100000004d9db0a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,31,31],⟨[0,1,2],[3,5]⟩⟩,[(50999,.vote 3 4),(16334,.nested 3 4),(16334,.late 3 6),(16334,.late 3 7)],0x10000001489582081000000129331a201000000115788ff01000000092098f201000000115788ff01000000092098f20100000003a6a3940100000003a6a39401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,31,63],⟨[0,1,2],[3,5]⟩⟩,[(63064,.vote 3 4),(4374,.nested 3 4),(16281,.late 3 7),(16281,.late 5 7)],0x100000017a3fc8e2100000017a3fc8e210000001519ed11010000000d942494010000000fc7472d010000000aead1a2010000000747366c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,3,3],⟨[0,1,2],[5]⟩⟩,[(18683,.height 6),(40966,.vote 4 5),(23200,.vote 5 6),(6125,.nested 4 5),(11026,.nested 5 6)],0x10000000f673bc6010000000e71e2ef810000000cd608f9c10000000a44d62d81000000052270950100000006d86b628100000005b460cfc1000000044749fb6100000001b6231601000000088eaf6e0100000006d88e2cc100000005226ceb8100000001b62a6901000000036c303301000000029124264100000001b6181981000000000000000,0x3800,6⟩,
  ⟨⟨[0,0,1,7,15,3,5],⟨[0,1,2],[]⟩⟩,[(13804,.height 6),(43716,.vote 4 5),(31362,.vote 5 6),(3591,.nested 4 5),(7527,.both 5 6)],0x10000000afffc31410000000acc9d8ec1000000095b5d5c010000000797168161000000040e88cc21000000052d21e5310000000408f332a1000000032998cbd10000000186d4436100000004b14c81410000000403767031000000030299b7410000000100e04561000000018145c2c10000000100d92c81000000000000000,0x780000,7⟩,
  ⟨⟨[0,0,1,7,15,3,7],⟨[0,1,2],[5]⟩⟩,[(4238,.height 5),(40568,.vote 4 5),(19457,.vote 5 6),(6893,.nested 4 5),(10500,.both 5 6),(18345,.late 5 7)],0x1000000100f4915a1000000109a81e2010000000e71dd71410000000b8e4c380100000005c729c58100000007125affa1000000066b76518100000004d099a78100000001ed0dec8100000007b42cb58100000005c722728100000001ed0dec8100000002e389e64100000001ed069981000000000000000,0x38007080,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,7,15,3,15],⟨[0,1,2],[5]⟩⟩,[(2003,.height 5),(48370,.vote 4 5),(16631,.vote 5 6),(5819,.nested 4 5),(10331,.both 5 6),(16846,.late 5 7)],0x10000000d5dfa82110000000de23bb6f10000000c064de92100000009c168cde100000004e0b8a3a1000000060ce36e410000000585559b4100000004108f45f100000001a03d8be100000004e0b02a4100000001a03d8be100000001a0351281000000000000000,0xe007080,7⟩,
  ⟨⟨[0,0,1,7,15,3,31],⟨[0,1,2],[5]⟩⟩,[(50299,.vote 0 1),(20891,.vote 4 5),(17539,.vote 5 6),(5608,.nested 0 1),(26,.both 5 6),(5636,.late 5 7)],0x100000004b2677dc100000003c8090d010000000467bc302100000003c66ee5010000000283d44ec100000002cbf057a1000000028211772100000001e190992100000001411dba41000000000198da41000000000000000,0x400000,6⟩,
  ⟨⟨[0,0,1,7,15,3,35],⟨[0,1,2],[5]⟩⟩,[(49613,.nested 4 5),(19217,.successor 5),(31171,.late 5 7)],0x10000001bb519f0e10000001682ea6581000000168fc4cd410000000f8b4bf38100000001825a400100000021de18e0e10000001b78ee4c410000001334a0018100000002ac036c0100000019da0e9ce100000014cae5be410000000ddc992981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,3,39],⟨[0,1,2],[5]⟩⟩,[(3371,.height 4),(7247,.height 6),(28695,.nested 4 5),(14347,.successor 5),(46340,.late 5 7)],0x10000002b87f1dc2100000029f78704810000002601a8d8c10000001d3c590ac10000000d27f0620100000023396d27010000001d3c68e94100000015ed4f242100000008c554b0010000000d27f989c100000008c5510681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,3,47],⟨[0,1,2],[5]⟩⟩,[(49602,.nested 4 5),(11522,.successor 5),(38876,.late 5 7)],0x10000001cf94b4d8100000019f6036501000000184a30b081000000114582bd01000000033c26d6010000002a9ab8264100000022f3c8ef4100000018f74661c1000000061d355c010000000ddbcfbf01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,3,63],⟨[0,1,2],[5]⟩⟩,[(49645,.nested 4 5),(18998,.successor 5),(31357,.late 5 7)],0x10000001bb73fc2210000001693fef48100000016957da5410000000f91bbe681000000018a38690100000020c3beaa210000001a54b4ba410000001203ab288100000002c3300a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,5,3],⟨[0,1,2],[]⟩⟩,[(12470,.height 6),(42796,.vote 4 5),(35692,.vote 5 6),(2921,.nested 4 5),(6122,.both 5 6)],0x100000009e4fb25010000000a0ec42a8100000008951aa5c10000000701b1d0c100000003dae026c100000004a08166a1000000038f4c5d0100000002eb62e0b10000000184fb984100000003d10cc4010000000343aa10e10000000272bf080100000000d0e8f641000000013963a94100000000d0ed1b81000000000000000,0xf00040,7⟩,
  ⟨⟨[0,0,1,7,15,5,5],⟨[0,1,2],[3]⟩⟩,[(34102,.vote 4 5),(21194,.vote 5 6),(5492,.gap 1 2),(6703,.nested 4 5),(12065,.nested 5 6),(20444,.late 3 7)],0x10000000e9429598100000010dae5eb010000000e0bbf79810000000b3c99e981000000059e4ec981000000077dc3ce81000000063e24254100000004ae9b912100000001df734201000000095d18e301000000077dac1281000000059e40238100000001df68458100000003bee0128100000002cf2764c100000001df6f9881000000000000000,0x300080,5⟩,
  ⟨⟨[0,0,1,7,15,5,7],⟨[0,1,2],[3]⟩⟩,[(35826,.vote 4 5),(17281,.vote 5 6),(7458,.nested 4 5),(15631,.both 5 6),(23805,.late 3 7)],0x100000011d2c0d4e10000001111440c610000000fa0c515c10000000c809ec6e100000006405229210000000757f3ff8100000006f228831100000005359f13b10000000215759a610000000855a9797100000006403df7c1000000021566f46100000003202816810000000215700f01000000000000000,0xc0100,5⟩,
  ⟨⟨[0,0,1,7,15,5,15],⟨[0,1,2],[3]⟩⟩,[(39780,.vote 4 5),(17073,.vote 5 6),(4514,.gap 1 2),(6144,.nested 4 5),(12877,.both 5 6),(19611,.late 3 7)],0x10000000d9183be110000000ef6b38e110000000ca9c19ca10000000a4cbc5ba10000000526618b61000000073d35873100000005cbf9a051000000044aaa69e100000001b77abb2100000005264c2a4100000001b76c152100000001b7740001000000000000000,0x30200,5⟩,
  ⟨⟨[0,0,1,7,15,5,31],⟨[0,1,2],[3]⟩⟩,[(31113,.vote 1 2),(33204,.vote 4 5),(14098,.vote 5 6),(5273,.gap 1 2),(5273,.wait 5 6 5),(11040,.late 3 7)],0x100000007bc030781000000098a0fa14100000007bc077a610000000672057d8100000003de0183c100000003bd0003010000000293fb140100000001eefc4f010000000149fd8a01000000014a066fc1000000000000000,0x30000,5⟩,
  ⟨⟨[0,0,1,7,15,5,37],⟨[0,1,2],[3]⟩⟩,[(49648,.nested 4 5),(12247,.successor 5),(38105,.late 3 7)],0x10000001997db64010000001cd121cda1000000181729f201000000111378ae01000000030c162601000000287c3d02910000002219c35601000000189062a90100000005c79b4c0100000019747aa7a100000014cea70c010000000ddf1a0801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,5,39],⟨[0,1,2],[3]⟩⟩,[(49632,.nested 4 5),(9688,.successor 5),(40680,.late 3 7)],0x10000001ac09a30010000001d3fa3e10100000018ace8e80100000011a8dfc00100000003a0cd70010000002bc4ae610100000023d051d80100000019fe2acc0100000006ed60600100000014ccef98010000000dddf51001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,5,47],⟨[0,1,2],[3]⟩⟩,[(25871,.nested 4 5),(12936,.successor 5),(7959,.late 3 5),(53234,.late 3 7)],0x10000002c4d7a75010000002cb2a52f2100000027a1e0d9410000001e064760c10000000d82dcc00100000024dbc406410000001f868529610000001684a842210000000901debc010000000901db1281000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,7,15,5,63],⟨[0,1,2],[3]⟩⟩,[(49688,.nested 4 5),(18752,.successor 5),(31560,.late 3 7)],0x100000016a5b0fc010000001bb85ced01000000169aa5d6010000000f97d04c0100000001922538010000002107016d010000001a8cb40e01000000122d483c0100000002dce13001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,7,3],⟨[0,1,2],[5]⟩⟩,[(37502,.vote 4 5),(29743,.vote 5 6),(5599,.nested 4 5),(10078,.nested 5 6),(17077,.late 5 7)],0x10000000cbdab48a10000000d33ff8a810000000bbb8d4d410000000962d82c8100000004b16deb010000000536ed554100000003e932752100000001907c6a01000000067bb9a0a10000000641d9da4100000004b162ee8100000001907517010000000258b520c1000000019078c081000000000000000,0x6000c420,6⟩,
  ⟨⟨[0,0,1,7,15,7,5],⟨[0,1,2],[3]⟩⟩,[(31353,.vote 4 5),(28025,.vote 5 6),(6944,.nested 4 5),(12499,.nested 5 6),(21179,.late 3 7)],0x1000000105fe28f010000000fcd22a8610000000e8d0420410000000ba4034d0100000005d201a681000000067794200100000004d9af180100000001f0ac7001000000080a70e86100000007c2a8984100000005d1fdfd0100000001f0a8c68100000002e902a80100000001f0ac7001000000000000000,0x30000,5⟩,
  ⟨⟨[0,0,1,7,15,7,7],⟨[0,1,2],[3,5]⟩⟩,[(31777,.vote 4 5),(18167,.vote 5 6),(8557,.nested 4 5),(15402,.nested 5 6),(26098,.late 3 7)],0x1000000142d7a0f81000000129c50e6c100000011ee2cd6c10000000e58232381000000072c0fbd0100000007f82056c100000005fa17cbe1000000026407b001000000099011eec1000000072c0c13810000000264005d01000000039611064100000002640b5981000000000000000,0x600,4⟩,
  ⟨⟨[0,0,1,7,15,7,15],⟨[0,1,2],[3,5]⟩⟩,[(39425,.vote 4 5),(45943,.vote 5 6),(32,.nested 4 5),(67,.both 5 6),(14532,.late 3 7)],0x10000000cfa2bfaf10000000c1acbb5710000000b5ac7186100000009bac8f461000000067a3c66a100000004df67627100000003408da8e1000000033bf9c8e10000000006db99c1000000000248d4e1000000000249f001000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,7,15,7,31,3],⟨[0,1,2],[5]⟩⟩,[(15609,.vote 4 5),(2744,.vote 5 6),(42045,.vote 6 7),(7275,.wait 5 6 5),(12186,.nested 6 7),(20143,.late 5 8)],0x10000001158093e5100000011df56a9f10000001009ba2b110000000d50c1bc61000000095a56f55100000008e492bc01000000071d4174810000000555f02d01000000047249469100000001c74d9e010000000a3ad1540100000009d0290fc100000007fad8e26100000004e814ea51000000038ea9e20100000002aaff698100000001c754f10100000001c7536741000000000000000,0x380038040200,6⟩,
  ⟨⟨[0,0,1,7,15,7,31,5],⟨[0,1,2],[3]⟩⟩,[(4149,.vote 5 6),(3880,.vote 6 7),(25735,.nested 4 5),(25050,.wait 5 6 5),(20153,.nested 6 7),(21032,.late 3 8)],0x10000000d841d42010000000d611d98810000000cb5d35ec100000008d0a7520100000001064f38810000000b701effc100000007ba9380c1000000006cad0b8100000000b5f05ae100000000324bfa010000000c65a1b6810000000bd37d79c10000000807776a01000000006f6b4a810000000ad93b11c1000000073cd58fc10000000008151781000000005f411b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,7],⟨[0,1,2],[3,5]⟩⟩,[(507,.vote 5 6),(26618,.nested 4 5),(27544,.wait 5 6 5),(22170,.nested 6 7),(23161,.late 3 8)],0x10000000eff7a8f010000000d9b76aaa10000000e0fb6e00100000009d23219010000000157288b010000000bd74fa00100000007fe342001000000004bfd2001000000013a3bc2010000000038b49a010000000d3f9a8201000000091e70080100000000dc1b14010000000b3b15ba81000000077e5487810000000009a4430100000000c8d28e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,15],⟨[0,1,2],[3,5]⟩⟩,[(31218,.vote 4 5),(15729,.vote 5 6),(16399,.vote 6 7),(6733,.wait 5 6 5),(11278,.nested 6 7),(18643,.late 3 8)],0x100000012aad0de01000000118c3f91e100000010a7811b610000000ed0b8ae8100000009e07d4ac10000000799c0cb010000000695abfb8100000004f041e701000000041d8a36f100000001a56dbe01000000083b01b68100000004f03410c1000000027819a08100000001a5666b0100000001a5673ac1000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,31],⟨[0,1,2],[3,5]⟩⟩,[(46202,.vote 4 5),(25439,.vote 5 6),(16040,.vote 6 7),(1699,.both 5 6),(2719,.nested 6 7),(7900,.late 3 8)],0x10000000841c8048100000007c8590e010000000763554ff1000000067dbd5c8100000004b28d75a1000000040520bcb10000000353b741b100000002b953096100000001f5071e910000000128758e0100000001392ccba1000000006867ed6100000000685cf0e1000000000000000,0x1fbc8340400e000004000,7⟩,
  ⟨⟨[0,0,1,7,15,7,31,39],⟨[0,1,2],[3,5]⟩⟩,[(49604,.nested 4 5),(14467,.successor 5),(396,.late 3 7),(35533,.late 3 8)],0x100000018992b32010000001670e479a10000001795ee730100000010914b7c01000000029eae560100000020b43278810000001764ee810100000004e2b98c0100000002715cc60100000004b567fc0100000014f7401d010000000dfdf18a010000000016a8c801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,7,31,47],⟨[0,1,2],[3,5]⟩⟩,[(49621,.nested 4 5),(15687,.successor 5),(379,.late 3 7),(34313,.late 3 8)],0x10000001809e72b8100000015f4a41e01000000174d1528410000001048cf93810000000255f42c010000001f80211d410000001671ce83810000000455295001000000022a94a8010000000429c9cc010000000dfdb348810000000015afc201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,7,31,63],⟨[0,1,2],[3,5]⟩⟩,[(49542,.nested 4 5),(20144,.successor 5),(32,.late 3 7),(29998,.late 3 8),(284,.slope 6 7)],0x100000015da790f01000000140cdf3fc10000001621fbf1810000000f24247b010000000128758e01000000191819178100000011117f4f01000000021f22f8010000000123e1ae010000000223998c01000000001214e801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,95],⟨[0,1,2],[3,5]⟩⟩,[(29036,.vote 4 5),(25743,.vote 5 6),(5847,.nested 4 5),(14617,.wait 5 6 5),(7308,.successor 6),(17449,.late 3 8)],0x1000000105dd1bd010000000f519ae6a10000000ebba5ac210000000c7761270100000007eed81cc100000005aaa1b1c10000000488809f8100000003665a0f0100000005aaafe0b1000000024445ce01000000024446e5c1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,7,15,7,31,127],⟨[0,1,2],[3,5]⟩⟩,[(49847,.nested 4 5),(18998,.successor 5),(31154,.late 3 8)],0x1000000166b65e381000000148c8512c100000016742544c10000000f74c07781000000017eb0c0010000001baeeec2c1000000135c7aa48100000004135b9c01000000016d3cfa0100000002b7926801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,39],⟨[0,1,2],[3,5]⟩⟩,[(29349,.nested 4 5),(14675,.successor 5),(2308,.late 3 5),(53669,.late 3 7)],0x100000029909dcd8100000026342d072100000025c4e08b410000001d0d9a7d410000000d12f068010000001d0d8a9ec100000015ca2781e100000008b7412c010000000d12e7404100000008b744d581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,47],⟨[0,1,2],[3,5]⟩⟩,[(27692,.nested 4 5),(13846,.successor 5),(5000,.late 3 5),(53462,.late 3 7)],0x10000002b2c68040100000027a9c49ec100000026f6003d010000001d841107010000000d4844c0010000001efddc1d8100000016230af08100000008dad8800100000008dac9da01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,63],⟨[0,1,2],[3,5]⟩⟩,[(49750,.nested 4 5),(18829,.successor 5),(31421,.late 3 7)],0x1000000168dcd430100000014aad1c921000000168961ab810000000f87e0b5010000000184dec8010000001a7aa2cf81000000121f2d650100000002d0852001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,3],⟨[0,1,2],[5]⟩⟩,[(71505,.vote 0 1),(8391,.vote 4 5),(10455,.vote 5 6),(1649,.nested 4 5),(2969,.nested 5 6),(5030,.late 5 7)],0x100000003b4ec8d0100000003d7c517c1000000035d18ac8100000002c3bedc810000000161dd99810000000126d8a6e10000000075ee6e0100000001dd32d50100000001c0562b810000000161f39281000000007600bd810000000075f21781000000000000000,0x418400,6⟩,
  ⟨⟨[0,0,1,7,15,15,5],⟨[0,1,2],[3]⟩⟩,[(44579,.vote 1 2),(9360,.vote 4 5),(15717,.vote 5 6),(7140,.gap 1 2),(3967,.nested 4 5),(7140,.nested 5 6),(12098,.late 3 7)],0x100000007a58fdd410000000a82d8ac8100000008170f0a4100000006a63cb481000000035318dc0100000002c54d1da1000000011bb2f40100000006140cdc8100000004361cb441000000035323d881000000011bb2f401000000011bbdf081000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,7,15,15,7],⟨[0,1,2],[3,5]⟩⟩,[(22801,.vote 4 5),(58996,.vote 5 6),(723,.nested 4 5),(1301,.nested 5 6),(16179,.late 3 7)],0x10000000e2da881410000000d34f731210000000c68142c010000000a950f498100000006da561b8100000003bac08101000000035353740100000000c4701601000000009b14ed810000000033af33810000000033b68681000000000000000,0x1404000,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,3],⟨[0,1,2],[5]⟩⟩,[(17093,.vote 4 5),(14734,.vote 5 6),(19266,.vote 6 7),(5477,.nested 4 5),(9858,.nested 5 6),(13363,.nested 6 7),(20209,.late 5 8)],0x100000012ec6e46e10000001363e91bc100000011814e5b010000000f4d3a0f01000000092e54920100000007a6a8040100000004972df28100000007a69a486100000003d34ada4100000003d35895e10000000187bb34010000000b45c642e10000000a9e83f101000000092e4d3f01000000049722f60100000003d35402010000000187b78a810000000497269f810000000187b3e1010000000187bedd81000000000000000,0x210008000,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,5],⟨[0,1,2],[3]⟩⟩,[(9836,.vote 4 5),(15571,.vote 5 6),(17435,.vote 6 7),(6401,.nested 4 5),(11521,.nested 5 6),(15617,.nested 6 7),(23618,.late 3 8)],0x100000015a0b1cc8100000015150ebf41000000136cadfb4100000010d9732a010000000abacbee8100000008f1119641000000055d6b758100000008f103daa100000004787fa361000000047891f2e100000001c9d226010000000d08dd14410000000c456563410000000a9713a501000000055d557c81000000047884374100000001c9c72981000000055d64228100000001c9c7298100000001c9d5cf81000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,7],⟨[0,1,2],[3,5]⟩⟩,[(11834,.vote 4 5),(6629,.vote 5 6),(13325,.vote 6 7),(7639,.nested 4 5),(13749,.nested 5 6),(18638,.nested 6 7),(28186,.late 3 8)],0x100000018cdc86f01000000171c86df41000000162caf33810000001319f22c010000000bc82c32a10000000aabcb4b6100000006670d2b010000000aaba6ac610000000555cc78610000000555e7efa100000002225748010000000ea93450010000000ca7a2ec8100000006670981810000000555f1176100000002225e9b010000000666fadb8100000002224c4b810000000222624481000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,15],⟨[0,1,2],[3,5]⟩⟩,[(18764,.vote 4 5),(14439,.vote 5 6),(10114,.vote 6 7),(6347,.nested 4 5),(11425,.nested 5 6),(15488,.nested 6 7),(23422,.late 3 8)],0x1000000160a61768100000014a25a8541000000136c459c8100000011bc0ea3810000000aa40d2d8100000008ddfd3fa1000000055204c20100000008ddf417e1000000046efc55e1000000046ef32e2100000001c5fcb4010000000aa41bd3810000000552171181000000046f057da100000001c60b5a010000000551f9c58100000001c6005d8100000001c5f90a81000000000000000,0xd0,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,31],⟨[0,1,2],[3,5]⟩⟩,[(27110,.vote 4 5),(34997,.vote 5 6),(20241,.vote 6 7),(2184,.nested 5 6),(4578,.both 6 7),(10890,.late 3 8)],0x10000000b417cfbe10000000a9a1832210000000a09ec3de100000008eb9aff810000000649fa8441000000042cce20e100000003951915c100000003adeb77a1000000029ecd2711000000022763e1a1000000017c6de34100000001d4b0da81000000009c3d4f41000000009c363c01000000000000000,0x8c0000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,15,47],⟨[0,1,2],[3,5]⟩⟩,[(39949,.vote 4 5),(11539,.nested 4 5),(5770,.successor 5),(6300,.late 3 7),(28318,.late 3 8),(8124,.slope 6 7)],0x10000001880c836e1000000166ca85b2100000014a25a68e100000011bb89e321000000085b4d22010000000b9492f8210000000521e56c010000000b48d15a8100000004d6143e01000000080f5a14210000000339591001000000080f5a142100000003395910010000000339556681000000000000000,0x1840000,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,63],⟨[0,1,2],[3,5]⟩⟩,[(71874,.vote 4 5),(8612,.vote 6 7),(40,.wait 6 7 6),(19474,.late 3 8)],0x10000001165668481000000103a0f2fc10000000f383eae810000000d0b32538100000008f0dab30100000008f0dab30100000006e2be8c810000000adc0e56010000000684089a010000000684089a01000000045805bc01000000000280e601000000000000000,0x400000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,7,15,15,15,79],⟨[0,1,2],[3,5]⟩⟩,[(12413,.nested 4 6),(20153,.nested 5 6),(16283,.successor 6),(9675,.late 3 5),(41475,.late 3 8)],0x100000027ac2aa3410000002499ec640100000021f4c0d9410000001ef82170c100000012c4eda54100000012c4eda54100000008723f280100000019569c82810000000e13b0dc610000000e13b0dc6100000005a17f70010000000e13a320c100000005a174738100000005a1747381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,95],⟨[0,1,2],[3,5]⟩⟩,[(5126,.vote 5 6),(29192,.nested 5 6),(14596,.successor 6),(51086,.late 3 8)],0x10000002998ab92010000002687692ac100000023e3168801000000209fe5f0010000001c553a2c01000000104ff2f8010000000c3bf63a010000001b2fea48010000001463efb6010000000c3bf63a010000000827f97c010000000827f97c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,111],⟨[0,1,2],[3,5]⟩⟩,[(23672,.nested 4 5),(7688,.gap 4 6),(11836,.successor 5),(3844,.successor 6),(52959,.late 3 8)],0x10000002ac0d7e2010000002792cb1d6100000024d5ac950100000021546dc20100000010aa3e34010000001bc651b3010000000c7faea7010000001bc651b3010000000c7faea70100000014d4bb718100000008551f1a010000000855107401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,127],⟨[0,1,2],[3,5]⟩⟩,[(2909,.vote 4 5),(28885,.gap 4 6),(14443,.successor 6),(53763,.late 3 8)],0x10000002a8c0b09810000002751a27b610000002489df10810000002024eac8810000001193e36f8100000019a5e795010000000d2eeb7e010000001a22ac80010000000d2edcd80100000013a3acf60100000008c9e89001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,3],⟨[0,1,2],[5]⟩⟩,[(38835,.vote 0 1),(31260,.vote 6 7),(7036,.nested 0 1),(4201,.wait 5 6 5),(7036,.nested 6 7),(11631,.late 5 8)],0x100000008c13c0c21000000077cc3b4c100000007f4ed6cc100000006811c45a100000005229286b1000000041ba04f010000000314ba1001000000029152e9310000000106ed920100000004a585c421000000045cadedc1000000036c538fa100000002914099b1000000018a4e62010000000106deec010000000106ee5bc1000000000000000,0x3000000000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,5],⟨[0,1,2],[3]⟩⟩,[(47180,.vote 6 7),(9703,.wait 5 6 5),(16252,.nested 6 7),(26865,.late 3 8)],0x100000014ed34f1410000001438be31e10000001260d61b410000000f0604be610000000bdc579d51000000097d097f01000000071dc8f40100000005ee3641d1000000025f47de010000000abb9eb9e10000000a135a924100000007e82d246100000005ee23f251000000038ed5d401000000025f393801000000025f49f041000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,7],⟨[0,1,2],[3,5]⟩⟩,[(9126,.wait 5 6 5),(43235,.nested 6 7),(47639,.late 3 8)],0x100000022747c71610000001f98362fc10000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,3],⟨[0,1,2],[5]⟩⟩,[(5636,.vote 7 8),(6670,.wait 5 6 5),(31602,.nested 6 7),(27920,.nested 7 8),(28172,.late 5 9)],0x100000016f520e6a10000001716c5472100000014b8766f2100000011beb0dae10000000cdd0c8f210000000d0c49868100000008fb6023010000000319c3f7a100000000d98d5c010000000f4827b1c10000000ac4deac010000000b2615c081000000077387a30100000001be4ca081000000000e6b680100000016ad07dea10000001477931b210000001185033ae10000000caa94a3210000000cd9d19a8100000008d01deb0100000002f5b773a100000000bcb68c010000000f15afc5c10000000a999c74010000000b02093c810000000756b0d30100000001a175d081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,5],⟨[0,1,2],[3]⟩⟩,[(890,.vote 7 8),(6891,.wait 5 6 5),(32647,.nested 6 7),(29637,.nested 7 8),(29936,.late 3 9)],0x100000018aedf1971000000188aad1ef1000000162a60413100000012f9ec1d510000000dd176b1b10000000e1061ff8100000009bf91f78100000003808bda71000000011df1e7810000000fd14b98e10000000b26b33f010000000b89f4c4c100000007b701ce8100000001d1828b4100000000111be201000000183521b4f100000015dd62c83100000012b57c95510000000d95951ab10000000dd4806881000000098c3e51810000000355c6257100000000fbba23810000000f956a01e10000000af35f99010000000b5f2f0fc10000000794ca0a8100000001af4ac741000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,7],⟨[0,1,2],[3,5]⟩⟩,[(6833,.wait 5 6 5),(32370,.nested 6 7),(29773,.nested 7 8),(31024,.late 3 9)],0x100000019ecc64a11000000180fe50811000000174a1fb7d100000013f76ec1710000000eb1029c510000000ef63e9a410000000a85a7320100000004242a521100000001a4786181000000106e2350e10000000bb25e2a810000000bf9666e810000000813760501000000023ad3ddc1000000004795320100000016080056d100000012d919f9710000000db6786d510000000dfbb46b4100000009aee79c01000000037135551100000001154dfd810000000f739921e10000000adb9e94810000000b4671718100000007844ba10100000001aba979c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,15],⟨[0,1,2],[3,5]⟩⟩,[(4315,.vote 7 8),(6575,.wait 5 6 5),(31148,.nested 6 7),(28082,.nested 7 8),(29880,.late 3 9)],0x10000001843659bd100000016781a0ed100000014ec85f3d1000000134ef0c4710000000e3ec6a3d10000000e7743e3810000000a34db9a01000000041e72629100000001b00b070100000010465af9a10000000ba75478810000000bdaafe20100000008096b380100000002694776410000000066e1e40100000011b36934710000000cd6b005d10000000d0f2d4581000000090035ee01000000031d3da89100000000e2473f010000000ede445ba10000000a72aecc810000000ad97b2801000000073ba77001000000019b83ae41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,31],⟨[0,1,2],[3,5]⟩⟩,[(27502,.vote 6 7),(12762,.vote 7 8),(8285,.both 5 6),(13257,.nested 6 7),(8380,.both 7 8),(13155,.late 3 8),(16659,.late 3 9)],0x10000001a617c2ce100000018973456a1000000170c7feae100000014396138f100000010e6114f310000000ea314e9510000000bedbb942100000009f0b7d48100000005f6dbd4810000000b5f4b63e100000008f25001e100000006af57351100000004f872f6a100000004f85c134100000001fcf8d38100000009f0aa6af100000005f6d119a100000004f849c3c100000001fcea2d8100000004f860f93100000001fcfcbea100000001fcea6f21000000000000000,0x5000,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,47],⟨[0,1,2],[3,5]⟩⟩,[(37737,.vote 6 7),(9130,.vote 7 8),(543,.successor 5),(8765,.nested 6 7),(14778,.both 7 8),(3856,.late 3 8),(25191,.late 3 9)],0x100000019a7f2a42100000017e974fe810000001668e80f2100000013972b2a010000000fead2e521000000125dbf10c10000000eb16574c10000000892225b610000000758b23cc10000000a9ca363210000000829b837c10000000829bbac21000000061f4ca1b100000003ac5dc3210000000272eaf64100000009cb88b2e10000000758a492010000000272dc504100000003ac61ea410000000272ebf181000000000000000,0x560000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,63],⟨[0,1,2],[3,5]⟩⟩,[(105,.vote 5 6),(38250,.vote 6 7),(9430,.vote 7 8),(624,.successor 5),(8105,.nested 6 7),(16989,.both 7 8),(26496,.late 3 9)],0x100000017a3767e51000000160c2f2e5100000014ad67fe510000001226e631a10000000ec14afe5100000010b4b469e10000000d9687872100000007ed1176b100000006cb46ff6100000009ea4290f1000000078f63060100000007a598607100000005a9518a410000000365920b910000000243bd732100000006cb4f2dc10000000243cc19210000000243b6fb81000000000000000,0x460000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,15,95],⟨[0,1,2],[3,5]⟩⟩,[(11742,.vote 5 6),(32782,.vote 6 7),(9163,.vote 7 8),(7286,.wait 5 6 5),(5829,.nested 6 7),(12615,.wait 7 8 7),(20584,.late 3 9)],0x10000001442c0b501000000130659760100000011f5d6fd01000000100806b5210000000e400560410000000ab00064e100000008e7ff100100000008e8000ff10000000557fc66410000000720050041000000063c0478810000000390004a4100000002abffc2810000000474014fa100000001c7fd660100000004740690f100000001c8019a4100000001c803a681000000000000000,0x8200000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,127],⟨[0,1,2],[3,5]⟩⟩,[(2949,.vote 5 6),(53290,.vote 6 7),(18836,.vote 7 8),(8057,.wait 7 8 7),(16869,.late 3 9)],0x1000000117a532581000000107706a4a10000000f97b2e6810000000dcab1e8610000000bd27268810000000bd177876100000009d938078100000006e4d60bc100000005e8b907c10000000540f03301000000046f02be8100000003f074100100000002f4570c0100000002f4570c0100000001f83a080100000001f844f7c1000000000000000,0x220000000000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,143],⟨[0,1,2],[3,5]⟩⟩,[(10781,.gap 5 7),(38811,.nested 6 7),(15504,.successor 7),(34903,.late 3 9)],0x10000001e146dd0810000001bfbec76e10000001a2dd89b8100000019186f26c10000001260ae318100000012e390a9c10000000d60421b8100000004f12c47010000000259a4ff01000000219d01784100000018ffbb9aa10000001a62530e4100000012f97f97a1000000086ea44e010000000456050a01000000164a33f6c10000000fa9c43e810000001043f7f3c10000000ad7faa2810000000268e4ce01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,159],⟨[0,1,2],[3,5]⟩⟩,[(10578,.gap 5 7),(39026,.nested 6 7),(16757,.successor 7),(33639,.late 3 9)],0x10000001d542014010000001b4f0ca4610000001991b4af0100000018c5d7f681000000120cdde50100000012af5478810000000d24fdfd01000000049ae9c201000000021051060100000020c73395410000001841e2d5c100000019af5e11410000001258b0e7c100000007ac179e0100000003c5feec010000000fa1e9bf010000000ae75b6701000000025d472c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,175],⟨[0,1,2],[3,5]⟩⟩,[(15082,.nested 6 7),(7541,.successor 7),(25492,.late 3 7),(51885,.late 3 9)],0x10000004196e2cc010000003cf17fc4a100000038f11cb901000000318ef68c8100000027a59093010000002af3648e810000002109fd5c8100000013d2c4a0010000000ede1378010000002af3648e810000002109fd5c810000002109ffcd8100000018c77eefc10000000ede13780100000009e96250010000000ede1e748100000009e969a301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,191],⟨[0,1,2],[3,5]⟩⟩,[(14306,.nested 6 7),(7153,.successor 7),(26754,.late 3 7),(51788,.late 3 9)],0x1000000423d8a5f010000003d863effc100000039766f950100000031e24dff8100000027e83a01010000002be5ef6081000000214194518100000013f41204010000000ef70d83010000002be5ef6081000000214194518100000022eb45fac100000018f131fc410000000ef70d830100000009fa09020100000009fa1efb01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,223],⟨[0,1,2],[3,5]⟩⟩,[(12136,.gap 5 7),(37521,.nested 6 7),(20589,.successor 7),(29754,.late 3 9)],0x10000001b5e5844810000001994fc88c1000000180b13768100000018113c0041000000116489da810000001121e994410000000bd06e2681000000040b258f01000000012d774b010000001bf540c661000000140e158fc100000013d26ae7410000000d8e596c8100000005f390f581000000020c6cee0100000002b66d7001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15,255],⟨[0,1,2],[3,5]⟩⟩,[(17541,.nested 6 7),(7469,.successor 7),(37495,.late 3 9),(37495,.late 5 9)],0x1000000440febd361000000440febd3610000003deec9af0100000036e075a3c10000002c357c00410000002dd7b1c4c100000023954592610000001d74fbf181000000160e6dd7010000002eb71c97c1000000244f73ece100000025891c40410000001b8a01068100000016a35fb9010000000f17952601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,3],⟨[0,1,2],[5]⟩⟩,[(5423,.vote 6 7),(23886,.vote 6 8),(5026,.vote 7 8),(8259,.both 5 6),(13214,.nested 6 7),(17664,.nested 7 8),(26529,.late 5 9)],0x100000017c25f56f1000000185d79025100000015e4d08f510000001280d6adc10000000fc56561a10000000cea4e95e10000000ad122fbd100000009c288d35100000005cbe9978100000009e868cb7100000005f1cf0de100000004f438f99100000001fb4266010000000ece2d74c10000000dee3fe0210000000b87e7319100000009d39e2fa100000006f88763e100000005dcfcfcd100000004f44b491100000001fb510c0100000004f442cc7100000001fb4a41e100000001fb5194e1000000000000000,0xc002000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,5],⟨[0,1,2],[3]⟩⟩,[(22677,.vote 6 8),(10621,.gap 5 7),(8497,.nested 6 7),(23792,.nested 7 8),(34413,.late 3 9)],0x10000001d6a1445810000001cad7401a10000001a3bb0628100000015b8f3978100000011ce2560410000000ef4dff4a10000000bdec829610000000aaee8b80100000005ef6af2810000000bdeb5d9e1000000071f3ad38100000005ef58a301000000025fbd0e0100000011fea142a100000010bcbc2a810000000d69dde6810000000aaeee364100000007d5a8caa100000005ef6f866100000005ef6af281000000025fcbb40100000005ef5d36e1000000025fc0b781000000025fbd0e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,7],⟨[0,1,2],[3,5]⟩⟩,[(5370,.vote 6 7),(6524,.gap 5 7),(24728,.nested 6 7),(30916,.nested 7 8),(32461,.late 3 9)],0x10000001a2c45c68100000018394dd6a10000001768af328100000012ead6d8810000000f1ddcd0810000000e524956010000000b3ff6820100000004c06f78810000000257d792010000000adc83860100000007997ee00100000002261e1401000000005867d60100000015dadbef8100000011893780810000000de87163810000000d1cdde9010000000a36bf000100000003e36be18100000001a707e60100000009d34c040100000006e8af340100000001754e6801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,15],⟨[0,1,2],[3,5]⟩⟩,[(14478,.vote 6 7),(14014,.vote 7 8),(6921,.both 5 6),(13394,.nested 6 7),(18980,.nested 7 8),(2902,.late 3 6),(29311,.late 3 9)],0x10000001d77e813610000001b88c0088100000019de49046100000016daf928b100000013a0b87f510000001074cdfad10000000ddad23ba10000000b8bc5bcc100000006ed6f06010000000a64240d6100000005c5cdc08100000005c5e937c1000000024f2502010000000d9e6520b10000000b8bb6f851000000085fcc73d100000006ed6335a100000005c5e937c1000000024f25020100000005c5da7351000000024f1931a1000000024f2f2aa1000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,31],⟨[0,1,2],[3,5]⟩⟩,[(18057,.vote 5 6),(23195,.vote 6 7),(19040,.vote 7 8),(4820,.both 5 6),(7712,.nested 6 7),(10309,.nested 7 8),(16866,.late 3 9)],0x1000000103fb4efc10000000f3c743d010000000e5d2aa9c10000000c84c324010000000ccd382a0100000008ab69178100000007ddcdbd81000000068e2b92810000000416764981000000062b456561000000034715f821000000034715f821000000017731ce0100000006f070f201000000037838538100000002e42f0f81000000012812ad81000000037838e981000000012812f881000000012812f881000000000000000,0x18800000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,47,3],⟨[0,1,2],[5]⟩⟩,[(6476,.vote 8 9),(27617,.gap 6 8),(5145,.both 7 8),(30251,.nested 8 9),(30511,.late 5 10)],0x100000017a361c8e100000017c7a1e301000000153713e24100000010f5c769010000000cbf4ca5110000001023ca59310000000be27ddff100000004271047f100000003349e1831000000093dce4b9100000008c64b004100000001e19b8f11000000015474d9210000000c76e993f100000008d0f6ef410000000159cad0a1000000064a031601000000000ee0980100000017518e84e100000014ecb0ea4100000010b2d4bd010000000c83ca45110000000fe847f9310000000bae6bcbf100000003fa6e7ff1000000030f6c9c310000000909bc37910000000899a9384100000001bc6a13110000000136b3a9210000000c42d77ff100000008a4552741000000013c09a0a1000000062c41e601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,5],⟨[0,1,2],[3]⟩⟩,[(1582,.vote 8 9),(29402,.gap 6 8),(2992,.both 7 8),(32855,.nested 8 9),(33169,.late 3 10)],0x10000001a3022c5010000001a08476a210000001766290f4100000012c630bf010000000e2c831dc10000001168607ec10000000cbd8b302100000004dffd1f41000000038ed903a10000000bb08182410000000ac235fd01000000031bc501c10000000220e41e810000000bd95d09010000000837df2c0100000000dbb8b60100000006b65494010000000011f79c0100000019a5759021000000170c53034100000012755681010000000de4a4adc10000001120820ec10000000c7ea88e2100000004aa164b410000000361edfda10000000b719ee0410000000a8c4f290100000002eed9fbc100000001fcf4e6810000000b9a7a67010000000801f8580100000000b7c97e010000000692655c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,7],⟨[0,1,2],[3,5]⟩⟩,[(28895,.gap 6 8),(3429,.both 7 8),(33147,.nested 8 9),(34528,.late 3 10)],0x10000001c0803560100000019f545a20100000019193eae4100000014504e16010000000f8e936cd100000012974711010000000dcce16f1100000005ee465e31000000046a72c4f10000000ca854c4510000000b75e4524100000003daa911d100000002b5ba74a10000000cbe32e0b100000009011a04c1000000016a1090a100000007136d9601000000004f057e01000000178e23384100000012ecb55f010000000e527d74d10000001161cce0810000000cbee9fd91000000050135e43100000003a4e509f10000000b93c18b510000000aa4c18b4100000003151b56d10000000217af78a10000000bb03b6f31000000081aa5524100000000d2a15c210000000675629a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,15],⟨[0,1,2],[3,5]⟩⟩,[(14265,.vote 7 8),(2767,.vote 8 9),(19454,.nested 6 7),(18334,.both 7 8),(21874,.nested 8 9),(23306,.late 3 10)],0x1000000154b99588100000013e55adec100000012b0cf1a8100000010b2795a010000000e2cedb361000000106f174ec10000000dc2fde9c1000000065b0a12a100000005a3fecc410000000bbd7a36e10000000a7ce50cf100000003f89bd2e100000002f4750fc100000007be35a461000000063a663741000000006bfb098100000006135681010000000051f090010000000f18c68a010000000cbc332b610000000efe5cc6c10000000c7b3ba9c1000000053c401aa100000004ae2d1c410000000a9eb03ee100000009b00ba4f1000000032bc26ae1000000025093efc100000006e456ffa100000005897fda81000000000d053cc1000000056f756101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,31],⟨[0,1,2],[3,5]⟩⟩,[(20162,.vote 6 7),(14896,.vote 7 8),(18200,.vote 8 9),(302,.successor 5),(6807,.nested 6 7),(8207,.both 8 9),(15315,.late 3 8),(16112,.late 3 10)],0x10000001f32e136f10000001d4fce20d10000001bafbefdf1000000183540aef100000014eb6c9c61000000164e405ce10000001304720b210000000d4ffc35810000000b690d25e10000000c0b717f210000000982420c01000000079b6bb32100000005b48825210000000bd89c7ca100000009823a311100000004c118317100000004c125ed1100000001e6d80c610000000c5ca064b10000000b6911d9a100000006a8080a3100000005b48500c10000000656e95a0100000004c125ed1100000002da4f943100000001e6d80c6100000005b489b48100000001e6d4e80100000001e6dfe481000000000000000,0x200000,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,47],⟨[0,1,2],[3,5]⟩⟩,[(14266,.vote 4 5),(10512,.vote 6 7),(5594,.vote 8 9),(5047,.nested 4 5),(2425,.nested 6 7),(11646,.both 7 8),(16694,.nested 8 9),(7045,.late 3 7),(26771,.late 3 10)],0x10000001d3861ea410000001b3095f9410000001970e6224100000015cd83af810000001157459b21000000170760707100000011d49f0f210000000b12f331910000000b12db0ac10000000b12e87c510000000b12cafae10000000691ac36d10000000691a116b10000000f875334a10000000b42ff184100000005a18669f100000005a179076100000002409c4e010000000f875dc6410000000b4307e6f100000005a18f38a100000005a181d6110000000240a359c10000000a17b1f96100000006c1c95f0100000002409c06c10000000240915181000000000000000,0x484000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,63],⟨[0,1,2],[3,5]⟩⟩,[(20696,.vote 6 7),(16136,.vote 7 8),(7680,.vote 8 9),(6504,.nested 6 7),(7319,.both 7 8),(13890,.both 8 9),(6776,.late 3 8),(20999,.late 3 10)],0x10000001b543e6c4100000019a94e2ba10000001839983f41000000151ef212410000001242351cf100000014f158083100000012053709310000000b911653910000000ae71f8e610000000ad6089d610000000915fd55e100000006b12b5631000000057396df210000000b1962f5b10000000915dad901000000048aeca541000000048affef9100000001d1328d410000000ae711d4a1000000057387e6a1000000048afef4c100000001d131c4a100000005737c86c100000001d1245d6100000001d133cc01000000000000000,0x142000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,95],⟨[0,1,2],[3,5]⟩⟩,[(5884,.vote 5 6),(33588,.vote 6 7),(25551,.vote 7 8),(16201,.vote 8 9),(306,.both 5 6),(4465,.both 7 8),(8930,.late 3 9),(5076,.late 3 10)],0x100000010c02283210000000fe8d814e10000000f2f6b81210000000d9f5939c10000000c70e510d10000000b5c3cc8c100000009d4ebb76100000007b88d49f1000000069e2816e100000004da376e3100000003c7f34e2100000004718c1b1100000003572b7fa1000000054f4e6de100000004511fa45100000002c1e6098100000001a3743d41000000012273780100000003bff925f10000000336cdaee1000000019b6b6f110000000112448fa10000000112448fa1000000000000000,0x8488000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,47,127],⟨[0,1,2],[3,5]⟩⟩,[(29874,.vote 6 7),(26136,.vote 7 8),(15800,.vote 8 9),(4643,.both 7 8),(8650,.both 8 9),(14898,.late 3 10)],0x100000010ed2a974100000010082a16810000000f42ee61410000000d98b22b410000000bf8396cb10000000d51961a010000000b952955e100000008903a11d100000007f541efe100000005b69b52b100000004ad297b4100000005283ab6f10000000430f96da100000006214b61e100000004f376c8510000000350de3861000000022a75b6210000000189e48c410000000357944b21000000011d305521000000011d33a0e1000000000000000,0x4480000000000000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,159],⟨[0,1,2],[3,5]⟩⟩,[(18028,.vote 6 7),(18216,.nested 6 7),(9108,.successor 7),(22770,.late 3 9),(31878,.late 3 10)],0x10000003262ceba010000002f1acba5010000002c4750d201000000262bd2ea0100000022c737a2010000001f372e30010000001bfe011201000000160df1540100000010f70868010000001bfe01120100000016e718260100000010f70868010000000cb9464e0100000013d959320100000011d02f3a0100000007a25d62010000000cb9464e010000000516e8ec0100000010f70868010000000cb9464e0100000007a25d62010000000516e8ec010000000516e8ec01000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,191],⟨[0,1,2],[3,5]⟩⟩,[(17692,.vote 6 7),(18291,.nested 6 7),(9145,.successor 7),(22863,.late 3 9),(32009,.late 3 10)],0x10000003297b360410000002f4c3ed7410000002c75ccd8410000002653e6504100000022ebac84c10000001f57edfa010000001c1b5acda1000000167c44fb010000001108cf30010000001e060d650100000016ff30f8c100000011e2e8ed810000000cc6a6608100000013ee32b84100000011e2e19a8100000007aa602a010000000cc6b41c21000000051c49e0010000000cc6a1cca1000000051c3b3a01000000051c463681000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,223],⟨[0,1,2],[3,5]⟩⟩,[(55708,.vote 6 7),(15119,.late 3 9),(24488,.late 3 10),(4685,.slope 8 9)],0x100000023693caf0100000021086cd1610000001efc125a010000001a8ee80501000000179b803b010000001621bdb00100000012cfe71801000000114d17a8010000000de1cf6401000000114d17a8010000000de1cf64010000000cdfed530100000009c1d0eb010000000d476906010000000b10d7850100000006a3b4830100000006a3b48301000000046d23020100000006a3ca7c01000000046d31a801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,255],⟨[0,1,2],[3,5]⟩⟩,[(54131,.vote 6 7),(15248,.late 3 9),(25496,.late 3 10),(5124,.slope 8 9)],0x1000000246d8fc00100000021fb45b9010000001fdfddc8010000001b522bd00100000018490a800100000016c479d801000000135a345e0100000012e3dc78010000000e3951bc0100000012e3dc78010000000e3951bc010000000e816fa60100000009f3bdae010000000da915e8010000000b623cec0100000006d48af40100000006d48af401000000048db1f801000000048db1f801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,303],⟨[0,1,2],[3,5]⟩⟩,[(829,.successor 5),(22562,.both 7 8),(26365,.late 3 7),(2144,.late 3 8),(48099,.late 3 10)],0x10000003f4985d9910000003aaff4e19100000036b9c019910000002e41b2209100000025c9a667310000002b4f6704b100000022d7590bb10000001a006581e100000016e1d6b8010000001a006fa8a100000016e1e5f2210000000e3724e6a10000000b44d0cc410000002a6bc15df100000021ce29bae100000014ce07df9100000014ce1490010000000ac03f3201000000144133d1f10000000ebb7e729100000005e493e74100000005e49e0e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,319],⟨[0,1,2],[3,5]⟩⟩,[(801,.successor 5),(21798,.both 7 8),(26601,.late 3 7),(3201,.late 3 8),(47598,.late 3 10)],0x10000003fcaee22310000003b2530993100000037247f9a310000002e94fbc5310000002605790f110000002b9bf1d491000000230c6dff910000001a213a53a100000016f2bbc2010000001a213815e100000016f2b865610000000e3cf9e9e10000000b43eb7dc10000002cb3fc71c100000021cbbf1ca100000014bb2311b100000014bb2044810000000aa39454010000000edd50843100000005f22153c100000005f21f1601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,383],⟨[0,1,2],[3,5]⟩⟩,[(27530,.wait 7 8 7),(7414,.late 3 8),(65056,.late 3 10)],0x100000041db1eeac10000003d8129388100000039c1bcc8c100000031a85aa6c100000029d8d9f3810000002df9fff9c1000000262a7f468100000024a0ad6781000000200fbac641000000191252d2010000001563f8250100000013da2646010000000fa885a4010000003220b29d81000000273d8e2c410000001ca94244e100000015cfcd20010000000e8a88c001000000086345dd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,447],⟨[0,1,2],[3,5]⟩⟩,[(6975,.nested 6 7),(3488,.successor 7),(38665,.late 3 7),(50872,.late 3 10)],0x10000004d18793b4100000047b82be3e10000004316cca84100000039152015410000002fa921fd8100000033c971a3c10000002a5d738c010000001a7a6be101000000152ebd6f810000002a5d529681000000234dc261c1000000152eab20010000000fe30058010000002cb9d19081000000234dd378c10000000fe30efe010000001a7a5154210000000a975590010000000a9751e681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47,511],⟨[0,1,2],[3,5]⟩⟩,[(17411,.gap 6 8),(64812,.late 3 10),(17777,.late 5 10)],0x100000051843917610000004eb13b9c41000000495a96b9c1000000401fb2d2c100000035c23b1a810000003898aca5a10000002e267383010000002703f6f201000000200e3aad810000002cda5cdd0100000024eb8f9c010000001f1529b10100000017cc67c30100000034f5ea6a8100000029c8e48a810000001bb0abb5010000001f94efa7010000001275c7ce01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,3],⟨[0,1,2],[5]⟩⟩,[(2289,.vote 8 9),(25575,.gap 6 8),(4851,.both 7 8),(33485,.nested 8 9),(33800,.late 5 10)],0x10000001c4504d8810000001c6d90180100000019960a5dc100000014df82e80100000010332ee2b1000000123a7b91810000000d985afca100000006b1b9165100000004ec976e910000000c63cf63310000000a9d629b71000000040c5409b100000002c67eb26100000008417175c1000000014e06f6e100000005db764e0100000000120642010000001be1e26d81000000193beb13c1000000148e66bf010000000feb15dab100000011f26289810000000d594515a1000000067ba6505100000004bf87c9910000000c24b97c310000000a7052f67100000003df4464b100000002a2722e61000000080b5eafc10000000129fa72e100000005b769ca01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,63,5],⟨[0,1,2],[3]⟩⟩,[(28267,.gap 6 8),(3677,.both 7 8),(33840,.nested 8 9),(34216,.late 3 10)],0x10000001bd88928010000001baeacf90100000018f7a694010000001432ae38010000000f75714c91000000121354a2910000000d5dd327b100000005dc09b37100000004482aa2510000000c6dec36910000000b13a661e100000003b661cc91000000028b11b9210000000855b93041000000010ce4cf21000000067c7b0201000000001583d0010000001b38580101000000188c13840100000013d1dd10010000000f1f620c9100000011bd4562910000000d1285cfb1000000059b7e43710000000412611a510000000c229ede910000000adddcd9e1000000038098449100000002600a192100000008152dc04100000000e1dd2f210000000651736201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,7],⟨[0,1,2],[3,5]⟩⟩,[(27840,.gap 6 8),(4109,.both 7 8),(33215,.nested 8 9),(34837,.late 3 10)],0x10000001cd14ae0010000001ab9cd3d2100000019da2b8c410000001507e74201000000103e46f75100000012ffac4c310000000e3eb0011100000006887663b100000004e59ccc710000000cdf7663d10000000b7162640100000004260c3d5100000002ee7d69a10000000941be6e8100000001af83bd6100000006f2a40801000000005ccfc401000000180a1cb84100000013664050010000000ecb07e7510000001192ef73f10000000d005b0ad100000005720717b100000003fd9562710000000b9a9f35d10000000a895afa01000000033e04d3510000000234dde1a10000000831d15a4100000000fc666d210000000639048001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,15],⟨[0,1,2],[3,5]⟩⟩,[(21797,.nested 6 7),(24502,.both 7 8),(26181,.nested 8 9),(27520,.late 3 10)],0x100000017b2c61f01000000160bc14f01000000149f6b9f01000000124753f6c10000000f482448a100000010c641f5110000000dfa9870d1000000060c0e45e100000004cee301c10000000bef3816210000000b29674e7100000003b4f66d2100000002d6e1414100000009008e7701000000019b10ddc100000006b0478181000000004c9e420100000010ee8bcdc10000000e15ab40a10000000f93c8ed110000000cee6e89d10000000526337fe1000000040f575cc10000000ae30e2f210000000a69dba97100000002f56ac821000000023da4bd41000000081ab3b1010000000101d459c100000006170afd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,31],⟨[0,1,2],[3,5]⟩⟩,[(8208,.vote 6 7),(1312,.vote 7 8),(13427,.vote 8 9),(615,.successor 5),(7982,.nested 6 7),(16730,.both 7 8),(20874,.nested 8 9),(30852,.late 3 10)],0x10000001f473388c10000001d6cf71b410000001bd484bcc100000018736e55c100000015f74ac01100000014945b704100000012480679810000000e456e5b610000000b5ef2d1e10000000e1fe193810000000b26a1eb5100000008ebbaeca100000006b0c9f3410000000b26a4c1e1000000059356f4d10000000593541e41000000023af21c010000000da44b69310000000b973168f1000000079498076100000005cb958be1000000076f0b3f81000000059344a55100000003585da6a1000000023ae5bb4100000006b0c4e581000000023aed0e41000000023aeac901000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,47],⟨[0,1,2],[3,5]⟩⟩,[(19332,.vote 6 7),(9846,.vote 7 8),(7765,.vote 8 9),(2779,.nested 6 7),(11621,.both 7 8),(16370,.nested 8 9),(6222,.late 3 7),(26066,.late 3 10)],0x10000001f2cace9010000001d3c5dbd010000001b90e8890100000017f52429010000001485b03851000000185f011a4100000014a38b72d10000000cf58699b10000000c7c93bc910000000c6f82d1810000000ad6012501000000079028919100000006806887210000000ad60ced71000000056b08c0a1000000056b018c21000000022acf40010000000fb77f1f410000000d00cc60210000000680656861000000056afb0501000000022aca072100000006806e4ac1000000022ad15a21000000022acb9681000000000000000,0x2080,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,63],⟨[0,1,2],[3,5]⟩⟩,[(19263,.vote 6 7),(10216,.vote 7 8),(7629,.vote 8 9),(7307,.nested 6 7),(10930,.both 7 8),(15408,.nested 8 9),(4706,.late 3 8),(24541,.late 3 10)],0x10000001cd87a0cc10000001b16e964210000001993b69fc1000000164ef332c100000013556f3ca10000001635e777a100000013c19458210000000c356974e10000000beb5feaa10000000bb71687410000000a350d21b1000000072006d7a1000000061fcdbd410000000a34ef02c1000000051a70a391000000051a8a2ea1000000020a982e010000000c3f98c4c1000000061fc97dc1000000051a90aeb1000000020a9d6141000000061fc0a101000000020a8ebb41000000020aa32a81000000000000000,0x2080,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,95],⟨[0,1,2],[3,5]⟩⟩,[(6436,.vote 5 6),(32149,.vote 6 7),(24533,.vote 7 8),(15757,.vote 8 9),(666,.both 5 6),(3396,.both 7 8),(6327,.both 8 9),(10736,.late 3 10)],0x10000000db785b4110000000d127eea110000000c845ce4110000000b529a9b310000000a917af7110000000933cccdb10000000830aecd0100000006aa4855c100000005b67f466100000003e2d0d781000000030e01bf1100000003f2296da100000002fe64eaa1000000036deebb3100000002615f46d100000001646ca6f10000000116e4fd6100000002da26def10000000271d04e410000000138ecf43100000000d09aefe100000000d09a6e81000000000000000,0x889480000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,127],⟨[0,1,2],[3,5]⟩⟩,[(30017,.vote 6 7),(27980,.vote 7 8),(21371,.vote 8 9),(2534,.both 7 8),(4722,.both 8 9),(13376,.late 3 10)],0x10000001045a0dc010000000f780584010000000ec6f01c010000000d483f5c010000000bcee2bce10000000c6ce0a7e10000000b02c6284100000008c6d8fb2100000007dc38278100000006a28b0621000000057b9bf7a100000005becf396100000004a1ce29810000000475d7db01000000033a5a5cc100000002f0b55ca100000002030b914100000001d31573c1000000009bb70701000000009ba765c1000000000000000,0x48000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,159],⟨[0,1,2],[3,5]⟩⟩,[(12944,.vote 6 7),(19346,.nested 6 7),(9673,.successor 7),(24182,.late 3 9),(33855,.late 3 10)],0x1000000367bcc798100000032ffb17aa10000002fff58ca810000002982e51b8100000024ef5c82810000002297beec410000001dba69fdc1000000176c0e3c01000000120459b8010000001dba69fdc10000001852b74e81000000120459b8010000000d83434a0100000012eaff2101000000081b8ec6010000000d834c71c10000000567b48401000000120464b4810000000d834c71c1000000081b8ec6010000000567b484010000000567bbd701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,191],⟨[0,1,2],[3,5]⟩⟩,[(11384,.vote 6 7),(19693,.nested 6 7),(9846,.successor 7),(24616,.late 3 9),(34462,.late 3 10)],0x10000003775e6f6c100000033e9cb928100000030dbaac4c10000002a416e92c10000002598dd744100000023368597210000001e42d69ce100000018357d9e010000001257100901000000205330caa100000018c27236410000001341e2c8010000000dc158d8010000001341c925810000000840c042010000000dc15d6be1000000058089f0010000000dc15d6be1000000058089f00100000005808d9981000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,63,223],⟨[0,1,2],[3,5]⟩⟩,[(54416,.vote 6 7),(19971,.late 3 9),(23732,.late 3 10),(1880,.slope 8 9)],0x10000002889fa350100000025ea34576100000023a79fe0010000001ec5458b010000001a0c98a50100000019a4670f8100000014c20cba8100000014a3ba47010000000fee34ff0100000014a3ba47010000000fee34ff010000000f948ae5010000000baf6a00810000000c35f424010000000753927c010000000753927c0100000004e261a80100000007537c830100000004e2530201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,255],⟨[0,1,2],[3,5]⟩⟩,[(53152,.vote 6 7),(20142,.late 3 9),(24518,.late 3 10),(2188,.slope 8 9)],0x1000000296d2ec20100000026beb30a81000000246f7326010000001f71b78a010000001a9e9340010000001a3418f30100000015365d57010000001578d38001000000103ac70c010000001578d38001000000103ac70c0100000010db9128010000000bddd58c010000000c7a550601000000077c996a01000000077c996a0100000004fdbb9c0100000004fdbb9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,319],⟨[0,1,2],[3,5]⟩⟩,[(9998,.gap 6 8),(21492,.wait 7 8 7),(13510,.late 3 7),(54999,.late 3 10)],0x100000039ca76424100000035ad6354610000003222675b410000002a7a587441000000230bf6cec100000027d9bf6541000000206b5dbfc10000001889a8bb0100000015e90fac010000001889a9780100000015e91069010000000e0753e2010000000b66bad3010000002234036b8100000015ef412e4100000015ef421a810000000c4b116a010000000d22d7bfc1000000054122bb010000000541237801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,383],⟨[0,1,2],[3,5]⟩⟩,[(2012,.vote 7 8),(1172,.successor 5),(31882,.both 7 8),(64935,.late 3 10)],0x10000003c82866fa1000000389c6368010000003540b84aa10000002e207221a10000002700270ac10000002a5987eb9100000023bf57d6d1000000220819b6610000001e34db89c100000017b364b48100000014729f5c5100000012bb5760210000000ee8230f4100000026158935610000001bb47fd0d100000015c56a6f010000000e839c4a0100000007a6639041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,447],⟨[0,1,2],[3,5]⟩⟩,[(9201,.nested 6 7),(4601,.successor 7),(35048,.late 3 7),(51150,.late 3 10)],0x10000004af32491c100000045c62a63810000004150ff8fc100000037aeda8dc10000002ed227cf81000000327b0fd541000000299e5d17010000001a02f9440100000014cf2e8b81000000299e3c218100000022ae89e24100000014cf1c3c010000000f9b552d0100000022ae9af9410000000f9b63d3010000001a02e7dee10000000a678e1e010000000a6791c781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63,511],⟨[0,1,2],[3,5]⟩⟩,[(19178,.vote 6 7),(9570,.nested 6 7),(35626,.late 3 10),(35626,.late 5 10)],0x1000000495df3f6c1000000495df3f6c1000000438b0920810000003b947fe48100000033edd2624100000033872598010000002bd50f8d81000000249b47da010000001d2da501010000002bd36e12810000002331c4dac10000001fda24f00100000017e39bb40100000023bc4cb8c100000015c00228010000001a901ba3010000000fed127801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,3],⟨[0,1,2],[5]⟩⟩,[(3956,.height 5),(27889,.vote 8 9),(7372,.both 5 6),(9496,.nested 7 9),(14960,.nested 8 9),(36327,.late 5 10)],0x10000002666fa5fa1000000273786b3410000002365f178410000001e460443010000001997ea3a2100000015ae2da00100000011d2592ac100000016306edd410000000f2cb26c0100000011d255b2010000000b605e88810000000f2caf8761000000097c8cfc010000000bf080ca4100000006a216b18100000006a213cce100000002a7439a01000000183a23b1a1000000168cbc974100000012c0712f010000000f5b02fa210000000c64c1050100000009dc8e5cc10000000e3aa40f41000000088a896b0100000009dc8ae40100000004be358781000000088a868661000000042e05c80100000006a2017d6100000002a734f40100000002a732a381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,5],⟨[0,1,2],[3]⟩⟩,[(29962,.both 5 6),(5792,.wait 7 8 7),(31886,.nested 8 9),(32361,.late 3 10)],0x100000019c29aa28100000019994e39210000001708d09a0100000012c5e5fea1000000128313edf100000009440aff610000000869e3ce01000000166a846a910000000ac3cc8f010000000e2fd51641000000057b62f2c100000012c5112c9100000007d39a5d010000000a5701964100000001a0de1c010000000766cf6441000000001b2e020100000018f63a2d210000001673538f01000000123dfff4a1000000120e89008100000008d752f761000000080ac2c701000000160b6363910000000a724289010000000dd0b40f4100000005376fedc100000012811e2791000000079d3e59010000000a05779041000000016a8218010000000730736041000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,7],⟨[0,1,2],[3,5]⟩⟩,[(31770,.both 5 6),(5057,.wait 7 8 7),(31033,.nested 8 9),(32140,.late 3 10)],0x100000018c06a056100000016d2613ce10000001606d8c02100000011d427fc8100000011dcbdccc100000008638b78c100000007cb5f5b0100000016e936d7110000000ac154af010000000e2e601f81000000055983438100000013929b0eb10000000808f9b1810000000ad68cfbc100000001bb3139c1000000081e31fe41000000003f57d20100000014aa75bd21000000109770e28100000010bfb29bc100000007662c30c100000006edabfc01000000160b8378110000000a034d39010000000d50acc08100000004bb27b68100000012f43f81b1000000078a4a0d810000000a188585c1000000013c8195c1000000079f825a41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,15],⟨[0,1,2],[3,5]⟩⟩,[(8640,.vote 8 9),(14394,.both 5 6),(23031,.nested 8 9),(15452,.late 3 8),(38483,.late 3 10)],0x100000030c0bc23710000002d83aec0d10000002ab9a4667100000025758c67d10000002004a087e10000001bb678cfe100000017622f19210000001e5ffa582100000014fec577a100000017622e58f10000000f4e4a490100000014fec4b7710000000d57a584810000000f8ac38d6100000008a26d240100000008a26c63d100000003742ba80100000018d0e42941000000147c9a98f100000010b7b168010000000d800a00e100000014037760210000000c5c5853a10000000d80091a4100000006abdd25010000000c5c579371000000066f4e348100000008a26c63d100000003742ba80100000003742b0e41000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,95,31],⟨[0,1,2],[3,5]⟩⟩,[(3052,.vote 5 6),(17239,.vote 8 9),(13134,.both 5 6),(6084,.successor 6),(16147,.nested 8 9),(14099,.late 3 8),(30245,.late 3 10)],0x10000002a236cabe10000002779cc6ee1000000252ebb83e10000002055a8c9410000001d91bc11110000001635099e8100000013f549c42100000017a28e9ae10000000fc1aab6a100000014a3f477410000000c9ae39a810000000fc1b11a9100000009742ea6810000000e2e53232100000007e0ce7d8100000007e0d4e1710000000326b1ac0100000011553145510000000a8134c0210000000e2e7996e100000007e0ee88a10000000b07aea08100000004ba276c8100000007e0f4ec910000000326cb4e8100000007e0e730f10000000326c052010000000326c56ec1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,47],⟨[0,1,2],[3,5]⟩⟩,[(40412,.vote 5 6),(29449,.vote 8 9),(404,.successor 6),(2472,.both 7 8),(8514,.both 8 9),(3791,.late 3 8),(14959,.late 3 10)],0x1000000129fc0ede1000000117f8a94a100000010874fd3e10000000e6edeb9e10000000c45168bd10000000ba4b67ce1000000098b1fc7c100000007fe3cd0b1000000078d75983100000008fe5c8941000000061cbb8741000000051cae5ee10000000499ffcec100000004e5219f0100000003c6b3aa51000000023b151ca1000000019497dd41000000061ca2f68100000004cd5830010000000399f9ef1100000002293fde210000000170d014410000000170c4ab01000000000000000,0x204100800000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,63],⟨[0,1,2],[3,5]⟩⟩,[(39613,.vote 5 6),(23973,.vote 8 9),(615,.successor 6),(5326,.both 7 8),(11403,.both 8 9),(975,.late 3 8),(18095,.late 3 10)],0x1000000133d4b942100000012182a02e1000000111bb2ba210000000efa19e0210000000cdafd23e10000000bf5e016310000000a090d5a81000000085209bf2100000007f27e62e1000000097165e30100000006738f330100000005542c269100000004dca63661000000051c68b66100000003f9473ec100000002565b97f100000001aee07fe100000004fc6bdae100000003bd4d2331000000023e5df351000000017ee536a1000000017ef218c1000000000000000,0x8200000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,95],⟨[0,1,2],[3,5]⟩⟩,[(24726,.vote 5 6),(19916,.both 5 6),(18453,.late 3 8),(18453,.late 3 9),(18453,.late 3 10)],0x10000002d1e8d054100000029cb9c1ca100000026eeb7984100000020e8c38d010000001ba0bd8ba1000000165bbf6141000000128f987a010000001e044dd1a1000000128f804701000000133711e7810000000a4fc52481000000138ab66b410000000a4fb90b01000000138ab66b410000000a4fb90b010000000b2110d3e1000000041fe39e01000000138ab66b410000000a4fb90b010000000b2110d3e1000000041fe39e010000000b2110d3e1000000041fe39e0100000004c75d0b81000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,127],⟨[0,1,2],[3,5]⟩⟩,[(52526,.vote 5 6),(10307,.vote 8 9),(3021,.both 5 6),(11382,.late 3 8),(11382,.late 3 9),(11382,.late 3 10)],0x10000001fc6d6e5310000001db9f862710000001bf5ea1f31000000182b57a4c10000001454a74e3100000012d6158cc10000000f61f189510000000fcdfaa2d10000000cb86a94010000000ebcf3ef61000000098cf9b9210000000a5aa0d84100000007a1d98c01000000095370d351000000065c354a01000000048a7e4b21000000028b488401000000065c354a01000000028b488401000000028b488401000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,159],⟨[0,1,2],[3,5]⟩⟩,[(12519,.vote 5 7),(21870,.gap 5 7),(10935,.successor 7),(21870,.late 3 9),(32806,.late 3 10)],0x10000003011d016010000002cc95ed28100000029f5851a0100000023d93a1e01000000216783030100000017a0a42601000000152ee829010000001ae2ef4001000000104b79f3010000001ae2d59d81000000104b75110100000015ff6ff3010000000c3899a181000000111c154501000000075533f7010000000c3899a18100000004e377fa01000000104b5f180100000007551dfe010000000c3887520100000004e369540100000004e3695401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,191],⟨[0,1,2],[3,5]⟩⟩,[(26041,.vote 5 6),(36412,.vote 6 7),(18774,.late 3 9),(18774,.late 3 10)],0x1000000278275c20100000025414c2d81000000235033fe010000001f1df23a010000001b46ab7a01000000171469b60100000012e227f20100000010c90710010000000dfcdb380100000012e227f2010000000dfcdb38010000000dfcdb38010000000a7da46a010000000864838801000000064b62a601000000064b62a601000000043241c401000000064b62a601000000043241c401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,223],⟨[0,1,2],[3,5]⟩⟩,[(31954,.wait 5 6 5),(34023,.late 3 9),(34023,.late 3 10)],0x10000003bad76e5c1000000379781e6810000003412a71bc10000002ccd98178100000028c4fe63810000001cec76f80100000018e3dd44010000002a15dc3fe100000019595f4c01000000235a8c368100000013796b1701000000228853f141000000130307790100000019a90c30410000000b6837af0100000013456ce1e1000000079acfca0100000013456ce1e1000000079acfca0100000007cfedb781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,255],⟨[0,1,2],[3,5]⟩⟩,[(24216,.vote 5 6),(25261,.both 5 6),(25261,.late 3 9),(25261,.late 3 10)],0x10000002bf96c32c100000028f0d52b010000002653fa04c100000020e3a698510000001eb049c601000000152e84b9310000001290ea63c10000001f92c0e0e100000012d22744010000001aa73a58610000000e87daf62100000019e4743d510000000e1d9d730100000012de7ff96100000008782b45010000000e87daf62100000005a5722e0100000005a5722e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,351],⟨[0,1,2],[3,5]⟩⟩,[(1699,.vote 5 6),(24132,.both 5 6),(11179,.successor 6),(25905,.late 3 8),(37084,.late 3 10)],0x10000003636d73cc1000000326e9dd4e10000002f2cb605c1000000285553ca0100000023fd9e05e10000001b4e1c8cc10000001868fbce010000002118830ca100000014f76e800100000018690616810000000cd4689f8100000014f77decc100000009ef471a010000001dcde4bac1000000119953098100000011995fe4210000000849f6a8010000000e79ca49a100000005ca4bc60100000005ca560e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,383],⟨[0,1,2],[3,5]⟩⟩,[(13688,.vote 5 6),(27898,.wait 7 8 7),(58413,.late 3 10)],0x100000037475b630100000033c578cf2100000030c025cc010000002a38f0350100000023840c11e100000024a2d437c10000001e667ce1810000001ff59268810000001ae47bf54100000017946a440100000010c255320100000012516ab9010000000d594aa901000000222ae06b4100000018d89d3e610000001395a0c5010000000d0e6b2e0100000006d2129d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,479],⟨[0,1,2],[3,5]⟩⟩,[(23694,.height 5),(17005,.wait 5 6 5),(59300,.late 3 10)],0x100000046b55760610000004325d266e10000003d6edd2a6100000034560596c10000002f9bf3c1c1000000216dcbe6010000001cb3ba11010000003005efdcd10000001a8258b001000000299d89b2c100000016b5500201000000267af2562100000013e1c28401000000267af2562100000013e1c284010000001c6292f6710000000d412c580100000009741606c1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,95,511],⟨[0,1,2],[3,5]⟩⟩,[(16264,.vote 5 6),(9915,.wait 5 6 5),(36910,.late 3 10),(36910,.late 5 10)],0x10000004b79c647a10000004b79c647a100000045711f76e10000003d4bb95b81000000366c3289b10000002dce798a0100000026aa2357010000002ce2df30e100000021000750010000002def9b93e10000001ec8b00e010000002407b9b01100000018c0057c010000002407b9b01100000018c0057c010000001b2c942f41000000108003a801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,3],⟨[0,1,2],[5]⟩⟩,[(1299,.vote 8 9),(8581,.wait 7 8 7),(44805,.nested 8 9),(45314,.late 5 10)],0x10000002c0e96a3410000002c462f1281000000287635d44100000022254bc6810000001bf3160d410000001bc5078e81000000158b24c021000000158b24c0210000000f23337301000000158ac3c901000000102f5ada41000000102f5ada410000000ad3f1eb81000000025350d8c1000000001d200e010000002b6e66564100000027e4958e4100000021a23b87810000001b7e95d5410000001b508756810000001525348f210000001525348f210000000ecbd349010000001533639f010000000fe68ab7410000000fe68ab7410000000a99b1cf81000000021910bcc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,5],⟨[0,1,2],[3]⟩⟩,[(6710,.wait 7 8 7),(46348,.nested 8 9),(46942,.late 3 10)],0x10000002d4aa4ef810000002d1018dc410000002957212e8100000022cc99fb810000001c5a153f810000001c36118d0100000015bd8c334100000015bd8c33410000000f21032701000000174c33f0010000001181a63f010000001181a63f010000000bb7188e0100000001e7f10e810000000021fd2c010000002c55286a4100000028ad2f52810000002233a6b5810000001bd2208f810000001bae1cdd01000000154696194100000015469619410000000ebb0ba30100000016e63c6c01000000112cad5101000000112cad51010000000b731e360100000001a3f6b681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,7],⟨[0,1,2],[3,5]⟩⟩,[(6367,.wait 7 8 7),(45870,.nested 8 9),(47763,.late 3 10)],0x10000002e5ab58cc10000002b7c8758a10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,15],⟨[0,1,2],[3,5]⟩⟩,[(7655,.wait 7 8 7),(44973,.nested 8 9),(47372,.late 3 10)],0x10000002d3e63aa410000002a663811c100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,31],⟨[0,1,2],[3,5]⟩⟩,[(9082,.wait 7 8 7),(43280,.nested 8 9),(47638,.late 3 10)],0x10000002cbd44e9e100000029e10297a1000000276a55c7e1000000221766a5e10000001e81b6d4e10000001be5d7db6100000017e0d8362100000017e0d83621000000113ff99761000000170c006401000000118757c401000000118757c4010000000c02af240100000003fe3c59e100000000f95de4010000001ac92ab08100000014a4fb03c100000014a4fb03c10000000e80cb5701000000141fe6b8010000000f17ed0a010000000f17ed0a010000000a0ff35c0100000002386bfd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,47],⟨[0,1,2],[3,5]⟩⟩,[(2674,.vote 7 8),(60291,.vote 8 9),(4504,.wait 7 8 7),(7545,.nested 8 9),(24986,.late 3 10)],0x10000001a5018998100000018d00739c100000017853dab8100000014ba62bd8100000011ce15dce1000000129eea72810000000faa2e82c10000000f2c42cb010000000cf28108e10000000d5ee8f4210000000b65dd44410000000af9eea6c100000008e5e74f810000000619c5ba0100000003e5fb660100000004dc7caf8100000003dabe72c100000003338c89e100000001a6e8c5410000000119f083810000000119e52a01000000000000000,0x18000000001000000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,63],⟨[0,1,2],[3,5]⟩⟩,[(9994,.vote 7 8),(65785,.vote 8 9),(81,.wait 7 8 7),(135,.nested 8 9),(24005,.late 3 10)],0x10000001b837e0c410000001a1280f76100000018d4b42d410000001625ea4e410000001377416ee100000013774dbbc100000010c9b2b3e100000010c7c451610000000e19b9fdc100000010092f6de10000000d5e299bc10000000d5c3b39410000000ab0b9ce81000000055ffdd7810000000555da340100000000119f5201000000000f1c9ec100000000078819c10000000005056681000000000511d1c1000000000000000,0xc0aa80200c00a0400,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,95],⟨[0,1,2],[3,5]⟩⟩,[(49798,.vote 5 6),(6579,.vote 8 9),(3239,.both 5 6),(8974,.nested 8 9),(11218,.late 3 8),(20192,.late 3 10)],0x10000001d160de4d10000001b333db4110000001993682ed10000001617921f810000001293712de100000011a25f5c410000000e833471f100000010b7194c010000000c62d7d7010000000d537cef6100000008b4d914a10000000abc2f1271000000075f0d53c10000000644bf6e010000000281e62c010000000943bb00710000000644b646410000000489c3dce10000000281ded9010000000281e62c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,3],⟨[0,1,2],[5]⟩⟩,[(1140,.vote 9 10),(6400,.gap 7 9),(25163,.nested 8 9),(33381,.nested 9 10),(33916,.late 5 11)],0x1000000247f8f268100000024ab5fb98100000021cfc9f5410000001d16af5181000000185d94adc1000000185d94adc100000013a47a0a0100000013a47a0a010000000f9f5a3a81000000133d3ac3c10000000f3b3b20010000000f3b3b20010000000bed36508100000004ed3a73610000000282c58f810000000a400f08810000000745061e8100000001ab6fd401000000001e9cea0100000023c7e1aa8100000021276aee410000001c7d9ebf8100000017d3d290c100000017d3d290c1000000132a066201000000132a0662010000000f3435078100000012c44b4ac10000000ed19a1c010000000ed19a1c010000000b92e3c18100000004a0b22a6100000002458bbb8100000009e4384a810000000707cc4a81000000016e360001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,5],⟨[0,1,2],[3]⟩⟩,[(4971,.gap 7 9),(28801,.nested 8 9),(32778,.nested 9 10),(33450,.late 3 11)],0x1000000235405c6810000002326beafc1000000208174f8010000001bd9ff8a8100000017328a1d0100000017328a1d01000000128b14af81000000128b14af810000000eb19f76c1000000131bdeb9c10000000f02a1fd410000000f02a1fd410000000bb765758100000003c6b4324100000001e8eb93010000000ab84013810000000858e98f81000000016958e201000000002673c0010000002240082fc10000001fadf858010000001b19bcca810000001685813d010000001685813d0100000011f145af8100000011f145af810000000e2b0a56c100000012820fb9c10000000e7c0cdd410000000e7c0cdd410000000b440a3581000000036692d241000000019c0413010000000a44e4d381000000080c020f81000000011c716201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,7],⟨[0,1,2],[3,5]⟩⟩,[(5385,.gap 7 9),(28054,.nested 8 9),(32362,.nested 9 10),(34199,.late 3 11)],0x1000000248cb254c1000000227f03432100000021a1b9f7410000001ce7d06ac1000000182de6de41000000182de6de410000001373fd51c10000001373fd51c10000000f82bc2dc100000013ab961b810000000f8bbd7a010000000f8bbd7a010000000c348d4101000000047d9843c100000002638b2d010000000b7861de0100000008a8ce710100000002048ec50100000000691d2e010000001f5f997a410000001ada3e84c10000001654e38f410000001654e38f4100000011cf8899c100000011cf8899c10000000e12d60cc100000012072163810000000e1bd759010000000e1bd759010000000af935b7010000000376cf50c1000000019150d1010000000a3ed7c10100000007d6941501000000013421d601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,15],⟨[0,1,2],[3,5]⟩⟩,[(5341,.gap 7 9),(28119,.nested 8 9),(32392,.nested 9 10),(34148,.late 3 11)],0x1000000238ec7e3c10000002181e182410000001fbdcc77c10000001cd48091c1000000181bd59fc1000000181bd59fc100000013632aadc100000013632aadc10000000f739f290100000013a3c86d410000000f83ec22410000000f83ec22410000000c2d2f448100000004700a6a81000000025b37d4010000000b6be4d88100000008a42f948100000001fa929e0100000000647aa8010000001ade1b49c10000001657adabc10000001657adabc100000011d1400dc100000011d1400dc10000000e13f1dd010000001211ddcd410000000e243ed6410000000e243ed6410000000affbf4c810000000374d7c68100000001924284010000000a3e74e08100000007db3a448100000001319d4e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,31],⟨[0,1,2],[3,5]⟩⟩,[(5391,.gap 7 9),(28126,.nested 8 9),(32439,.nested 9 10),(34043,.late 3 11)],0x10000002233be0821000000202874d5010000001e65c3a7210000001a97c9462100000017ff2bac21000000162f2081a100000013492bb5e100000013492bb5e10000000f5c57fe21000000138224fa010000000f6661e0c10000000f6661e0c10000000c13cb0601000000045dff94a10000000249ec56810000000b58062d0100000008934aa10100000001ec09ea01000000005bc81801000000166227402100000011da0b55e100000011da0b55e10000000e1b1baa210000001213049a010000000e25258cc10000000e25258cc10000000b0072be0100000003788b58a100000001925c26810000000a44ade50100000007dbba7101000000013479ba01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,47],⟨[0,1,2],[3,5]⟩⟩,[(16916,.vote 8 9),(18223,.vote 9 10),(11280,.nested 9 10),(14100,.late 3 8),(14100,.late 3 9),(25380,.late 3 11)],0x10000003788f239b1000000345159c931000000318c0295b10000002b8f12f1b100000025404df20100000026af66ff010000002061c90f010000001fac40e4010000001a7904fe010000001b42b8bc01000000175236060100000016b0d96e010000001297ff92010000000fc20ad80100000009746ce8010000000e2ea35c0100000007e1056c0100000007e1056c010000000326cef80100000018afffec0100000013f5c978010000000fc20ad8010000000c9b3be00100000009746ce80100000007e1056c010000000326cef80100000007e1056c010000000326cef8010000000326cef801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,63],⟨[0,1,2],[3,5]⟩⟩,[(20352,.vote 8 9),(16151,.vote 9 10),(11043,.nested 9 10),(13804,.late 3 8),(13804,.late 3 9),(24847,.late 3 11)],0x1000000365c07feb10000003335ba7f11000000307f4819b10000002aa28834b100000024860df7c1000000256fb93a410000001fe1f5ab810000001f29a8e2410000001a39de9c410000001aff5573e10000001723ff9441000000168606e7c1000000128332dd010000000f6d5694210000000941996e810000000de26ba40100000007b6ad940100000007b6ad94010000000315df0801000000138a798b810000000f6d5200410000000c5772f841000000094195c50100000007b6a900210000000315db5e8100000007b6ad94010000000315df08010000000315df0801000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,95],⟨[0,1,2],[3,5]⟩⟩,[(19700,.vote 8 9),(19960,.vote 9 10),(10494,.nested 9 10),(13117,.late 3 8),(13117,.late 3 9),(23611,.late 3 11)],0x1000000338c594511000000308e2a46310000002dfa459611000000286831e71100000022b4dadb91000000232ed1d9810000001d9cbe2a810000001e4be15f0100000018ebd6868100000019a77c3ec1000000156728cb8100000015fd46f88100000011976bfa010000000ea8d6edc100000008cbb5fd010000000d3185ff01000000075466e301000000075466e30100000002ee8f8e010000001291a327010000000ea8e015810000000bba50878100000008cbbd50010000000754700ac100000002ee96e101000000075466e30100000002ee8f8e0100000002ee8f8e01000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,127],⟨[0,1,2],[3,5]⟩⟩,[(18846,.vote 8 9),(13244,.vote 9 10),(8484,.nested 8 9),(16605,.nested 9 10),(12273,.late 3 8),(1669,.late 3 9),(28879,.late 3 11)],0x10000002d5a904c910000002ac85927b1000000289171ed9100000023c8538e910000001ecf2669a10000001f7f5c94c10000001ab63e35c10000001ab63e35c100000017516e70410000001696436641000000132c472a41000000132c472a410000001075be43010000000db76c4161000000083adf21810000000c585f2d0100000006dbcf4e0100000006dbbcfe8100000002be52ec010000000db74c3641000000083ac57f0100000006db9cf36100000002be39498100000006dbbcfe8100000002be52ec0100000002be444601000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,159],⟨[0,1,2],[3,5]⟩⟩,[(2040,.vote 5 6),(24689,.vote 8 9),(14652,.vote 9 10),(13026,.nested 8 9),(29309,.late 3 10),(16283,.late 3 11)],0x100000030ff56f8810000002e4287c7810000002be6f1308100000026ce8b688100000021d3545481000000217bc838810000001c636270810000001c6362708100000017a827fa010000001fbb5954e10000001a91862f810000001a91862f8100000015d64bb9010000000cbd05c7010000000aeb2986010000000c21b15f810000000919441d41000000057594c30100000003a3b882010000001172960b810000000dd48068810000000dd48068810000000aeb22330100000003a3b8820100000003a3b12f01000000000000000,0x480,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,191],⟨[0,1,2],[3,5]⟩⟩,[(26026,.vote 8 9),(14986,.vote 9 10),(13067,.nested 8 9),(29402,.late 3 10),(16520,.late 3 11)],0x1000000312c3c80410000002e6a5abd810000002c0a65ba4100000026e88ef44100000021c6b82e4100000021c6b82e410000001ca4e168410000001ca4e1684100000017e08106810000001fee1416410000001acc3d50410000001acc3d50410000001607dcee810000000ce1e6b2010000000b09429a010000000c3ef437c1000000092de221210000000589ec480100000003b14830010000000ddfc0a8410000000af4045e8100000003a6b23a0100000003a69fea81000000000000000,0x480,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,223],⟨[0,1,2],[3,5]⟩⟩,[(16877,.vote 8 9),(1576,.vote 9 10),(30537,.both 5 6),(17003,.late 3 9),(17003,.late 3 10),(17003,.late 3 11)],0x1000000300ddd4bc10000002cfdc9e4610000002a5a7c38c100000024e7522211000000235e41af01000000190022037100000016f6a397c100000024c27d3f2100000017bb56dd810000001f4ff39ee100000012e85587a100000021257ddb110000001387ddd2010000000cd827940100000009c3eee9010000000cab109c0100000009804c750100000005b361130100000003cceb6201000000168772d6a10000000b66c2260100000003cceb620100000003cceb6201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,255],⟨[0,1,2],[3,5]⟩⟩,[(27210,.vote 8 9),(16013,.vote 9 10),(12617,.nested 8 9),(28388,.late 3 10),(15771,.late 3 11)],0x10000002f3c856cc10000002c95bd2c210000002a4d1f3fc1000000255db912c1000000206e52e5c1000000206e52e5c10000001b7eecb8c10000001b7eecb8c100000016e9c4f6810000001eab1ca4c100000019bbb677c100000019bbb677c100000015268eb5810000000c567bc7010000000a934586010000000bc019da4100000008d013d8e10000000549a2c30100000003866c82010000000a93492f8100000003866c82010000000386702b81000000000000000,0x1280,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,383],⟨[0,1,2],[3,5]⟩⟩,[(69028,.vote 5 6),(5738,.vote 7 8),(5973,.wait 7 8 7),(6533,.late 3 10),(12728,.late 3 11)],0x1000000141c29db8100000012f418b1a100000011f51a14810000000fce0a4d810000000d9d32b4f10000000ce8d983c10000000ad1d142210000000ad1d1422100000008d908a5710000000a4dbaca010000000755625a010000000755625a0100000005d936220100000008a5f092210000000561a7718100000005e70934c100000002eeacda010000000561ac56f100000002d84d500100000003a69280710000000175d23e010000000175d628c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,511],⟨[0,1,2],[3,5]⟩⟩,[(76977,.vote 5 6),(239,.vote 8 9),(5136,.late 3 10),(17649,.late 3 11)],0x10000001a9cb99e01000000193e7d4ea10000001810d74b010000001584f4f80100000012f912a501000000106d3052010000000de14dff010000000de14dff010000000b556bac01000000106d3052010000000b556bac010000000b556bac0100000008c989590100000008c9895901000000063da7060100000007e3c48c0100000005ead3690100000005ead3690100000003f1e246010000000125e26001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,639],⟨[0,1,2],[3,5]⟩⟩,[(9484,.nested 8 9),(4742,.successor 9),(30962,.late 3 8),(19107,.late 3 9),(35704,.late 3 11)],0x1000000527443d2010000004d4dd20a2100000048de479b010000003f484b6401000000357278670100000037057bca010000002d6f7f93010000002d6f7f93010000002610211201000000228656bf010000001c662efe010000001c662efe01000000171188680100000017118868010000000a617d62010000001f24782601000000114d264e01000000114d264e0100000006eba8ec01000000114d264e0100000006eba8ec0100000006eba8ec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,767],⟨[0,1,2],[3,5]⟩⟩,[(587,.height 10),(50000,.late 3 9),(49413,.late 3 11)],0x1000000649534e0010000005e9d18e52100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000003b9aca0001000000306dc42001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,895],⟨[0,1,2],[3,5]⟩⟩,[(9389,.gap 7 9),(35917,.late 3 8),(54694,.late 3 11)],0x100000052960ef1810000004d253f59610000004875a828810000003e55415f810000003434da9681000000394511a4810000002f24aadb810000002f24aadb810000002a147b20810000001ff40d04810000001ae3dd49810000001ae3dd498100000015d3ad8e8100000023277da101000000103d2e4801000000259a462c0100000012566c76010000001bf08eb0010000000c399da4010000000a206e1c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127,1023],⟨[0,1,2],[3,5]⟩⟩,[(745,.height 4),(49628,.late 3 11),(49628,.late 5 11)],0x10000006c4ddea8a10000006c4ddea8a1000000641baa8c2100000058ee9d59210000004da62898010000004dd0c9ae01000000428e6bf001000000428e6bf0010000003776af4801000000428e6bf0010000003776af48010000003776af48010000002c5ef2a0010000002c5ef2a001000000214735f8010000002c5ef2a001000000214735f801000000214735f801000000162f795001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,159],⟨[0,1,2],[3,5]⟩⟩,[(51985,.vote 6 7),(24007,.late 3 9),(24007,.late 3 10)],0x10000002d9c60d5010000002aba56edc1000000283eafcb0100000022e0fec1010000001d834db7010000001d834db70100000018259cad010000001740a9d60100000011e2f8cc010000001576c4280100000011e2f8cc0100000011e2f8cc010000000d6a3a9901000000080c898f01000000055db10a010000000abb621401000000080c898f01000000080c898f01000000055db10a01000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,191],⟨[0,1,2],[3,5]⟩⟩,[(54642,.vote 6 7),(22679,.late 3 9),(22679,.late 3 10)],0x10000002b16794501000000285d42e1c10000002604c55b0100000020f31171010000001be15d87010000001be15d870100000016cfa99d01000000164de46c0100000010e5ad0c01000000164de46c0100000010e5ad0c0100000011bdf5b3010000000cac41c901000000079a8ddf010000000511b3ea01000000079a8ddf010000000511b3ea01000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,223],⟨[0,1,2],[3,5]⟩⟩,[(32099,.vote 5 6),(4889,.vote 6 7),(478,.vote 8 9),(20845,.both 5 6),(20845,.late 3 9),(20845,.late 3 10)],0x10000002501b7e8c10000002280e351010000002058f53ac10000001bdc080a510000001a0b272c010000001232d7b331000000100a4bd9c100000019f7d9b8210000000f958b3e010000001612f077610000000c1215252100000015790d7d510000000bba6a2a0100000006fd24050100000004a8c2ae010000000bfd91ae2100000004a8c2ae01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,255],⟨[0,1,2],[3,5]⟩⟩,[(61689,.vote 6 7),(9610,.late 3 9),(22337,.late 3 10),(6363,.slope 8 9)],0x10000001e5922ed010000001c6e119be10000001ac7201c0100000017351d4b0100000013a31a7a0100000013a31a7a01000000101117a9010000000e498f73010000000ab74d28010000000e49eeaa010000000ab7ebd9010000000ab7ebd9010000000725e90801000000055b0f360100000003920a24010000000391fb7e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,127,383],⟨[0,1,2],[3,5]⟩⟩,[(58004,.vote 5 6),(8456,.vote 6 7),(6833,.vote 7 8),(8633,.wait 7 8 7),(18075,.late 3 10)],0x100000013f0aaae8100000012dad47f6100000011eb896d810000000fe6682c810000000dd3240eb10000000d4812acd10000000b5a1c64b100000009682386c1000000085a0040c1000000074bd19f01000000052f8b1301000000052f8b1301000000042167cd0100000007b0398431000000040a428201000000021c51e7c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,511],⟨[0,1,2],[3,5]⟩⟩,[(62912,.vote 5 6),(3927,.successor 1),(3927,.nested 6 7),(29235,.late 3 10)],0x10000001f35b154010000001f35b8b7e10000001c61a0000100000019fde8e101000000170dc0ffc1000000137511cf01000000104cbcd3410000000f050b0e010000000bf8cc9f8100000015cc483f010000000e2a8fa8810000000d11ae240100000009cd429b0100000008ec8e31010000000688d71201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,159],⟨[0,1,2],[3,5]⟩⟩,[(7380,.gap 5 7),(20582,.nested 6 7),(13981,.successor 7),(18348,.late 3 6),(39709,.late 3 9)],0x10000002e9901af010000002b1c97fca1000000281bfb8401000000219ef559010000001fa0e3584100000014a4e90301000000132b2f0381000000132b3a000100000008a040800100000019e0b683810000000e606258410000000e606b800100000005c02b00010000000e6062584100000005c023ad0100000005c02b0001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,191],⟨[0,1,2],[3,5]⟩⟩,[(26942,.nested 6 7),(13471,.successor 7),(6219,.late 3 7),(53368,.late 3 9)],0x10000003563f35c8100000031d00506610000002ebb27238100000028125aea8100000023abab85010000002220641d010000001db9b4b78100000011d5d96c010000000d606311010000001db9b4b781000000164b469f410000000d6063110100000008eaecb60100000008eae56301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,223],⟨[0,1,2],[3,5]⟩⟩,[(33171,.gap 5 7),(244,.late 3 6),(66585,.late 3 9)],0x1000000361b6d938100000032182d8ba10000002ea36f5c81000000272b712581000000236f75b381000000183b74b781000000147f7945810000001dd6ac7d010000000ee8f9ff01000000267d13b20100000016530951010000001bf08eb0010000000ee20636010000000778058a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,255],⟨[0,1,2],[3,5]⟩⟩,[(42463,.vote 6 7),(6813,.nested 6 7),(25362,.late 3 9),(25362,.late 5 9)],0x10000002fc89b4f810000002fc89b4f810000002ba33a984100000025f800ec41000000207d823a0100000020ae3d33c10000001b33be818100000014c598ee810000000f7bd53601000000190e07e1e100000012e8fac5810000001101ad04010000000b56735801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,3],⟨[0,1,2],[5]⟩⟩,[(40877,.vote 6 8),(632,.nested 4 5),(711,.successor 5),(10741,.both 6 7),(17754,.nested 7 8),(29285,.late 5 9)],0x100000019df0944f10000001aa3365ed100000017dc592b5100000014305f9fd10000001052a8a8610000001052ae7e710000000ce2eedc9100000008974a7141000000067172da610000000a4f389a1100000007bb658a210000000293cf22010000000e45e9c9810000000d8d2140e10000000b2b0f466100000008973ea7710000000897411871000000067169079100000003dda7c8910000000293bff32100000003ddb2c5110000000293c74621000000000000000,0x5000100000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,5],⟨[0,1,2],[3]⟩⟩,[(29711,.vote 6 8),(751,.nested 4 5),(845,.successor 5),(12770,.both 6 7),(21107,.nested 7 8),(34816,.late 3 9)],0x10000001fab1a7e610000001ec1dfa2e10000001c5dfa90a100000018007694a10000001367d949810000001367ea76610000000f52076dc10000000a36a33dc100000007a8f845310000000c41b717210000000931485b4100000003106f6e0100000010f7fb60c1000000101c4e05810000000d4701c0810000000a369a57a10000000a369c2c6100000007a8f0dac1000000049888b6610000000310572fc10000000498a084210000000310697f41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,7],⟨[0,1,2],[3,5]⟩⟩,[(24303,.vote 6 8),(385,.nested 4 5),(6540,.both 6 7),(7513,.nested 6 8),(18668,.nested 7 8),(42592,.late 3 9)],0x1000000265f2d78c100000023d07b74c10000002257df30810000001cdccc2d81000000175c3327010000001785a33bc1000000129523b2a10000000c5b118201000000096975b7610000000eac4ae3810000000b01304b0100000003ab0b820100000013b40fa9c1000000100e8267c10000000c5b2629810000000c8480b5c1000000096986eda100000005993fcac100000003dc85dd810000000580ae1e8100000003ab194701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,15],⟨[0,1,2],[3,5]⟩⟩,[(30689,.vote 4 5),(3917,.vote 6 8),(15821,.vote 7 8),(11016,.nested 7 8),(13770,.late 3 7),(24787,.late 3 9)],0x100000022790dde01000000202861d0210000001e29edf7010000001a2998f601000000137e5e2e01000000137e5e2e010000000f63c58b010000000c4fd88f01000000093be440010000000b22a32f010000000859fc38010000000313fba2010000000dd9aa6e010000000a426b48010000000a426b480100000007b1d07601000000049de37a010000000313ecfc01000000049de37a010000000313ecfc01000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,31],⟨[0,1,2],[3,5]⟩⟩,[(45016,.vote 4 5),(23044,.vote 7 8),(338,.successor 5),(9204,.both 7 8),(4329,.late 3 7),(15463,.late 3 9),(2606,.slope 6 7)],0x100000011696dfcc10000001039334ec10000000f332d0cc10000000d0697b2c1000000095529a78100000008514efee10000000705e6bb61000000063377568100000004a69d1981000000054639486100000003e01854a1000000018cda268100000004ae9b34010000000325c55b21000000025355f641000000018ce8cc81000000018cd2ea01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,47],⟨[0,1,2],[3,5]⟩⟩,[(29918,.vote 4 5),(6584,.vote 7 8),(15875,.nested 4 5),(15875,.late 3 7),(15875,.late 3 8),(15875,.late 3 9)],0x10000002341a9754100000020659a4ae10000001def198a41000000190e159d8100000011123dbd010000001b1ff8400100000011123dbd0100000009f97dd90100000009f97dd9010000001100a1124100000008deefdd01000000038c5ff2010000001100a1124100000008deefdd01000000038c5ff20100000009c207d981000000038c5ff201000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,63],⟨[0,1,2],[3,5]⟩⟩,[(43617,.vote 4 5),(9170,.vote 7 8),(11803,.nested 4 5),(11803,.late 3 7),(11803,.late 3 8),(11803,.late 3 9)],0x10000001ab62704410000001895de86e100000016c117c1410000001320746e810000000d30dd8a01000000145cb5e3510000000d30dd8a0100000007ea1e860100000007ea1e86010000000c8805a98100000006986ec50100000002a35f820100000006986ec50100000002a35f820100000002a35f8201000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,95],⟨[0,1,2],[3,5]⟩⟩,[(65056,.vote 4 5),(15852,.vote 7 8),(9546,.late 3 8),(9546,.late 3 9)],0x10000001222ecde0100000010fd74ba810000001000b2e2010000000dde78e601000000099a04ee010000000888e7f0010000000777caf2010000000888e7f0010000000666adf401000000044473f801000000033356fa01000000022239fc01000000033356fa01000000022239fc01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,47,127],⟨[0,1,2],[3,5]⟩⟩,[(52464,.vote 4 5),(1497,.vote 7 8),(15346,.nested 4 5),(15346,.late 3 8),(15346,.late 3 9)],0x100000018b0be5a0100000016d8f788810000001542a36e0100000012424bdf810000000b2d54fa010000001319242da10000000b99d8c30100000008d381d68100000008d381d6810000000b25d77f010000000525286201000000036e1aec01000000036e1aec01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,175],⟨[0,1,2],[3,5]⟩⟩,[(19467,.vote 6 7),(806,.nested 4 5),(907,.successor 5),(13715,.both 6 7),(18384,.late 3 7),(46721,.late 3 9)],0x100000034f3161661000000310a5619010000002dac6ad36100000026857675e10000001f1f18595100000022d24516a10000001b6be697a100000010524bf0710000000c9f1969e10000001cf155ef71000000164dbf4c110000000a7165a6010000000b1991ca7100000007666696e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,191],⟨[0,1,2],[3,5]⟩⟩,[(19422,.vote 6 7),(524,.successor 5),(14250,.both 6 7),(18391,.late 3 7),(47414,.late 3 9)],0x1000000359966d54100000031a5e44d610000002e3eb49e4100000026f3004b410000001fa7476461000000232f1bb3c10000001be36760c10000001097f8c6210000000cd421ea410000001f7d51f7b100000016a8e4d6d10000000a990d04010000000787aa0e41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,47,255],⟨[0,1,2],[3,5]⟩⟩,[(42868,.vote 4 5),(6765,.nested 4 5),(25183,.late 3 9),(25183,.late 5 9)],0x10000002f117de6210000002f117de6210000002af39ae0c10000002583025c810000001a614d37010000001e596dffc10000001683ee68010000001500d5ba0100000010e2f2ce010000001867cd418100000010e2f2ce010000000b41f73401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,3],⟨[0,1,2],[5]⟩⟩,[(1196,.height 6),(35286,.vote 7 8),(11096,.wait 6 7 6),(19544,.nested 7 8),(32877,.late 5 9)],0x10000001dff9a05510000001ee162ad310000001b9e56b4310000001743b6773100000012dfeacf01000000132381fa810000000ee6a8d2810000000bebc4710100000008f0d18001000000077349780100000002faeb9e01000000109675be510000000fb2a83c310000000cd57dce3100000009ef27f5010000000a32bf208100000007735bc781000000047877660100000002fafa440100000002fae8c201000000000000000,0x3000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,5],⟨[0,1,2],[3]⟩⟩,[(9022,.gap 6 7),(44868,.nested 7 8),(46110,.late 3 9)],0x100000026815e5401000000263e704cc1000000229b125d010000001c32eee00100000015cacb630100000015cacb63010000000f62a7e60100000010791e85010000000b131a2201000000029260ec010000000047115c0100000024db1980c1000000215b443f010000001b16a9700100000014d20ea10100000014d20ea1010000000e8d73d2010000000fc7731f010000000a84f76a0100000002043e3401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,7],⟨[0,1,2],[3,5]⟩⟩,[(8158,.gap 6 7),(44745,.nested 7 8),(47097,.late 3 9)],0x10000002774dec10100000024a0ed4ca100000023717490c10000001cedf54b01000000166a760541000000166a7605410000000fe6f6bf810000001154de03410000000bbac5b78100000002dff8340100000000869520010000002113d580c10000001ad3a0cb0100000014936c154100000014936c15410000000e53375f8100000010046933410000000aad9b778100000001d2cdf401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,15],⟨[0,1,2],[3,5]⟩⟩,[(22246,.vote 7 8),(11436,.wait 6 7 6),(22600,.nested 7 8),(4305,.late 3 7),(39413,.late 3 9)],0x1000000268aa6b3b100000023eaa5cf7100000021a7de81b10000001d66bc25b100000017cd21f881000000183019554100000012ca5bf7c10000000f0846b1010000000b4633300100000009652b354100000003c20c2e01000000103f9184b10000000c86fd6e810000000ce9f4cb4100000009653d84c100000005a3283e0100000003c21ad40100000003c2166301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,31],⟨[0,1,2],[3,5]⟩⟩,[(55985,.vote 4 5),(23145,.vote 7 8),(5889,.nested 7 8),(11300,.late 3 9),(3681,.slope 6 7)],0x100000009d12c314100000009237a07c1000000088de08541000000074a94d94100000004c3fd8141000000046fbf57c1000000035692c0810000000441ed9b41000000033dd34d81000000028a4f7e0100000001359eb201000000013be0de410000000069457681000000013be0de4100000000d295e98100000000d2a0e601000000000000000,0x10300000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,7,7,15,63,63,127,5,0,0,0] [0,0,1,7,15,15,31,63,31,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.all validated11) (Vetted.join (Vetted.all validated12) (Vetted.all validated13)))) (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))) (Vetted.join (Vetted.join (Vetted.all validated17) (Vetted.all validated18)) (Vetted.join (Vetted.all validated19) (Vetted.all validated20))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.join (Vetted.all validated22) (Vetted.all validated23))) (Vetted.join (Vetted.join (Vetted.all validated24) (Vetted.all validated25)) (Vetted.join (Vetted.all validated26) (Vetted.all validated27)))) (Vetted.join (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30))) (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.all validated32)) (Vetted.join (Vetted.all validated33) (Vetted.all validated34))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,7,15,63,63,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,511],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,7,15,63,63,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,255],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,63],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,127,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,127],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,127,127,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,511],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,767],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,255,1023],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,7,15,63,127,127,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,127,511],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,127,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,127,255,511],false⟩ [⟨[0],[1]⟩]]]]],.leaf ⟨[0,0,1,7,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,31],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,7,15,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,33],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,35],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,37],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,1,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,7,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,5],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,15],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,7,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,7,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,31,127],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,7,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,7,63],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,7],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,15,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,15],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,63],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,31,95,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,159],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,223],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,351],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,479],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,95,511],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,31,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,159],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,223],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,127,511],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,15,31,31,159],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,223],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,31,255],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,15,31,47],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,31],false⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.reserve]]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,7,7,15,63,63,127,5,0,0,0] [0,0,1,7,15,15,31,63,31,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,5],⟨[0],[1]⟩⟩,[(5701,.nested 7 9),(43359,.nested 8 9),(50939,.late 1 10)],0x10000003783c9c60100000033c5560d610000003122f59f8100000033e0c4b5810000002cd07cc98100000025c034dd8100000025c034dd810000001eafecf1810000001eafecf181000000179fa50581000000108f5d19810000001338b589c10000000cf44fd481000000026ecd4181000000006b846a0100000031916c6e810000002ab6e6b78100000023dc61008100000023dc6100810000001d01db49810000001d01db498100000016275592810000000f4ccfdb81000000122bea80c10000000c1d4700810000000197c46d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,7],⟨[0],[1]⟩⟩,[(7876,.wait 7 8 7),(44793,.nested 8 9),(47331,.late 1 10)],0x100000033cccb1fc100000030f540dda10000002e82a486c10000002e82a486c10000002a78e05c8100000023ee5754c100000023ee5754c10000001d63ce4d010000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000002160d386c10000001b1ee75d010000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,15],⟨[0],[1]⟩⟩,[(7821,.wait 7 8 7),(44916,.nested 8 9),(47263,.late 1 10)],0x100000031fbae22810000002f252f75e10000002cb37995810000002cb3799581000000276b45088100000023cf6aaf81000000214ce361810000001d45f27b810000001d45f27b8100000016d17765e1000000103302138100000011836c59010000000bd9b6dc0100000002f6176ec100000000864be20100000021731536810000001b2cc2f3810000001b2cc2f38100000014fb6dcee10000000ea01e6d810000001033aea4010000000acd1f180100000001e97faac1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,23],⟨[0],[1]⟩⟩,[(9114,.wait 7 8 7),(43179,.nested 8 9),(47707,.late 1 10)],0x100000032839a41210000002fa6486a010000002d2eb1c0210000002d2eb1c02100000027d9c93f2100000021ea75300100000024ee8ef6a10000001e64cf59610000001bfb2120e100000017f38528e10000001151501ee10000001192142dc10000000c0d157e81000000040ce60ae1000000010318200100000020945951410000001a8c25c401000000149c67a3810000000e7bbea9810000000f0a57ddc10000000a06e53e81000000023a6cb581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,31],⟨[0],[1]⟩⟩,[(9131,.wait 7 8 7),(43260,.nested 8 9),(47609,.late 1 10)],0x100000031fc6373d10000002f20933f710000002caa48b8d10000002caa48b8d100000027582dfdd100000021d2815b51000000226d3711d10000001e5087c3d10000001be5b0e9d100000017e182b67100000011417b73d1000000117fb433010000000bfd6b7c0100000004016cee9100000000f8da0e010000001a98e3d08100000014a64bca210000000e82b18e810000000f119310010000000a0bb76001000000023b7d1741000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,47],⟨[0],[1]⟩⟩,[(9143,.wait 7 8 7),(43317,.nested 8 9),(47540,.late 1 10)],0x1000000317e65e6d10000002ea3a537510000002c2e448ad10000002c2e448ad100000026de232ed100000021c1a51f710000002126bb39910000001bd699dd910000001e4241751100000017d4d5a67100000011365725910000001172c3d2410000000bf263ff8100000003f95a23d100000000f1a45a010000001aa1dbf98100000014ad4257e10000000e879604010000000f16a8f1410000000a0f1b4b81000000023c3d5c41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,63],⟨[0],[1]⟩⟩,[(9163,.wait 7 8 7),(43414,.nested 8 9),(47423,.late 1 10)],0x100000030f018a4d10000002e17245c310000002ba35037d10000002ba35037d1000000265687cad10000002109bf5dd10000002109bf5dd10000001bbcf6f0d10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,127],⟨[0],[1]⟩⟩,[(28638,.vote 7 8),(36113,.vote 8 9),(3860,.both 7 8),(6176,.nested 8 9),(25214,.late 1 10)],0x10000001f603f84810000001ddcacf3410000001c8edeaa810000001c8edeaa8100000019bd7dd08100000016ec1cf68100000016ec1cf681000000141abc1c81000000141abc1c8100000011517936c10000000f8b677d810000000b9e7b9a41000000096fd4c881000000061b92b50100000004415cf40100000002c750a18100000000ed1ae08100000000ed1ae081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,191],⟨[0],[1]⟩⟩,[(31222,.vote 6 7),(34389,.late 1 9),(34389,.late 1 10)],0x10000004905aa9d0100000044e47527410000004155e97f010000004155e97f0100000039a628610100000031f667430100000031f66743010000002a46a625010000002a46a625010000002296e50701000000199f2e6401000000199f2e6401000000133762cb010000000b87a1ad0100000007afc11e010000000b87a1ad0100000007afc11e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,255],⟨[0],[1]⟩⟩,[(44842,.vote 6 7),(26785,.late 1 9),(27844,.late 1 10),(529,.slope 8 9)],0x10000003a000d130100000036b854c22100000033e51a540100000033e51a54010000002dca27950100000027af34d60100000027af34d601000000219442170100000021944217010000001b794f580100000014409cbe0100000015387b55010000000f1d8896010000000928771b01000000061afa1201000000061aeb6c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,383],⟨[0],[1]⟩⟩,[(13085,.wait 7 8 7),(29759,.late 1 8),(57156,.late 1 10)],0x1000000594b9cd66100000054139d38410000004f94f45d610000004f94f45d6100000045de4be4610000003c27a36b610000003c27a36b610000003270faf2610000003270faf26100000028dd7005c100000022c90fb2210000001529e3fb01000000103d0256010000001c48588ef10000000cc67e180100000009d9c8c0c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,191],⟨[0],[1]⟩⟩,[(13260,.nested 6 7),(6630,.successor 7),(28452,.late 1 7),(51658,.late 1 9)],0x10000004d339f4e01000000486439c2c1000000443fa82401000000443fa824010000003b4bb0fa010000003257b9d0010000003257b9d0010000002963c2a6010000002963c2a601000000218c52d7010000000f18c8c40100000019293c4c810000000a1085d8010000000a10773201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,255],⟨[0],[1]⟩⟩,[(17245,.vote 6 7),(7976,.nested 0 1),(7976,.nested 6 7),(66803,.late 1 9)],0x10000004430671c8100000044a2873c610000003ef3a43f810000003d2b404f81000000377c647681000000300524ad81000000300524ad81000000288de4e481000000288de4e481000000214fb19981000000149d5b6b0100000018a03c47010000000eee7f9201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,1],⟨[0],[]⟩⟩,[(51512,.height 8),(48488,.nested 7 8)],0x10000003991b3900100000036dc13340100000032751e3a0100000032751e3a010000002b5888e401000000243bf38e01000000243bf38e010000001d1f5e38010000001d1f5e38010000001602c8e2010000000ee6338c0100000000ad08e00100000036308730010000002f6a764a010000002f6a764a0100000028a465640100000021de547e0100000021de547e010000001b184398010000001b18439801000000145232b2010000000d8c21cc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,2],⟨[0],[1]⟩⟩,[(49143,.nested 7 8),(50857,.late 1 9)],0x100000035678f20e100000035c890a7a100000031c7c69dc10000002f08c793410000002ab93f4d8100000023aab7fd4100000023aab7fd410000001c9c30ad010000001c9c30ad01000000158da95cc10000000e7f220c810000000062136c0100000033de2f8ba1000000300e6f37c10000002930f19d81000000225374034100000022537403410000001b75f669010000001b75f66901000000149878cec10000000dbafb3481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,3],⟨[0],[1]⟩⟩,[(48542,.nested 7 8),(51458,.late 1 9)],0x1000000361e40d7c100000033b4e020410000003266d3c7810000002fb06daa810000002b4b671301000000242ffa5e81000000242ffa5e810000001d148daa010000001d148daa0100000015f920f5810000000eddb4410100000000a6dad8010000002f77fafb8100000028affbb30100000021e7fc6a8100000021e7fc6a810000001b1ffd22010000001b1ffd22010000001457fdd9810000000d8ffe9101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,5],⟨[0],[1]⟩⟩,[(48551,.nested 7 8),(51449,.late 1 9)],0x1000000361b8476e100000032570bdde10000002fadeaf74100000032647209c10000002b4936c581000000242dfb8141000000242dfb81410000001d12c03d010000001d12c03d0100000015f784f8c10000000edc49b48100000000a5d32c010000002f7a3bc3c100000028b1ea158100000021e998674100000021e99867410000001b2146b9010000001b2146b9010000001458f50ac10000000d90a35c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,7],⟨[0],[1]⟩⟩,[(48594,.nested 7 8),(51406,.late 1 9)],0x10000003560a91381000000324a7b74410000002fa1ec49810000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,15],⟨[0],[1]⟩⟩,[(47323,.nested 7 8),(52677,.late 1 9)],0x10000003524430a4100000031fa8bf5610000002f41292b410000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,23],⟨[0],[1]⟩⟩,[(47374,.nested 7 8),(52626,.late 1 9)],0x10000003432316f810000003109430ac10000002e508d19810000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,31],⟨[0],[1]⟩⟩,[(47510,.nested 7 8),(52490,.late 1 9)],0x10000003395259401000000306e4e5a410000002db76556010000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,47],⟨[0],[1]⟩⟩,[(47615,.nested 7 8),(52385,.late 1 9)],0x1000000330193de410000002fdc59d2e10000002d26d4ab410000002d26d4ab41000000274c15784100000021aa19372100000020ffd061810000001b25112e810000001dce348501000000169ee3a6c10000000f6f92c8810000000110f10c010000001a9b61610100000013f48908c10000000d4db0b081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,63],⟨[0],[1]⟩⟩,[(45283,.nested 7 8),(54717,.late 1 9)],0x1000000358f52e08100000032464046a10000002f71db99810000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,1],⟨[0],[]⟩⟩,[(32280,.height 9),(35809,.nested 7 8),(31911,.nested 8 9)],0x10000002612114941000000244993b6c1000000219248b801000000219248b8010000001d128026c10000001892b795810000001892b795810000001412ef04410000001412ef04410000000f932673010000000c137e1e810000000113ac82810000000a2b7ceb8100000000151d4601000000259361a541000000211e27b701000000211e27b7010000001ca8edc8c10000001833b3da810000001833b3da8100000013be79ec4100000013be79ec410000000f493ffe010000000bd4264c8100000000e971f6810000000a01425f81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,2],⟨[0],[1]⟩⟩,[(41803,.nested 7 9),(7380,.nested 8 9),(50817,.late 1 10)],0x100000037c8c1b7e1000000382b17c0a1000000342a8c09c1000000316afa83410000002d1ce07381000000260f34dd41000000260f34dd410000001f018947010000001f0189470100000017f3ddb0c100000010e6321a8100000002cadaee010000000c68fae281000000005d7f8c0100000035fa1a78a100000032284e87c10000002b4962b781000000246a76e741000000246a76e7410000001d8b8b17010000001d8b8b170100000016ac9f46c10000000fcdb37681000000020fdbd6010000000badfbca81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,3],⟨[0],[1]⟩⟩,[(41939,.nested 7 9),(6663,.nested 8 9),(51397,.late 1 10)],0x100000038876df961000000361f343a4100000034d2647ba1000000321b22a4a10000002db848b121000000269e2ce6a1000000269e2ce6a10000001f84111c210000001f84111c210000001869f551a1000000114fd98721000000031ba1f2210000000cf792ca81000000009fee62010000003163935f010000002a996ec58100000023cf4a2c0100000023cf4a2c010000001d052592810000001d05259281000000163b00f9010000000f70dc5f8100000001dc932c810000000bb7b60681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,5],⟨[0],[1]⟩⟩,[(41980,.nested 7 9),(6630,.nested 8 9),(51390,.late 1 10)],0x100000038821e6a8100000034be57f8810000003215ff07c100000034cd5e2ac10000002db366ff4100000026996fd3c100000026996fd3c10000001f7f78a8410000001f7f78a8410000001865817cc1000000114b8a514100000003179bfa410000000cf8ca1201000000009f12a801000000316337d1810000002a98c9fa0100000023ce5c228100000023ce5c22810000001d03ee4b010000001d03ee4b0100000016398073810000000f6f129c0100000001da36ed010000000bbaa4c201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,127,7],⟨[0],[1]⟩⟩,[(42015,.nested 7 9),(6631,.nested 8 9),(51354,.late 1 10)],0x100000037c5e80b0100000034b0870b410000003208a81d010000003208a81d010000002da759ab81000000268e284101000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de650100000023d4de65010000001d0926f6810000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,15],⟨[0],[1]⟩⟩,[(32308,.nested 7 8),(32159,.nested 8 9),(35533,.late 1 10)],0x1000000271d106be100000024fadffc01000000232474f4e1000000232474f4e10000001f2bd97de10000001c65ef35e10000001a99e56f6100000017874edba100000017874edba100000012a8ae81610000000eb123de210000000325b7bba10000000a88f8ce0100000000c10fd40100000019211310c100000014a2faa08100000014a2faa0810000001024e230410000000c8ddf770100000001c38328810000000906d92601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,23],⟨[0],[1]⟩⟩,[(32209,.nested 7 8),(32152,.nested 8 9),(35639,.late 1 10)],0x100000026a9a8a8c10000002485d71b2100000022ae04d3c100000022ae04d3c10000001eb260fec10000001a43c120c10000001c82ad4dc100000017a11166c100000015d52142c100000012bf757fc10000000ec43a09810000000334415a010000000a8ed29b8100000000c7871a0100000019244760c100000014a66f06c1000000102896acc10000000c911ec38100000001c8ad2e0100000008ffc46781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,31],⟨[0],[1]⟩⟩,[(32233,.nested 7 8),(32190,.nested 8 9),(35577,.late 1 10)],0x1000000264a3c8f0100000024275efaa100000022505ed40100000022505ed4010000001e568119010000001a3643c2410000001aa96295810000001795c2810100000015c947340100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,47],⟨[0],[1]⟩⟩,[(32224,.nested 7 8),(32212,.nested 8 9),(35564,.late 1 10)],0x100000025faec9a8100000023d8422e0100000022016e168100000022016e16810000001e07ef92810000001a34d7610100000019c1a4698100000015c825e5810000001794f1c38100000012b50d50810000000ebba4c581000000032ee40f810000000a8072300100000000bfcd900100000014b28eaa01000000103290ff010000000c990f3c0100000001cc1c16010000000900d71001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,63],⟨[0],[1]⟩⟩,[(16967,.vote 8 9),(8907,.nested 8 9),(25451,.late 1 8),(14317,.late 1 9),(34358,.late 1 10)],0x10000004e261ed94100000049b2b4b20100000045dd5bcf4100000045dd5bcf410000003d9498c541000000354bd5bb41000000354bd5bb410000002d0312b1410000002d0312b14100000024fa04db810000001c718dc2410000001110ebe8a10000000e38cb750100000005b051620100000013e9166e610000000e38c6e12100000005b04db88100000005b0516201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,127],⟨[0],[1]⟩⟩,[(49934,.late 1 8),(25033,.late 1 9),(25033,.late 1 10)],0x1000000649534e0010000005e9413040100000059682f000100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000218711a0010000000dfcffd70100000014f20ec481000000059866560100000014f20ec48100000005986656010000000b293f1401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,1],⟨[0],[]⟩⟩,[(47644,.height 10),(5229,.wait 8 9 8),(47127,.nested 9 10)],0x10000003d64296ec10000003ac201344100000036bffa3d8100000036bffa3d81000000301bcb0c4100000029779bdb0100000029779bdb0100000022d36ca9c100000022d36ca9c10000001c2f3d7881000000159916a9a10000000ee6df1601000000124953ccc10000000c3abef28100000001826feec1000000001d953e010000003ca3df5bc1000000360e7ac981000000360e7ac9810000002f7916374100000028e3b1a50100000028e3b1a501000000224e4d12c1000000224e4d12c10000001bb8e8808100000015318c50a10000000e8e1f5c0100000011ff5eb1c10000000bff94768100000001474572c1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,2],⟨[0],[1]⟩⟩,[(6842,.nested 8 10),(42622,.nested 9 10),(50536,.late 1 11)],0x10000003e3456dc010000003ea004f6010000003aa12f130100000037dd987f0100000033998b11010000002c91e70f010000002c91e70f01000000258a430d01000000258a430d010000001e829f0b01000000177afb0901000000107357070100000012763201810000000c633e610100000002640f0301000000003d5720010000003d114ea601000000393124530100000032482be1010000002b5f336f010000002b5f336f0100000024763afd0100000024763afd010000001d8d428b0100000016a44a19010000000fbb51a70100000011dcd831810000000be890210100000001e960c301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,3],⟨[0],[1]⟩⟩,[(5641,.nested 8 10),(43415,.nested 9 10),(50943,.late 1 11)],0x10000003e918980810000003c31e9ebe10000003aee5c278100000038309bb78100000033ddfe42810000002ccda05d810000002ccda05d8100000025bd42788100000025bd4278810000001eace49381000000179c86ae81000000108c28c981000000133fdc97c10000000cf93b9881000000026b6cff81000000006bf99a010000003866828b81000000318c2173810000002ab1c05b810000002ab1c05b8100000023d75f438100000023d75f43810000001cfcfe2b8100000016229d13810000000f483bfb810000001231ec96c10000000c21486481000000019379cb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,5],⟨[0],[1]⟩⟩,[(5659,.nested 8 10),(43384,.nested 9 10),(50956,.late 1 11)],0x10000003e988b05210000003ad9e3f781000000383749ec010000003af4dac08100000033e43572410000002cd39024010000002cd390240100000025c2ead5c100000025c2ead5c10000001eb245878100000017a1a039410000001090faeb010000001340414d010000000cf9fdb001000000026fb04e81000000006d767601000000386413fc81000000318a29e9410000002ab03fd6010000002ab03fd60100000023d655c2c100000023d655c2c10000001cfc6baf810000001622819c410000000f48978901000000122e9926010000000c1f10c4010000000194c36281000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,7],⟨[0],[1]⟩⟩,[(5668,.nested 8 10),(43399,.nested 9 10),(50933,.late 1 11)],0x10000003ddf8636810000003ad09ddfa1000000382e51c781000000382e51c78100000033dc11b4c10000002ccbe8e9810000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd810000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,15],⟨[0],[1]⟩⟩,[(43706,.nested 9 10),(9722,.late 1 9),(46572,.late 1 11)],0x100000041c66371010000003e651340c10000003b7bcddf010000003b7bcddf010000003531384d01000000308772d5010000002e163aae010000002904412f810000002904412f8100000021810f8a0100000019fddde481000000127aac3f0100000013eb2132810000000d7e159b01000000037448f40100000000a3fe6c010000002d537ab901000000262248498100000026224849810000001ef115da0100000017bfe36a81000000108eb0fb0100000012512524810000000c3618c301000000022c4c1c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,23],⟨[0],[1]⟩⟩,[(43780,.nested 9 10),(9658,.late 1 9),(46562,.late 1 11)],0x100000040d7c504010000003d779805810000003a8f4d70010000003a8f4d70010000003446d5dc010000002d61cc7e810000003070a56e0100000028ef0a4701000000267cc32101000000216d6f200100000019ebd3f901000000126a38d20100000013e70d7f010000000d79c3a6010000000367028401000000009f2ff4010000002d54b5aa010000002622b27d010000001ef0af500100000017beac2301000000108ca8f6010000001259159d010000000c3b63be010000000228a29c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,31],⟨[0],[1]⟩⟩,[(43822,.nested 9 10),(9688,.late 1 9),(46490,.late 1 11)],0x1000000405a58dc810000003cfad123c10000003a1314e6810000003a1314e68100000033cbd0f0810000002d504f90c10000002ded07ce0100000028df345281000000266c535d81000000215e7fe20100000019ddcb7181000000125d17010100000013db4041810000000d6fb8d901000000035bae20010000000098aa08010000002630372e810000001efbd7c20100000017c7785581000000109318e901000000125d972d810000000c3e64c901000000022a5a1001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,47],⟨[0],[1]⟩⟩,[(41595,.nested 9 10),(11554,.late 1 9),(46851,.late 1 11)],0x10000004350defd810000003fcf1be4a10000003cc9e3fe810000003cc9e3fe810000003642e8ff810000002fed83c9e10000002f58c26dc100000028d1c76ec10000002b24ccdf4100000023744f28010000001bc3d170c1000000141353b981000000145e8943c10000000df89b928100000004b2584b01000000012cc030010000002617b428410000001efd96890100000017e378e9c100000010c95b4a81000000116ea8cbc10000000b9f1b32810000000295200c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,63],⟨[0],[1]⟩⟩,[(41651,.nested 9 10),(11570,.late 1 9),(46779,.late 1 11)],0x100000042d878d8c10000003f57921ce10000003c531801c10000003c531801c100000035cdb72ac10000002f485653c10000002f485653c100000028c2f57cc100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,127],⟨[0],[1]⟩⟩,[(41379,.nested 9 10),(11494,.late 1 9),(47126,.late 1 11)],0x1000000421749e4010000003e9238c1810000003b8a2830010000003b8a28300100000034fd067c010000002e6fe4c8010000002e6fe4c80100000027e2c3140100000027e2c314010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,255],⟨[0],[1]⟩⟩,[(202,.vote 9 10),(33266,.late 1 9),(33266,.late 1 10),(33266,.late 1 11)],0x10000006ea32b338100000068a5243941000000637becd181000000637becd1810000005854ae6f810000004d2d700d810000004d2d700d81000000420631ab81000000420631ab8100000036def349810000002bb7b4e781000000217e6663010000001a0ee77701000000129f688b010000001296bd4e01000000076f7eec010000001296bd4e01000000076f7eec01000000076f7eec01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,383],⟨[0],[1]⟩⟩,[(2025,.height 10),(50000,.late 1 10),(47975,.late 1 11)],0x1000000737be760010000006d99e60261000000684ee18001000000684ee180010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,511],⟨[0],[1]⟩⟩,[(5268,.height 10),(50000,.late 1 10),(44732,.late 1 11)],0x1000000743aa380010000006e8a7b8781000000690d9da001000000690d9da0010000005de097c00100000052b391e00100000052b391e00100000047868c000100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,767],⟨[0],[1]⟩⟩,[(9680,.height 10),(50000,.late 1 9),(40320,.late 1 11)],0x10000006fc23ac0010000006a55e44201000000649534e001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,255,1023],⟨[0],[1]⟩⟩,[(8987,.height 7),(6750,.height 10),(8987,.nested 0 1),(75275,.late 1 11)],0x10000006ab22989810000006b32afc561000000630916a0010000006106d91e0100000058dd36d4010000004eb15708010000004eb15708010000004485773c010000004485773c010000003a59977001000000302db7a40100000024ab042c0100000026ad41ae010000001b804321010000001b804321010000001255821601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,127,383],⟨[0],[1]⟩⟩,[(50000,.late 1 8),(50000,.late 1 10)],0x1000000684ee18001000000624dbfa4010000005d21dba0010000005d21dba00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,127,127,511],⟨[0],[1]⟩⟩,[(3815,.height 7),(10259,.nested 0 1),(85926,.late 1 10)],0x100000060c99a6801000000615c5e5cc1000000599fdf97810000005754d945810000004f985ce0810000004590da29810000004590da29810000003b895772810000003b895772810000003181d4bb81000000277a5204810000001ccf1676010000001da96240010000001334b9a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,1],⟨[0],[]⟩⟩,[(50305,.height 9),(49695,.nested 8 9)],0x10000003f3b0f54410000003c742acdc10000003838603e010000003838603e010000003135b127c10000002a330211810000002a33021181000000233052fb41000000233052fb410000001c2da3e501000000152af4cec10000000e2845b8810000000022e78c010000003e7b15d2410000003789da82010000003789da820100000030989f31c100000029a763e18100000029a763e18100000022b628914100000022b62891410000001bc4ed410100000014d3b1f0c10000000de276a081000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,2],⟨[0],[1]⟩⟩,[(49078,.nested 8 9),(50922,.late 1 10)],0x10000003c8b3dc9410000003cea15fcc100000038e8e6ac01000000362ad5ab0100000031d8fa4d810000002ac90def010000002ac90def0100000023b921908100000023b92190810000001ca9353201000000159948d3810000000e895c7501000000006983b8010000003aa5c188c100000036d95414010000002ffe2991810000002922ff0f010000002922ff0f010000002247d48c810000002247d48c810000001b6caa0a0100000014917f87810000000db6550501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,3],⟨[0],[1]⟩⟩,[(48493,.nested 8 9),(51507,.late 1 10)],0x10000003d499fe2610000003adf517d210000003990455a0100000036da92ae810000003273cb7b410000002b57519c810000002b57519c81000000243ad7bdc1000000243ad7bdc10000001d1e5ddf010000001601e400410000000ee56a218100000000ac7664010000003631f566010000002f6bb6b94100000028a5780c8100000028a5780c8100000021df395fc100000021df395fc10000001b18fab3010000001452bc06410000000d8c7d5981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,5],⟨[0],[1]⟩⟩,[(48496,.nested 8 9),(51504,.late 1 10)],0x10000003d48a5f201000000398387460100000036d9abf801000000398f69a0010000003273003c010000002b5696d8010000002b5696d801000000243a2d7401000000243a2d74010000001d1dc4100100000016015aac010000000ee4f1480100000000ac1e80010000003632d120010000002f6c76fc0100000028a61cd80100000028a61cd80100000021dfc2b40100000021dfc2b4010000001b1968900100000014530e6c010000000d8cb44801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,7],⟨[0],[1]⟩⟩,[(48527,.nested 8 9),(51473,.late 1 10)],0x10000003c910372810000003979ce2d2100000036d05bef8100000036d05bef81000000326acc03c10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,15],⟨[0],[1]⟩⟩,[(48613,.nested 8 9),(51387,.late 1 10)],0x10000003aa51bb681000000378f38db6100000034e6ea158100000034e6ea15810000002f28b874810000002b3a22e8810000002882b8c90100000024203c37c100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,23],⟨[0],[1]⟩⟩,[(47247,.nested 8 9),(52753,.late 1 10)],0x10000003b924844010000003867661ea100000035ad01c10100000035ad01c1010000002fc7bb3e0100000029397ccf610000002c86546981000000254f1e0f4100000022ab3e60c10000001e17e7b50100000016e0b15ac10000000fa97b0081000000013b0e4c01000000279a1b398100000021006c05410000001a66bcd10100000013cd0d9cc10000000d335e6881000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,31],⟨[0],[1]⟩⟩,[(47323,.nested 8 9),(52677,.late 1 10)],0x10000003b075ce94100000037dda5d4610000003524430a410000003524430a410000002f41292b410000002925a576e100000029cee2f701000000253e44184100000022994e17c10000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,47],⟨[0],[1]⟩⟩,[(47368,.nested 8 9),(52632,.late 1 10)],0x10000003a86df3c01000000375dd93b0100000034a50ef40100000034a50ef4010000002ec33eac010000002919e5f50100000028707f4201000000228eaefa01000000253449c6010000001dffac180100000016cb0e6a010000000f9670bc01000000012d35600100000021160ef6010000001a780bf80100000013da08fa010000000d3c05fc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,63],⟨[0],[1]⟩⟩,[(47458,.nested 8 9),(52542,.late 1 10)],0x100000039f665268100000036cec14d410000003417280c810000003417280c810000002e37eaf2810000002858add8810000002858add881000000227970be81000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,127],⟨[0],[1]⟩⟩,[(45283,.nested 8 9),(54717,.late 1 10)],0x10000003bacca27810000003863b78da1000000358f52e081000000358f52e0810000002f71db9981000000295464528100000029546452810000002336ed0b810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,255],⟨[0],[1]⟩⟩,[(10764,.vote 8 9),(44618,.late 1 9),(44618,.late 1 10)],0x1000000608c08b0010000005b305bcc810000005692f8b4010000005692f8b4010000004c99e8b80100000042a0d8bc0100000042a0d8bc0100000038a7c8c00100000038a7c8c0010000002eaeb8c40100000024b5a8c8010000001abc98cc0100000009f90ffc0100000009f90ffc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,127,255,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,7,7,23],⟨[0],[1]⟩⟩,[(21160,.vote 3 4),(24258,.nested 3 4),(12129,.successor 4),(42452,.late 1 6)],0x10000001f2d68f7810000001ca0dddc010000001a6ed93b810000001a6ed93b8100000017b8ceac010000000a2aa4db0100000010f1b4454100000006c718920100000006c7113f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,31],⟨[0],[1]⟩⟩,[(60883,.vote 3 4),(3770,.nested 0 1),(3770,.nested 3 4),(31577,.late 1 6)],0x100000016e991b181000000171f7ddf21000000146fcb9981000000139812fd81000000110355d20100000009be8df5010000000ba3ed5401000000070ed9b601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,1,1],⟨[0],[]⟩⟩,[(30562,.height 6),(4592,.vote 5 6),(34507,.nested 4 5),(30339,.nested 5 6)],0x10000001b0007fb01000000176066d60100000015c5d4a28100000015c5d4a281000000108ba14a010000000b516df18100000000dd0740810000001846fe3541000000136e8be301000000136e8be3010000000e961990c100000009bda73e81000000000cc29a010000001ac69c46010000001592ca3a810000001592ca3a81000000105ef82f010000000b2b26238100000000c3820c81000000181a551a41000000134844150100000013484415010000000e76330fc100000009a4220a81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,1,2],⟨[0],[]⟩⟩,[(8315,.height 5),(13175,.height 6),(45272,.vote 4 5),(21245,.vote 5 6),(6376,.nested 4 5),(5618,.both 5 6)],0x10000001296ec9f7100000012419f2ec100000010086486c10000000ff0c3d9810000000d5c5395810000000ab042a441000000055820c1c100000008d099dda100000007202f0f4100000007a091454100000005f02676e100000004741cb51100000001c80aeb410000000a3d6e0c2100000008e838d9c100000007202d5e21000000055821e28100000001c80aeb41000000039018180100000002ac12120100000001c80c0c01000000000000000,0xe000000,6⟩,
  ⟨⟨[0,0,1,7,15,1,3],⟨[0],[]⟩⟩,[(8114,.height 5),(13287,.height 6),(45919,.vote 4 5),(20559,.vote 5 6),(6357,.nested 4 5),(5765,.both 5 6)],0x10000001287ada011000000121a8e63010000000ffbfbbde10000000fe3bccbc10000000d51fb2d010000000aa7fa9c210000000553f97a6100000008c9264e51000000071ab8eea1000000079a0261a100000005eb9501f10000000470aecc8100000001c6a87e2100000008e159c561000000071aad739100000005540121c100000001c6a87e21000000038d604b0100000002aa08384100000001c6b02581000000000000000,0x3800000,6⟩,
  ⟨⟨[0,0,1,7,15,1,5],⟨[0],[]⟩⟩,[(7831,.height 5),(13235,.height 6),(46477,.vote 4 5),(20360,.vote 5 6),(6264,.nested 4 5),(5834,.both 5 6)],0x100000012419e30b100000011c95731610000000fa7b58b810000000fc03ec7c10000000d2033d3810000000a8028df41000000054012f6c100000008a7a0ad21000000077cee5c410000000700221e4100000005d56fcd610000000460137bd100000001c006524100000008c0257ec100000007001db3a1000000054015e88100000001c0065241000000038012880100000002a00de60100000001c0094401000000000000000,0x3800000,6⟩,
  ⟨⟨[0,0,1,7,15,1,7],⟨[0],[]⟩⟩,[(7198,.height 5),(13347,.height 6),(47027,.vote 4 5),(20162,.vote 5 6),(6128,.nested 4 5),(6138,.both 5 6)],0x100000011d36281a10000001161e88f610000000f4ed975810000000f4ed975810000000cd738ae810000000a45c75d410000000522e4bac100000008faf1ed4100000007518a1e4100000007518a1e4100000005b50a94610000000447c8325100000001b651204100000006d91cbda10000000522d3fc8100000001b6427a410000000291768c0100000001b64f0801000000000000000,0x3800000,6⟩,
  ⟨⟨[0,0,1,7,15,1,15],⟨[0],[]⟩⟩,[(2413,.height 5),(15410,.height 6),(47922,.vote 4 5),(19537,.vote 5 6),(5480,.nested 4 5),(9238,.both 5 6)],0x10000000fc62197810000000f50e30bc10000000d8d96c4a10000000d8d96c4a10000000b550bf1c1000000092fee36c10000000497fe6141000000081e3b82d100000006a9ab88d100000006a9ab88d100000005351b8ed100000003d3f8acb100000001880457c10000000497e12f810000000187f5b1c10000000187f5cc01000000000000000,0x70000000,6⟩,
  ⟨⟨[0,0,1,7,15,1,31],⟨[0],[]⟩⟩,[(6618,.height 5),(6618,.height 6),(62690,.vote 4 5),(24074,.vote 5 6)],0x10000000bd57ae0010000000bd57ae0010000000a5acb84010000000a5acb840100000008e01c280100000007656ccc0100000004700e140100000004700e140100000003b2b6660100000003b2b6660100000002f55eb8010000000238070a01000000017aaf5c01000000017aaf5c01000000000000000,0x1e00000000000,7⟩,
  ⟨⟨[0,0,1,7,15,1,33],⟨[0],[]⟩⟩,[(33311,.height 6),(49443,.nested 4 5),(17246,.successor 5)],0x10000002533d2c1410000001e95b620c10000001e2bbb64010000001e2bbb64010000001723a406c1000000101b8ca981000000020b5def010000002f1a75f14100000026669e2f0100000026669e2f010000001db2c66cc100000014feeeaa8100000003973f2601000000228918ec410000001ba0e0bd010000001ba0e0bd0100000014b8a88dc10000000dd0705e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,1,35],⟨[0],[]⟩⟩,[(32931,.height 6),(49448,.nested 4 5),(17621,.successor 5)],0x1000000251d1d28010000001e69790e010000001e152142010000001e15214201000000170d255c01000000100529760100000001f531aa010000002e8426540100000025e5ba940100000025e5ba94010000001d474ed40100000014a8e31401000000036c0b94010000001ba197d80100000014b931e2010000000dd0cbec01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,1,37],⟨[0],[]⟩⟩,[(32909,.height 6),(49448,.nested 4 5),(17642,.successor 5)],0x1000000251baef2010000001e66d73a010000001e13ba5f010000001e13ba5f01000000170bc5cc010000001003d1390100000001f3e813010000002e7b89bd0100000025de58ee0100000025de58ee010000001d41281f0100000014a3f75001000000036995b2010000001ba197d80100000014b931e2010000000dd0cbec01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,1,39],⟨[0],[]⟩⟩,[(32667,.height 6),(49451,.nested 4 5),(17882,.successor 5)],0x1000000250d6da7410000001e4acf52c10000001e05823c010000001e05823c0100000016fd96d0c10000000ff5ab658100000001e5d48f010000002e1b8b2741000000258c092701000000258c0927010000001cfc8726c1000000146d052681000000034e01260100000014b98447c10000000dd102da81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,1,47],⟨[0],[]⟩⟩,[(31504,.height 6),(49467,.nested 4 5),(19029,.successor 5)],0x100000024c7ca81410000001dc34fd2c10000001dc036fa010000001dc036fa0100000016b8a372c10000000fb10feb8100000001a1e8dd010000002c4fc6f5410000002401c96b010000002401c96b010000001bb3cbe0c10000001365ce568100000002c9d342010000000dd227d281000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,7,15,1,63],⟨[0],[]⟩⟩,[(31145,.height 6),(49503,.nested 4 5),(19352,.successor 5)],0x100000024ac4bee410000001d94d1f7c10000001da57e28010000001da57e2801000000169eb061c10000000f97e29b81000000018a470f010000002a7c3a9341000000224076900100000022407690010000001a04b28cc100000011c8ee898100000002a2cd0601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,2],⟨[0],[1]⟩⟩,[(42992,.vote 0 1),(28757,.vote 4 5),(6647,.nested 0 1),(6647,.nested 4 5),(14956,.late 1 6)],0x100000008d2584aa10000000c1a2b84410000000949320301000000076dc3ce81000000076dc1f9c1000000059251f08100000001db71de01000000059a1cfb4100000003b6dc690100000002c9254ec100000001db6e3481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,3],⟨[0],[1]⟩⟩,[(58129,.vote 0 1),(20918,.vote 4 5),(4930,.nested 0 1),(4930,.nested 4 5),(11093,.late 1 6)],0x1000000068b0cddc100000008b368cda100000006e330f401000000058291f50100000005828e4b810000000421eba3010000000160a6520100000002c13dfe010000000210ee7e8100000001609eff01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,5],⟨[0],[1]⟩⟩,[(37479,.vote 0 1),(44101,.vote 1 2),(8982,.vote 4 5),(2904,.nested 4 5),(6534,.late 1 6)],0x1000000055ae34401000000043b8325c100000003e5026001000000040e8d2401000000033ed75001000000026f217c0100000000cfb5d401000000019f6ba801000000013790be0100000000cfb5d401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,7,1],⟨[0],[]⟩⟩,[(21908,.height 6),(27703,.vote 4 5),(30276,.vote 5 6),(7183,.nested 4 5),(12930,.nested 5 6)],0x1000000147864870100000013bf6d740100000011a91e018100000011a91e01810000000f0d37f3410000000c0a90f681000000060542fd0100000006b07f0c4100000005045de9a10000000201b9ac010000000b70a1010100000009a237518100000009a237518100000008072e1941000000060563f2810000000201cfa5010000000302a6fcc10000000201c4a881000000000000000,0x6000,5⟩,
  ⟨⟨[0,0,1,7,15,7,2],⟨[0],[1]⟩⟩,[(19333,.vote 4 5),(20536,.vote 4 6),(8631,.vote 5 6),(8803,.nested 4 5),(15846,.nested 5 6),(26850,.late 1 7)],0x100000017fb30b0c10000001779d1994100000015a503c18100000014c255f8810000001272745d410000000ec1f76c810000000760fd8b0100000009d69821c10000000760f28e810000000275a768010000000c686045410000000bce66218100000009d6aa714100000007610134810000000275aebb0100000003b0759dc10000000275a3be81000000000000000,0xc080,5⟩,
  ⟨⟨[0,0,1,7,15,7,3],⟨[0],[1]⟩⟩,[(18732,.vote 4 5),(18159,.vote 4 6),(10788,.nested 4 5),(19418,.nested 5 6),(32903,.late 1 7)],0x10000001be15d87010000001a2d0c0121000000190455e34100000017ee8f0c4100000015193f1dc10000001093d582410000000789024b410000000c0e78b801000000090ada8a0100000003039e2e010000000e77ae17010000000c0e666881000000090acbe401000000030396db0100000004856d450100000003039e2e01000000000000000,0xc0,5⟩,
  ⟨⟨[0,0,1,7,15,7,5],⟨[0],[1]⟩⟩,[(20860,.vote 4 5),(14002,.vote 4 6),(3442,.vote 5 6),(10546,.nested 4 5),(18984,.nested 5 6),(32167,.late 1 7)],0x10000001bd57a508100000019a322e9e100000017f947cc810000001908d94881000000153430b30100000010c8ab828100000007f1a121810000000bc94e6b8100000008d6fbbb0100000002f2565a010000000e24f073010000000bc9730a8100000008d719070100000002f2650001000000046b768a8100000002f24f0701000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,7,15,7,7],⟨[0],[1]⟩⟩,[(23455,.vote 4 5),(10490,.vote 4 6),(6482,.vote 5 6),(10183,.nested 4 5),(18330,.nested 5 6),(31059,.late 1 7)],0x10000001b2604b641000000194899ba2100000017ad69cd4100000017ad69cd410000001500bfc10100000010bc33fb4100000008331c6fc10000000b616a59c1000000088910388100000002d85bf6010000000b617ca94100000008891ede8100000002d863490100000004448472c100000002d8584c81000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,7,15,7,15],⟨[0],[1]⟩⟩,[(33630,.vote 4 5),(17631,.vote 5 6),(7751,.nested 4 5),(16246,.both 5 6),(24741,.late 1 7)],0x10000001527d6506100000013ab8907810000001263fdd1610000001263fdd1610000000ff9bf89810000000cfe768941000000067f3db141000000075016bc31000000056a02aed1000000022a69e5c1000000067f38d801000000022a69e5c1000000022a650c81000000000000000,0x60000,5⟩,
  ⟨⟨[0,0,1,7,15,7,31,1],⟨[0],[]⟩⟩,[(20281,.height 7),(17784,.vote 4 5),(3404,.vote 5 6),(38938,.vote 6 7),(7325,.wait 5 6 5),(12269,.nested 6 7)],0x1000000158143e81100000014d1c17c9100000012e544375100000012e5443751000000105cece2f10000000dad44d5d1000000098649b0d100000008f42a6f010000000729bca541000000055f4edb81000000047a21c27100000001ca7348010000000d723cd4610000000bbb76c7a10000000bbb76c7a10000000a18591741000000084deaae21000000050c297cd10000000394d0970100000002af9c714100000001ca684b8100000001ca7486c1000000000000000,0x1c000000,6⟩,
  ⟨⟨[0,0,1,7,15,7,31,2],⟨[0],[1]⟩⟩,[(26338,.nested 4 5),(27987,.wait 5 6 5),(22572,.nested 6 7),(23103,.late 1 8)],0x100000011e1cce98100000012124bab61000000103efd56010000000efc1834010000000e100d0f2100000009d2215a01000000015649efc10000000b7f016c8100000007bb5ec001000000003649b481000000013156b541000000001e625201000000117eb5afe10000000fba9883810000000d9ad965a1000000096c1ed981000000010ea9c1410000000b23da7681000000076f68f301000000000d0bd80100000000f4921141000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,3],⟨[0],[1]⟩⟩,[(26511,.nested 4 5),(27689,.wait 5 6 5),(22355,.nested 6 7),(23445,.late 1 8)],0x10000001239dc575100000011216d8191000000108aefdfb10000000f4b256b310000000e543418910000000a0d9ccd3100000001806e36710000000beb4444810000000810af9201000000005b862d010000000154c2c9c1000000003e5ecc010000000f82f0a4010000000d6b6442e10000000943fc5d8100000000f52c92c10000000b3979bdc1000000077e147141000000000e93b08100000000d80531c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,5],⟨[0],[1]⟩⟩,[(26534,.nested 4 5),(27701,.wait 5 6 5),(22351,.nested 6 7),(23414,.late 1 8)],0x1000000122f3c6821000000107765fe410000000f416c328100000010812801010000000e4b88f5a10000000a05a9ae810000000179eb20410000000be677a141000000080c52a0810000000058089f0100000001511b20c1000000003cd34a010000000f80402e810000000d690ac821000000094195260100000000f2a9e1c10000000b39ff6881000000077e440cc1000000000d9aaa8100000000d7748cc1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,7,15,7,31,7],⟨[0],[1]⟩⟩,[(26545,.nested 4 5),(27734,.wait 5 6 5),(22362,.nested 6 7),(23359,.late 1 8)],0x100000011ce8145810000001067723ce10000000f3232d8810000000f3232d8810000000e3e21650100000009f995fe8100000001707f31810000000bda59d2c1000000080240808100000000520ddc01000000014afd248100000000390c7e010000000d69f4fd010000000941efd58100000000f1e586810000000b38f99141000000077d667e01000000000c80af0100000000d8e42881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,15],⟨[0],[1]⟩⟩,[(20314,.vote 4 5),(6807,.vote 5 6),(22079,.vote 6 7),(9331,.wait 5 6 5),(15631,.nested 6 7),(25837,.late 1 8)],0x10000001a10db4d710000001883b53191000000172da77671000000172da7767100000014637e2111000000117ac248210000000c8c3a48310000000a888e9a8100000009201e43c100000006d8137e8100000005b3ff6b910000000247fdf4010000000aa2c86c2100000006d830c241000000036c2361c100000002481796810000000248019541000000000000000,0x80,5⟩,
  ⟨⟨[0,0,1,7,15,7,31,31],⟨[0],[1]⟩⟩,[(44585,.vote 4 5),(23695,.vote 5 6),(9029,.vote 6 7),(4303,.both 5 6),(6885,.nested 6 7),(11504,.late 1 8)],0x10000000cb1a3f0810000000c00cf06810000000b688220810000000b688220810000000a286cbfb100000008d63e80810000000631e20221000000047aaf2cf100000003aca979f10000000318ef05e10000000294c5c8f100000001084d22010000000318fa9c21000000010854c1e10000000108511861000000000000000,0x8400000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,7,31,39],⟨[0],[1]⟩⟩,[(49528,.nested 4 5),(14502,.successor 5),(472,.late 1 7),(35498,.late 1 8)],0x10000001caa94c2010000001a81acb34100000018a5789c0100000018a5789c0100000017a184c201000000109b40500100000002a9b97c0100000020ae00c70100000017608de60100000004e76ab8010000000273b55c0100000004b166980100000014f7cb46010000000dff07dc01000000001b021001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,47],⟨[0],[1]⟩⟩,[(49548,.nested 4 5),(15719,.successor 5),(452,.late 1 7),(34281,.late 1 8)],0x10000001bf79fc50100000019e1bb61210000001815e7ae010000001815e7ae0100000017584e150100000010527780010000000260a76e010000001f7dc309010000001671cada010000000459da7c01000000022ced3e010000000426204c010000000dfebe9e010000000019dd1801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,63],⟨[0],[1]⟩⟩,[(49450,.nested 4 5),(20186,.successor 5),(38,.late 1 7),(29984,.late 1 8),(342,.slope 6 7)],0x10000001936b9ab0100000017693f56c100000015dbc9f90100000015dbc9f9010000001624129c810000000f25ea950100000001299a86010000001903dede810000001101fd95010000000217a4060100000001242aec01000000021d13a0010000000015be6801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,31,95],⟨[0],[1]⟩⟩,[(34275,.vote 4 5),(6661,.vote 5 6),(7636,.nested 4 5),(19091,.wait 5 6 5),(9546,.successor 6),(22791,.late 1 8)],0x100000017ecbbb681000000168e67cae10000001560ad71810000001560ad7181000000133e78d9210000001033b4af710000000a5cc104410000000766bdb60100000005ebcc6f010000000470e27b010000000766c3dc1100000002f5e28e0100000002f5ed5541000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,7,31,127],⟨[0],[1]⟩⟩,[(3428,.nested 0 1),(23986,.nested 4 5),(11993,.successor 5),(60594,.late 1 8)],0x100000036e49453c1000000352b8c7f010000003114292bc100000030500253c10000002c513c7e4100000022f9fa048100000015b9f16c010000002535d8f1810000001c6d8e3301000000104b751101000000104b7511010000000adcf8b601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,39],⟨[0],[1]⟩⟩,[(23950,.nested 4 5),(11975,.successor 5),(11081,.late 1 5),(52994,.late 1 7)],0x1000000340b4e9a01000000303263b8e10000002ce21b49010000002ce21b490100000027bad13f810000001e8fb5df810000000dc0b063010000001e8fb36e8100000016ebc77d41000000092b2042010000000dc0a56681000000092b18ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,47],⟨[0],[1]⟩⟩,[(49661,.nested 4 5),(11473,.successor 5),(38866,.late 1 7)],0x10000001e453cee810000001befd0f1c100000019ed45d88100000019ed45d8810000001840c18741000000113d57ac81000000033683f70100000022ff13412100000018ff56e561000000061f70a6010000000de0081181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,7,63],⟨[0],[1]⟩⟩,[(49716,.nested 4 5),(18884,.successor 5),(31400,.late 1 7)],0x10000001a12231a01000000182f7a4301000000168fc6a201000000168fc6a201000000168d496d010000000f8b0db2010000000186963c010000001a6e4a6901000000121638ea0100000002cc2bd801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,1],⟨[0],[]⟩⟩,[(9738,.height 6),(45713,.vote 1 2),(8557,.vote 4 5),(27537,.vote 5 6),(3020,.nested 4 5),(5435,.nested 5 6)],0x10000000a4adbed0100000008bfa1564100000007cfe5e08100000007cfe5e08100000006926ada41000000056a899d0100000002c45ffe810000000241c8990100000000f6383a01000000057bc2cb0100000003f704f88100000003f704f8810000000334a60f410000000287e0ef0100000000d7ef8a8100000000d801da01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,2],⟨[0],[1]⟩⟩,[(19389,.vote 4 5),(30131,.vote 5 6),(8629,.nested 4 5),(15532,.nested 5 6),(26319,.late 1 7)],0x1000000174412074100000016c53f132100000014f9b7d3c1000000141b87f1c10000001199a1c5c10000000e7743e381000000073ba7700100000006070a016100000002693cb2010000000bebadf2210000000b54c50bc100000009294d56c1000000073b8dcd8100000002692e0c01000000026931b581000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,7,15,15,3],⟨[0],[1]⟩⟩,[(43689,.vote 4 5),(7754,.vote 5 6),(81,.nested 4 5),(22260,.nested 5 6),(26217,.late 1 7)],0x1000000182d5bb54100000016e9f9ea61000000162e1b94c100000014efad06c100000012a0d142c10000000f141b418100000007f85dfc0100000000ee022d0100000000e26bde0100000012a46c1cc10000000f8857b9c10000000c6cd7a78100000006338640010000000005cb2781000000000000000,0x10,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,7,15,15,5],⟨[0],[1]⟩⟩,[(19601,.vote 4 5),(20535,.vote 5 6),(10233,.nested 4 5),(18420,.nested 5 6),(31211,.late 1 7)],0x10000001b971d594100000019757c38a100000017d84924c100000018dfc932c100000014df14fac1000000112791f1810000000893c724010000000725c8fce100000002dbe82a010000000d70288ac10000000add6867c10000000893d9738100000002dbf6d00100000002dbebd381000000000000000,0x40,5⟩,
  ⟨⟨[0,0,1,7,15,15,7],⟨[0],[1]⟩⟩,[(19444,.vote 4 5),(23817,.vote 5 6),(9699,.nested 4 5),(17458,.nested 5 6),(29582,.late 1 7)],0x100000019e80b584100000018215471010000001699b24e410000001699b24e4100000013c837d1c100000010425fa081000000082131a50100000006c655902100000002b5bda8010000000a4c2005c1000000082126a88100000002b5b6550100000002b5b9fe81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,1],⟨[0],[]⟩⟩,[(21341,.height 7),(16206,.vote 4 5),(12822,.vote 5 6),(19326,.vote 6 7),(5783,.nested 4 5),(10410,.nested 5 6),(14111,.nested 6 7)],0x1000000180b605e0100000017418457810000001543e033c10000001543e033c1000000127c6009810000001028b2240100000009b20d46010000000814573d4100000004d90a4c8100000008145bd121000000040a395a41000000040a2b9ea1000000019db434010000000f280140010000000d2f5b2fc10000000d2f5b2fc10000000b36b51f8100000009b1e1540100000004d8f0aa01000000040a14bb41000000019da1e48100000004d8fba681000000019dace101000000019da1e481000000000000000,0x900,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,2],⟨[0],[1]⟩⟩,[(2192,.vote 4 5),(27691,.vote 4 7),(7852,.nested 4 5),(14133,.nested 5 6),(19158,.nested 6 7),(28973,.late 1 8)],0x10000001a3024604100000019c95c49a100000017c0c2ce0100000016aeb41d0100000013facede8100000010d21aabc100000009df2d65c10000000af80eea41000000057c02e1410000000b561c5e61000000057bfe4d610000000694db3e0100000002319e6a010000000fea136ca10000000efa4926010000000c4d246b810000000a3d3f6dc1000000057bf525a1000000057c02e141000000023197170100000005da1055610000000231936d8100000002319e6a01000000000000000,0x1800,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,3],⟨[0],[1]⟩⟩,[(189,.vote 6 7),(25140,.nested 4 5),(25140,.nested 5 6),(24095,.nested 6 7),(25435,.late 1 8)],0x1000000153252cb4100000014018635c1000000135d222f21000000120473a8a10000000fd9176ae10000000dbcae14a100000003e555b0210000000a25f3af0100000001b63cb8810000000abb70ba010000000200fb3e01000000079f80f601000000004cace8010000001204181b210000000ea663cae10000000cb050e8a10000000325a56c21000000093fecf701000000011ce2e88100000009d56a02010000000167a16e010000000706272601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,5],⟨[0],[1]⟩⟩,[(13667,.vote 4 5),(4408,.vote 6 7),(17573,.nested 4 5),(22594,.nested 5 6),(20118,.nested 6 7),(21641,.late 1 8)],0x1000000132a743f010000001195db106100000010775a3fc100000011972490c10000000e9c17fd410000000cc0576301000000048ba649810000000712958581000000014067ed010000000ab362f5810000000310cea501000000059736618100000000572592010000000fe3f036410000000d14766bc10000000b64489a810000000386bd1301000000060d24cf8100000000921cc90100000009adf23f81000000026283810100000004e8eb3d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,7],⟨[0],[1]⟩⟩,[(3912,.vote 4 5),(15703,.vote 4 7),(9002,.nested 4 5),(16203,.nested 5 6),(21964,.nested 6 7),(33216,.late 1 8)],0x10000001df369aa810000001bf4d6c2810000001a3d186a810000001a3d186a810000001723e073810000001384bda6410000000b51477dc10000000c93423fc100000006499c8c010000000d3b202fe1000000064997f821000000078b8ffb010000000283d838010000000e566baf810000000bf934fe41000000064997f8210000000649a5b3c10000000283d8380100000006f183a3e10000000283d48e810000000283df8b01000000000000000,0x10,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,15],⟨[0],[1]⟩⟩,[(18929,.vote 4 5),(12619,.vote 5 6),(6310,.vote 6 7),(4582,.nested 4 5),(11237,.nested 5 6),(16561,.nested 6 7),(3737,.late 1 5),(26025,.late 1 8)],0x10000001d2ba623c10000001b622aed0100000019d826bdc100000019d826bdc10000001684a757c10000001418c17ec10000000cb13fdc810000000a93b9cba100000006589e19810000000a93be5f810000000549da9be10000000549df2fc1000000021d88d0010000000cb14e82810000000658a56c810000000549e3c3a1000000021d8c79810000000658a91601000000021d8c7981000000021d902301000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,31],⟨[0],[1]⟩⟩,[(33214,.vote 4 5),(31015,.vote 5 6),(15995,.vote 6 7),(4395,.nested 5 6),(9888,.late 1 7),(5493,.late 1 8)],0x100000010159eb7c10000000f293194e10000000e5d90e8c10000000e5d90e8c10000000ca58319c10000000b0ce4c701000000075dea3081000000044c17890100000003aeef9a0100000004e95aef410000000311d566a100000001d777cd01000000013a4fde0100000003aefa9681000000013a4fde01000000013a5ada81000000000000000,0x2c0000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,15,47],⟨[0],[1]⟩⟩,[(30999,.vote 4 5),(14640,.nested 4 5),(7320,.successor 5),(15181,.late 1 7),(28740,.late 1 8),(3119,.slope 6 7)],0x100000023ff0a4b01000000215bea95a10000001f167348010000001f167348010000001a2ddc4501000000167f692e010000000d0dd3d00100000011891a3481000000095ad1bb010000000e511d0b010000000622c995010000000a39e853810000000417310e010000000a39d6040100000004172268010000000417226801000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,63],⟨[0],[1]⟩⟩,[(58292,.vote 4 5),(5397,.late 1 7),(26006,.late 1 8),(10304,.slope 6 7)],0x10000001971ca8481000000178f15df6100000015ef58138100000015ef581381000000126ce5a2810000000eea7331810000000847c2b1010000000847c2b10100000004c550400100000008c6306a010000000543b6a6010000000543b6a601000000038279c40100000003826b1e01000000000000000,0x400000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,15,79],⟨[0],[1]⟩⟩,[(21042,.nested 5 6),(10521,.successor 6),(28073,.late 1 5),(1770,.late 1 6),(38594,.late 1 8)],0x100000037b15f15c10000003395677ae1000000300b5f86c1000000300b5f86c100000028655ff7c10000002282e3914100000014ea74f78100000014ea7ff40100000009698661010000001c3c8826810000000fafd6cf410000000fafdff70100000006465996010000000fafd6cf4100000006465243010000000646599601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,15,95],⟨[0],[1]⟩⟩,[(26515,.nested 5 6),(13257,.successor 6),(6914,.late 1 6),(53314,.late 1 8)],0x100000035c8b56dc1000000322aecb8410000002f0d9261c10000002f0d9261c100000028526f55c100000023d03bdf010000001dd84397c100000011e8169c810000000d6e100b010000001dd854aec1000000166240e2a10000000d6e1eb10100000008f414760100000008f41f7281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,15,111],⟨[0],[1]⟩⟩,[(15076,.gap 4 6),(7538,.successor 6),(27387,.late 1 5),(50000,.late 1 8)],0x10000003f115a73010000003a6bd011e1000000366b4b2201000000366b4b22010000002dc53bd10100000025f6d6760100000012fb63e8010000001fa311d1010000000e3c8aee010000001fa311d1010000000e3c8aee0100000017ba4f3181000000097db1f401000000097dc09a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,7,15,15,15,127],⟨[0],[1]⟩⟩,[(4418,.nested 0 1),(22320,.gap 4 6),(11160,.successor 6),(62101,.late 1 8)],0x10000003649ca7901000000350737642100000030951129010000002f98445d0100000029a457da0100000023f2e8d30100000016c5bc1c010000001d022f840100000011144d15010000001d022f840100000011144d150100000016117635010000000b62de0e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,1],⟨[0],[]⟩⟩,[(10665,.height 7),(52437,.vote 1 2),(26594,.vote 6 7),(3852,.wait 5 6 5),(6452,.nested 6 7)],0x10000000b6992220100000009adff720100000008ab049e0100000008ab049e01000000074bbddc0100000005f6cd788100000004b55f26c100000003c447780100000002d3359a01000000025ab27bc100000000f111de0100000006b438cc0100000004e6bd260100000004e6bd260100000003ffff5301000000032397de81000000025ab27bc100000001699acd0100000000f111de0100000000f1168501000000000000000,0x80000000000000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,2],⟨[0],[1]⟩⟩,[(8693,.wait 5 6 5),(45056,.nested 6 7),(46251,.late 1 8)],0x10000002642ee0d8100000026a1a7a86100000022fb139c8100000020768b9c810000001c8d8f2b8100000016375eebe10000000fb286498100000010a2cde8010000000b2dfee60100000002a8d504c1000000004460e201000000254bc33e6100000021c75fa3810000001b7c0ba38100000015480bd4e10000000ee563a3810000000ff7dbb3010000000aa53d220100000002201340c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,3],⟨[0],[1]⟩⟩,[(7831,.wait 5 6 5),(44918,.nested 6 7),(47251,.late 1 8)],0x10000002732cb0a4100000024fd1f3e6100000023ccd95a01000000214a4ab9010000001d43b5608100000016cf95642100000010316d6d810000001180c6db810000000bd7aed70100000002f51d804100000000857ece0100000021741ebb010000001b2dba288100000014fc5993210000000ea0f10381000000103309d8810000000accb13b0100000001ea1fe441000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,5],⟨[0],[1]⟩⟩,[(7812,.wait 5 6 5),(44950,.nested 6 7),(47238,.late 1 8)],0x1000000272aebefc100000023b40eaf410000002142ad898100000023c5b15a810000001d3cb2000100000016c8a99501000000102ab34b01000000117f674b810000000bd5e8bd0100000002eec6b7010000000082eba00100000021788d0a810000001b3103800100000014fe70e5010000000ea1f06b0100000010381a3b810000000ad0117d0100000001e8ef7701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,7],⟨[0],[1]⟩⟩,[(9126,.wait 5 6 5),(43235,.nested 6 7),(47639,.late 1 8)],0x100000027c772e66100000024eb2ca4c100000022747c716100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,15],⟨[0],[1]⟩⟩,[(5761,.vote 5 6),(60878,.vote 6 7),(3523,.wait 5 6 5),(5901,.nested 6 7),(23937,.late 1 8)],0x1000000176ebe164100000015fecc96e100000014c1e6434100000014c1e6434100000012150e70410000000f9be002a10000000d32884f710000000b5ecc2f4100000008ec8a878100000005c1057a8100000004080738010000000303b55c010000000295775041000000014aba234100000000dc7c178100000000dc7f2141000000000000000,0xc000000800000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,1],⟨[0],[]⟩⟩,[(23660,.height 8),(12974,.vote 6 7),(28463,.vote 7 8),(7366,.both 5 6),(11785,.nested 6 7),(15753,.nested 7 8)],0x10000001a8b90f10100000019aa37bb810000001775f952410000001775f95241000000146061b381000000115a476ba10000000f05a7a5810000000c799d31610000000a9a8c164100000008d62f9611000000054d48998100000007f3fe8581000000046b149911000000046b2254b100000001c471320100000010d3225e010000000e9fc358410000000e9fc358410000000c6c6452810000000a4882a3a100000008d61b7681000000064a110261000000054d388041000000046b14991100000001c4663581000000046b1bf0c100000001c46c154100000001c47711c1000000000000000,0x880000,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,2],⟨[0],[1]⟩⟩,[(8829,.gap 5 7),(25543,.nested 6 7),(32364,.nested 7 8),(33265,.late 1 9)],0x10000001edab0d1c10000001f1e13bae10000001c7e3310410000001aaf3a8e4100000017defeac41000000133fca48410000000f574885810000000d61b226410000000a75c9ea8100000004ab7a7b0100000001c32eee010000000bb00b2281000000078a16c88100000002604f8a0100000000338e3e010000001e028565e10000001b7c6bda4100000016f6fe954100000012719150410000000ea2d6ac810000000cad404d4100000009db1f3081000000042a96e001000000015c1272010000000b156068810000000722fa4c8100000001f9330e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,3],⟨[0],[1]⟩⟩,[(6839,.gap 5 7),(27599,.nested 6 7),(31933,.nested 7 8),(33629,.late 1 9)],0x10000001ed539e4c10000001d428157c10000001c69b258610000001aa0e434e100000017c3291fa1000000131c9fe6e10000000f3b7df5610000000e699340010000000b4c1ba38100000004639cf56100000001fb8f4d810000000be7d55c81000000087820488100000002496c2a0100000000610bc0010000001a84779861000000160e743fa1000000119870e6e10000000de7d4d5610000000d15ea20010000000a28f863810000000370ff9561000000013977cd810000000ac4b21c8100000007b608c881000000018754aa01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,5],⟨[0],[1]⟩⟩,[(6842,.gap 5 7),(27617,.nested 6 7),(31933,.nested 7 8),(33607,.late 1 9)],0x10000001ecd24cd410000001c565bc0c10000001a99703f610000001c623e62e100000017bc564c2100000013166e35610000000f360e5b610000000e63d6be810000000b47373281000000045f2db46100000001f7d727810000000be5b00b810000000876e557810000000247139401000000005fc97c010000001a834ef6e1000000160d4b9e2100000011974845610000000de6cd29610000000d14958c810000000a27dabe81000000036fb5fe610000000138442f810000000ac653978100000007b7525f810000000187809c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,7],⟨[0],[1]⟩⟩,[(6846,.gap 5 7),(27630,.nested 6 7),(31959,.nested 7 8),(33565,.late 1 9)],0x10000001e4c0d02e10000001c481cc5010000001a8bbf9be10000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,15],⟨[0],[1]⟩⟩,[(9449,.vote 6 7),(13305,.vote 6 8),(3910,.vote 7 8),(10329,.nested 6 7),(18592,.nested 7 8),(12911,.late 1 6),(31503,.late 1 9)],0x10000002a5c69d0a100000027b1b61f610000002565b7f6a10000002565b7f6a1000000206f061ca10000001bfd4f3aa1000000173a5421c100000013c3cd24a100000010036446610000000da447700100000007debb7c010000000e6de275e100000008a85597810000000736eef10100000002e2c5fa01000000119a8a51010000000e6de275e10000000af75b78c100000008a85597810000000736eef10100000002e2c5fa010000000736f384e100000002e2c9a38100000002e2c5fa01000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,31],⟨[0],[1]⟩⟩,[(15366,.vote 6 7),(15659,.vote 7 8),(8675,.both 5 6),(13880,.nested 6 7),(18554,.nested 7 8),(27866,.late 1 9)],0x10000001c7fd575a10000001ad37f1de1000000196294c7a1000000196294c7a100000016455419a1000000133a516f1100000011b145ddb10000000da7f1c2f10000000c7d1d1ee10000000a68439ed1000000063e8a1301000000095ddf0aa1000000053422d711000000053422d7110000000214d640010000000a6857fdb1000000063e9a5ee100000005342bfed10000000214dd930100000005342e0e310000000214df38e10000000214df38e1000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,47],⟨[0],[1]⟩⟩,[(10872,.vote 5 6),(39801,.vote 6 7),(29964,.vote 7 8),(1307,.nested 6 7),(2739,.both 7 8),(15316,.late 1 9)],0x10000001355974921000000126a29eda1000000119f658d21000000119f658d210000000fe933d1210000000e330215210000000d21d022410000000b56ca9ca100000009a9f210e1000000076a5f84510000000613d246a10000000526f64bb100000003962623e1000000043d40957100000002db2e5ee10000000157a85091000000011866f441000000005d7588e1000000005d7be281000000000000000,0xc80000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,63],⟨[0],[1]⟩⟩,[(9773,.vote 5 6),(41376,.vote 6 7),(30499,.vote 7 8),(803,.nested 6 7),(1683,.both 7 8),(15867,.late 1 9)],0x1000000142864d25100000013347f3f3100000012626f715100000012626f7151000000109c7a10510000000ed684af510000000da35d47c10000000bfd840cc10000000a446106e1000000082a023f51000000069ed18ea100000005548c96b100000003a59031e100000004c4f62a710000000332b174e100000000ac4ca84100000000396ea4e100000000396f5e81000000000000000,0xc800000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,1],⟨[0],[]⟩⟩,[(29381,.height 9),(28193,.vote 8 9),(9514,.both 5 6),(4407,.successor 6),(9338,.wait 7 8 7),(19167,.nested 8 9)],0x10000002305440fa100000021f31469210000001f33935d610000001f33935d610000001b61e2ab2100000017a433a50100000014ed49d6d1000000108bc603810000000e756ec121000000111f481e610000000b6a3960010000000e756103410000000921bc82010000000b6a2dec7100000006d955c2810000000a45f430a100000005b51e19e100000005b512a651000000024873240100000015fe87ace10000001351108ca10000001351108ca100000010a3996c610000000e0a23f8410000000c8e44ee51000000088e330581000000079c1555210000000a45eeb26100000005b5198601000000079c079741000000036c9ca80100000005b50e127100000002486f7a8100000005b510e631000000024871bd810000000248689441000000000000000,0x2000,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,2],⟨[0],[1]⟩⟩,[(29080,.wait 5 6 5),(5845,.wait 7 8 7),(32242,.nested 8 9),(32834,.late 1 10)],0x10000001e4f78ea210000001e974d5d210000001bfe00d0610000001a30c71561000000176c008ce100000013280a96610000001205155b010000000967f575610000000825a10f41000000168cc7e5a10000000af4f2ba810000000dd3daf081000000056239ed8100000012d857cfc100000007f76c49010000000a5d535b8100000001b19308c1000000075fccea010000000021dfe0010000001dbb1e2d210000001b32c1906100000016b1b13ce1000000127eab3661000000116ca5eb0100000008e075f56100000007af117f4100000016163855a10000000a8f531a810000000d5d4b6081000000050d8a3d810000001283a81fc100000007b3ac890100000009f7b3bb81000000016dd348c1000000071c0d2a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,3],⟨[0],[1]⟩⟩,[(31029,.wait 5 6 5),(4992,.wait 7 8 7),(31409,.nested 8 9),(32570,.late 1 10)],0x10000001d1fa6b0c10000001b9b55a1610000001acccc47e1000000190b7d166100000016484ee121000000121716c3c10000001132893c010000000867916381000000076838bbc10000001704481f510000000ae113b9810000000dc5d18c810000000533f12c4100000013b4c0f951000000082dc4a3810000000ace35b2c100000001bd4dcc01000000081ae69cc100000000426ed601000000193e3343e100000014daed482100000010caec95c10000001007967901000000075dd60b81000000067fb4cec1000000161bc432510000000a19c737810000000cdd4d9f81000000048ddc1541000000130eabe25100000007a8e6f7810000000a06e930c10000000138702001000000079608f0c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,5],⟨[0],[1]⟩⟩,[(31058,.wait 5 6 5),(5004,.wait 7 8 7),(31383,.nested 8 9),(32555,.late 1 10)],0x10000001d14e925e10000001ab043522100000019014536410000001ac23530c1000000163e554281000000120dce8a01000000112acb9d41000000085f5c420100000007617db841000000170772c1810000000ae1ebce810000000dc026eac10000000530096ac100000013b569cd01000000082c7b0c810000000ad36a498100000001bf505501000000081df9878100000000430ff801000000192fd560c100000014cd7d6e8100000010be7eb2010000000ffd03c14100000007531c62010000000676c5d441000000161cbadd810000000a18bbe6810000000cd56f06c10000000488617ec1000000130dc1e10100000007a65b1c810000000a0a3a618100000001393065010000000797d99781000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,95,7],⟨[0],[1]⟩⟩,[(31094,.wait 5 6 5),(5008,.wait 7 8 7),(31385,.nested 8 9),(32512,.late 1 10)],0x10000001c8f4c25410000001a9b8b854100000018ed1f254100000018ed1f2541000000162b6dcc0100000011fc371681000000111b7b5bc1000000085001e6810000000754650fc10000001701c565810000000ada9c79810000000db50efa410000000527692a4100000013b1af658100000008273eb7810000000ace71bc8100000001ba6a1001000000081b13fa8100000000407cca0100000014c8bf750100000010b9c724810000000ff949cec1000000074e0ebe810000000672b04cc1000000162010a2810000000a19261b810000000cd35a374100000004863131410000001310776c8100000007a64523810000000a0cfb5e810000000139707c01000000079a1a6681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,15],⟨[0],[1]⟩⟩,[(2249,.height 5),(14125,.both 5 6),(24400,.nested 8 9),(17413,.late 1 8),(41813,.late 1 10)],0x10000003a970f23d10000003708ad5c1100000033b83ecad100000033b83ecad10000002cd96e71d100000026c6d7be6100000020996c60110000001bc9be511100000016de89bfd1000000205d0e0b7100000015e6f9be0100000016de7adf310000000eec82145100000015e6e7e3b10000000d63013b810000001183a3bcb100000009baf31b0100000009bae43a6100000003e4613e010000001bc9ac76c100000016de7adf3100000012957cdec10000000eec82145100000015e6e7e3b10000000d63013b810000000eec703a01000000074d00a9210000000d62f25ae100000006d139580100000009bae43a6100000003e4613e0100000003e4555721000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,31],⟨[0],[1]⟩⟩,[(5259,.vote 8 9),(15611,.both 5 6),(7232,.successor 6),(19192,.nested 8 9),(16758,.late 1 8),(35950,.late 1 10)],0x100000034fb83d9c100000031d152c8410000002f1786edc10000002f1786edc100000029338a01c1000000237060f4b10000001fbab140710000001909bd50c1000000165d64feb10000001b1a092e4100000011bcbe6b81000000165d6c79810000000da948d53100000011bcc765510000000a3ef1638100000010db164bd1000000095d404a01000000095d47c4d100000003bee68401000000149a0a46810000000c7c5cb33100000010db164bd1000000095d404a010000000c7c65ad01000000059e5fc1e1000000095d47c4d100000003bee68401000000095d47c4d100000003bee6840100000003beec7fe1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,47],⟨[0],[1]⟩⟩,[(38983,.vote 5 6),(28214,.vote 8 9),(10935,.late 1 8),(10935,.late 1 9),(10935,.late 1 10)],0x1000000230872da0100000021103141210000001f5de3db010000001f5de3db010000001bb354dc010000001808c5dd01000000142a127a8100000013255c89010000000f7acd8a010000000d7161a7010000000c388752010000000eaa3bfc0100000009c6d2a801000000088df8530100000007551dfe010000000825af8c01000000061c43a90100000003aa8eff010000000271b4aa010000000a976436010000000825af8c01000000061c43a90100000003aa8eff010000000271b4aa010000000271b4aa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,63],⟨[0],[1]⟩⟩,[(38118,.vote 5 6),(27872,.vote 8 9),(11336,.late 1 8),(11336,.late 1 9),(11336,.late 1 10)],0x10000002451553001000000224695b70100000020845b280100000020845b28010000001cb761200100000018ea67180100000014e75f2c0100000013d919b801000000100c1fb0010000000def94c8010000000cab4170010000000f33e820010000000a229ac00100000008de4768010000000799f4100100000008722ba0010000000655a0b80100000003ccfa08010000000288a6b00100000008722ba0010000000655a0b80100000003ccfa08010000000288a6b0010000000288a6b001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,95],⟨[0],[1]⟩⟩,[(2593,.vote 5 6),(25772,.both 5 6),(23878,.late 1 8),(23878,.late 1 9),(23878,.late 1 10)],0x10000004263b2b7410000003e1696ba810000003a623ba1410000003a623ba1410000003260c48b410000002a957f4d0100000023c001af210000001cee59d34100000018046c590100000026d7826e21000000180465420100000018dd302c810000000d57ca058100000019498aff410000000d57c67a0100000019498aff410000000d57c67a010000000e66bb426100000005564f640100000019498aff410000000d57c67a010000000e66bb426100000005564f64010000000e66bb426100000005564f6401000000062f133781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,127],⟨[0],[1]⟩⟩,[(32066,.vote 5 6),(17974,.both 5 6),(16653,.late 1 8),(16653,.late 1 9),(16653,.late 1 10)],0x10000002e4d231ba10000002b4d33840100000028b7cc76a100000028b7cc76a1000000232275d1a10000001db2eb1e8100000018eeca2591000000142d53bba100000010c0068a810000001ad7d24f0100000010c003ef010000001157350441000000094e3c60c1000000117064d261000000094e3b1301000000117064d261000000094e3b130100000009e5698cc100000003b8e46e01000000094e3b130100000003b8e46e0100000003b8e46e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,159],⟨[0],[1]⟩⟩,[(791,.height 5),(23967,.both 5 6),(11103,.successor 6),(37621,.late 1 9),(26519,.late 1 10)],0x1000000413799b8810000003d5daf100100000039f5e8df8100000039f5e8df8100000032b43806810000002ba4ed55b100000028810c58b10000001cbcbf535100000019af7271810000002099d4bc7100000013c20313010000002099d023e100000013c20802710000001aac6543910000000ed180798100000013c225ab9100000008e424df010000000ed19d4df100000005ed6dea0100000013c214a20100000008e41750610000000ed18afe7100000005ed5f440100000005ed765461000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,191],⟨[0],[1]⟩⟩,[(10899,.vote 5 6),(34041,.vote 6 7),(27530,.late 1 9),(27530,.late 1 10)],0x10000003b08fb570100000037baa3038100000034e1b3db0100000034e1b3db010000002eba6c5f01000000289324e301000000226bdd670100000021d8092a010000001bb0c1ae01000000189d1df0010000001482ee48010000001bb0c1ae010000001482ee48010000001482ee48010000000f6232b6010000000c4e8ef801000000093aeb3a01000000093aeb3a010000000627477c01000000093aeb3a010000000627477c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,223],⟨[0],[1]⟩⟩,[(31372,.wait 5 6 5),(34314,.late 1 9),(34314,.late 1 10)],0x1000000442c800a81000000400d98d7010000003c81098e810000003c81098e8100000034d59312810000002d7e4d85010000002954666d010000001d7efeb00100000019551798010000002a2f185d410000001990e0480100000023d44ebf0100000013d4ffea010000002283a46b81000000132ca836010000001990ef85810000000b8131ba01000000132cb4e94100000007ab767c01000000132cb4e94100000007ab767c0100000007ab80a501000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,95,255],⟨[0],[1]⟩⟩,[(28813,.both 5 6),(35593,.late 1 9),(35593,.late 1 10)],0x1000000485bc608c100000044158cf40100000040672032c100000040672032c100000038727a5cc100000030ba6b6e510000002cb3e306010000002057f1f3310000001bd83bbbc10000002a7417d9e10000001a84d3740100000025860dde2100000015e0c0ce210000002295ad3b5100000013e39e9701000000188da2b8610000000beef8c10100000012d8d7fe2100000007f4a5d60100000007f4a5d601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,351],⟨[0],[1]⟩⟩,[(11032,.height 5),(16424,.both 5 6),(7609,.successor 6),(28663,.late 1 8),(36272,.late 1 10)],0x100000046de9a518100000042f87749e10000003e612b64810000003e612b648100000035e3bc77810000002d88d71301000000274a8898410000001ee9f266810000001a7a44bd0100000024164fe2c1000000167d4b30010000001a7a4724010000000da9fb5c01000000167d4eca810000000a75dc3a010000001f619848810000001224835c810000001224865d41000000081b80200100000010044969c100000006681c2a0100000006681e9101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,383],⟨[0],[1]⟩⟩,[(23698,.wait 7 8 7),(13342,.late 1 8),(62960,.late 1 10)],0x10000004ce22f33c1000000484d525c81000000445b2aa9c1000000445b2aa9c10000003bd4261fc1000000334d2195c10000002b05b5d9810000002e07d5a9c100000025c069ed8100000027136a988100000020c8b6cb4100000019787b2a0100000014332f3e0100000015862fe9010000000fcfe3c40100000026f6b9e9410000001c8f8cb261000000151be670010000000e1299a00100000008c6a3bb81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,479],⟨[0],[1]⟩⟩,[(37119,.height 5),(8327,.wait 5 6 5),(54554,.late 1 10)],0x100000054caf6f421000000518465c4610000004a8c2dd9210000004a8c2dd921000000404d64be210000003624f4624100000030fa63b941000000217ab0ae010000001c502005010000002ee9f2f641000000186335b8010000002b30ffe2410000001686bc2e0100000025daa4d161000000124a684a0100000025daa4d161000000124a684a010000001c286c8dd10000000c319adc010000000a55226241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,95,511],⟨[0],[1]⟩⟩,[(6238,.height 5),(10001,.nested 0 1),(83762,.late 1 10)],0x10000005fb277aa81000000604196d8c1000000586edfc20100000056329cbc010000004e5ff4120100000044510862010000003a9b58ef01000000382ab344010000002ece400e0100000030e5a97c010000002571ccd80100000030e5a97c010000002571ccd801000000272ffa09010000001c1559a201000000272ffa09010000001c1559a2010000001d7a4a960100000012b8e66c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,1],⟨[0],[]⟩⟩,[(47562,.height 9),(5207,.wait 7 8 7),(47232,.nested 8 9)],0x100000036a5a33f410000003401fa7f4100000030030c614100000030030c6141000000296075834100000022bddea5410000001c2de978c10000001c11f6ee81000000157d5955a1000000157d5955a10000000eccc93281000000184958a001000000123bbaf701000000123bbaf7010000000c2e1d4e01000000016ba8ec410000000012e1fc0100000036345757410000002f9b3177410000002f9b31774100000029020b97410000002268e5b7410000001be26188c10000001bc66efe81000000153b4263a1000000153b4263a10000000e94233e810000001810b2ac01000000120c860101000000120c8601010000000c085956010000000145e4f441000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,2],⟨[0],[1]⟩⟩,[(6871,.wait 7 8 7),(46183,.nested 8 9),(46946,.late 1 10)],0x1000000334869b62100000033b09b72810000002ff8c456010000002d641d2381000000296f4df6c100000022e5d797810000001c74f729c10000001c50163f8100000015d910556100000015d91055610000000f3d298101000000173f2f6b01000000117a4dc0c1000000117a4dc0c10000000bb56c168100000002055bd841000000002ba8c20100000032aaa6e6810000002f08a42b010000002895022cc10000002221602e810000001bc65421c10000001ba1733781000000154041ae61000000154041ae610000000eba2f3b0100000016bc352501000000110d27dbc1000000110d27dbc10000000b5e1a928100000001ae0a5441000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,3],⟨[0],[1]⟩⟩,[(6341,.wait 7 8 7),(45858,.nested 8 9),(47801,.late 1 10)],0x1000000346165ca010000003226a24e6100000030f5cd91410000002e65cc8e410000002a563414c100000023b69a98410000001d2db190410000001d0ba8e181000000167d13bc61000000167d13bc610000000fcc75e8810000001817e86001000000122db9c281000000122db9c2810000000c438b2501000000026b3a40c1000000006f2dea010000002e92510a41000000282a4e82c100000021c24bfb410000001b70f9e8410000001b4ef1398100000014f7f3096100000014f7f309610000000e7eec2a8100000016ca5ea2010000001117c6f9810000001117c6f9810000000b652f5101000000018cde6cc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,5],⟨[0],[1]⟩⟩,[(6360,.wait 7 8 7),(45841,.nested 8 9),(47799,.late 1 10)],0x1000000346350162100000030e0a388210000002e67d510c100000030f797d2410000002a582c1c8100000023b8c066c10000001d30168d010000001d0df3c301000000167f997241000000167f9972410000000fcf1c57810000001815e05b01000000122c6aad41000000122c6aad410000000c42f4ff81000000026e222201000000007009a4010000002e8f62cc410000002827fbe88100000021c09504c10000001b6feffd010000001b4dcd330100000014f777b44100000014f777b4410000000e7eff6b8100000016c5c36f01000000111452934100000011145293410000000b62e1b781000000018e0eda01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,7],⟨[0],[1]⟩⟩,[(6367,.wait 7 8 7),(45870,.nested 8 9),(47763,.late 1 10)],0x100000033b13835c100000030d30a01a10000002e5ab58cc10000002e5ab58cc10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,127,15],⟨[0],[1]⟩⟩,[(7655,.wait 7 8 7),(44973,.nested 8 9),(47372,.late 1 10)],0x10000003289b68e410000002fb18af5c10000002d3e63aa410000002d3e63aa4100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,31],⟨[0],[1]⟩⟩,[(9082,.wait 7 8 7),(43280,.nested 8 9),(47638,.late 1 10)],0x10000003210340be10000002f33f1b9a10000002cbd44e9e10000002cbd44e9e1000000276a55c7e1000000221766a5e10000001e81b6d4e10000001be5d7db6100000017e0d8362100000017e0d83621000000113ff99761000000170c006401000000118757c401000000118757c4010000000c02af240100000003fe3c59e100000000f95de4010000001ac92ab08100000014a4fb03c100000014a4fb03c10000000e80cb5701000000141fe6b8010000000f17ed0a010000000f17ed0a010000000a0ff35c0100000002386bfd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,47],⟨[0],[1]⟩⟩,[(24739,.vote 8 9),(20075,.nested 8 9),(10017,.late 1 8),(37631,.late 1 10),(7538,.slope 7 8)],0x100000030f821eef10000002e1bb842f10000002ba4e98ef10000002ba4e98ef10000002651b12ef100000020fe78cef10000001b414283310000001d243eff8100000017417033410000001622435ac1000000115ea167010000001237d076610000000fb23a61c10000000e930d89410000000bc5ac3e8100000009cf559c8100000003ec8ff8010000000f684ac5010000000b7bc3f4c1000000078f3d248100000005e2d275c100000003ec8c4e8100000003ec815201000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,63],⟨[0],[1]⟩⟩,[(33373,.vote 8 9),(1775,.wait 7 8 7),(17953,.nested 8 9),(8278,.late 1 8),(33397,.late 1 10),(5224,.slope 7 8)],0x10000002b012679d100000028808ce8b10000002658d1a8d10000002658d1a8d100000021b07cd7d10000001d082806d1000000182604b0510000001906adca4100000014e385582100000013b7e5da610000000fccc0c1b1000000100156c3210000000dceb36c410000000ccde192c10000000a5b09c58100000008a13eecd10000000373b678010000000a8861f021000000072b7895b1000000052d6b404100000003739cd5810000000373af1241000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,95],⟨[0],[1]⟩⟩,[(15887,.vote 5 6),(15841,.vote 8 9),(18064,.both 5 6),(16736,.late 1 8),(16736,.late 1 9),(16736,.late 1 10)],0x100000030670117010000002d633dab010000002aca8ab7010000002aca8ab701000000252e1457010000001fb79a5c010000001aed664d810000001625d5df0100000012b42c94010000001cbf99710100000012b4354001000000134c227e010000000b38e86a01000000134c2b2a010000000b38ecc001000000095a1aa00100000003bda440010000001186acb101000000095a1aa00100000009f2108a0100000003bda4400100000003bda44001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,127],⟨[0],[1]⟩⟩,[(49396,.vote 5 6),(16803,.vote 8 9),(5141,.wait 7 8 7),(9389,.nested 8 9),(18784,.late 1 10),(486,.slope 7 8)],0x10000001554a666410000001433ea4241000000133b3c4641000000133b3c46410000001121d226410000000f086806410000000ce44195b10000000c31c058c10000000a262226210000000a26222621000000088723395100000009b6dd92c100000006c60414c100000006c60414c10000000590bf1b810000000454f2da71000000021996120100000003472c0c51000000015d92f781000000015d929cc1000000000000000,0x4080000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,159],⟨[0],[1]⟩⟩,[(17204,.vote 6 7),(13224,.vote 8 9),(34786,.late 1 9),(34786,.late 1 10)],0x100000049dd79320100000045b00f4c81000000421700a601000000421700a6010000003a50881a01000000328a0f8e010000002ac39702010000002ac397020100000022fd1e760100000022fd1e76010000001b36a5ea010000002365f60f810000001cdf9618010000001cdf96180100000015a7b092010000000ba9b4d20100000007c6788c010000000f8cf118010000000ba9b4d2010000000ba9b4d20100000007c6788c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,191],⟨[0],[1]⟩⟩,[(28230,.vote 6 7),(35885,.late 1 9),(35885,.late 1 10)],0x10000004c32e2350100000047e3af0d41000000442d870701000000442d8707010000003c282bd9010000003422d0ab010000002c1d757d010000002c1d757d0100000024181a4f01000000234ac464010000001abc854401000000234ac464010000001abc8544010000001c12bf2101000000140d63f3010000000c0808c50100000008055b2e010000000c0808c50100000008055b2e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,223],⟨[0],[1]⟩⟩,[(16103,.vote 8 9),(14586,.both 5 6),(34656,.late 1 9),(34656,.late 1 10)],0x100000048e6d747c100000044bd6c7fc10000004127cf07c10000004127cf07c10000003968c6c7c100000031c86a9ce10000002b3409c9a100000025d56c4b210000001fd65f2e41000000265b9b66410000001b1c9ce00100000026990a29410000001aca67c5c10000002180d146a10000001610a577810000000b9e8c600100000007bf0840010000000f1e82a64100000007bf084001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,255],⟨[0],[1]⟩⟩,[(34606,.vote 6 7),(32697,.late 1 9),(32697,.late 1 10)],0x1000000456de7a1010000004180b668410000003e1ef7ab010000003e1ef7ab0100000036d007b5010000002f8117bf01000000283227c901000000283227c90100000020e337d30100000020281fd401000000185c75340100000020e337d301000000199447dd01000000199447dd01000000124557e7010000000af667f101000000074eeff601000000074eeff601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,383],⟨[0],[1]⟩⟩,[(56258,.vote 7 8),(81,.wait 7 8 7),(43661,.late 1 10)],0x100000035a39c76e100000033047bdf0100000030c275bfe100000030c275bfe10000002be14f08e100000027002851e1000000221f3940c1000000222152dde10000001d4063ccc10000001d4063ccc100000018618e58c1000000185c7c8701000000137da71301000000137da713010000000e9ed19f0100000009cc71118100000009c24d6e01000000000511d1c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,127,511],⟨[0],[1]⟩⟩,[(3449,.height 5),(10298,.nested 0 1),(86253,.late 1 10)],0x10000005ff88dabe1000000608bdf160100000058d2ba9ce100000056857900e10000004ecc558ae100000044c5f078e10000003af20113a100000039d64f0a0100000030329733010000003118d61201000000268edf5c010000003129484681000000268edf5c01000000275439d2010000001ceb2785010000001ceb27850100000013476fae01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,159],⟨[0],[1]⟩⟩,[(17605,.nested 6 7),(8803,.successor 7),(28932,.late 1 6),(6925,.late 1 7),(37735,.late 1 9)],0x1000000416baa58010000003d0075830100000039322e700100000039322e700100000030f8b2880100000028bf36a00100000023915a276100000019124cb781000000158e57ec41000000158e68670100000009b34f8a010000001d19b23141000000102ab3c061000000102ac17c010000000677809801000000102ab3c0610000000677759b810000000677809801000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,31,191],⟨[0],[1]⟩⟩,[(17173,.nested 6 7),(8587,.successor 7),(22093,.late 1 7),(52147,.late 1 9)],0x100000046b1c3f441000000423c9934410000003e65bdf4410000003e65bdf4410000003619b7f4410000002dcdb1f44100000026f22db901000000274fedf781000000207469bc4100000013791e2f810000000e9ad78e01000000207458a5410000001857411c610000000e9ac8e80100000009bc85f00100000009bc7af381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,223],⟨[0],[1]⟩⟩,[(17377,.gap 5 7),(23935,.late 1 6),(58688,.late 1 9)],0x1000000482aa40e8100000043349db5e10000003eeec721810000003eeec7218100000035b2ea34810000002c770d478100000027d9227a8100000019ff536d81000000156168a081000000215e69e9010000000fcae95a0100000025e674200100000013ad3b40010000001bf08eb0010000000d1e278001000000093be44001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,31,255],⟨[0],[1]⟩⟩,[(15989,.vote 6 7),(8097,.nested 0 1),(8097,.nested 6 7),(67818,.late 1 9)],0x1000000450e378ce100000045820cbe210000003fbd122e610000003dedc1c8610000003828c8506100000030947e726100000029415be2c100000028ea7ccfa100000021901cfe610000001c0e02f88100000014ed8d34010000002125151761000000190002198100000016bcdd9a010000000f2893bc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,47],⟨[0],[1]⟩⟩,[(65270,.vote 4 5),(24957,.late 1 8),(9774,.slope 6 7)],0x100000013094b7a010000001189ac3821000000103f44f301000000103f44f3010000000d753e6c010000000aab37e50100000005172ad7010000000364c73a01000000024d24500100000005172ad7010000000364c73a010000000346e8be01000000022f45d401000000000000000,0x48000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,1],⟨[0],[]⟩⟩,[(29621,.height 8),(41762,.vote 7 8),(10698,.wait 6 7 6),(17920,.nested 7 8)],0x10000001fd38969510000001ed33069510000001c03e63a510000001c03e63a510000001834430b5100000014649fdc5100000010908b3a4100000010c6b754210000000d13c9cbe10000000a763b710100000007d8aac0010000000689e01161000000029d895e0100000012bfda9351000000103efc1351000000103efc13510000000dbe1d93510000000b3d3f135100000008b7ef204100000008ee1b3a210000000689f260e100000003ec640601000000029d980401000000029d904981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,2],⟨[0],[1]⟩⟩,[(8989,.gap 6 7),(44826,.nested 7 8),(46185,.late 1 9)],0x10000002c62376ac10000002cbdd7e1210000002919c8a90100000026988af20100000022afccc2810000001c45d0dc0100000015dbd4f58100000015dbd4f5810000000f71d90f0100000010882eb8810000000b1f603901000000029de14201000000004dc33a010000002b122622210000002794f887010000002151de3d810000001b0ec3f40100000014cba9aa8100000014cba9aa810000000e888f61010000000fc5c6a7810000000a83d9c50100000002025ace01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,3],⟨[0],[1]⟩⟩,[(8172,.gap 6 7),(44680,.nested 7 8),(47147,.late 1 9)],0x10000002d6e3ade010000002b394e6be10000002a08b5360100000027898e2a0100000023843ebf010000001cffc84801000000167b51d101000000167b51d1010000000ff6db5a01000000115d248b010000000bc27b980100000002edee6c01000000008d29b2010000002746e4bc010000002109031e010000001acb218001000000148d3fe201000000148d3fe2010000000e4f5e44010000000ffc3c4e010000000aa828340100000001d39b0801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,5],⟨[0],[1]⟩⟩,[(8142,.gap 6 7),(44708,.nested 7 8),(47150,.late 1 9)],0x10000002d6b27838100000029f6821ac100000027864b34010000002a05d8ca0100000023811915010000001cfc596001000000167799ab01000000167799ab010000000ff2d9f601000000115f253d010000000bc357520100000002e95a8c01000000008bbb7c01000000274b2f5e01000000210c4d67010000001acd6b7001000000148e897901000000148e8979010000000e4fa782010000001001d087010000000aabe05a0100000001d1e39401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,7],⟨[0],[1]⟩⟩,[(8158,.gap 6 7),(44745,.nested 7 8),(47097,.late 1 9)],0x10000002cb8537c0100000029e46207a10000002774dec1010000002774dec10100000023717490c10000001cedf54b01000000166a760541000000166a7605410000000fe6f6bf810000001154de03410000000bbac5b78100000002dff8340100000000869520010000002113d580c10000001ad3a0cb0100000014936c154100000014936c15410000000e53375f8100000010046933410000000aad9b778100000001d2cdf401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,15],⟨[0],[1]⟩⟩,[(9505,.gap 6 7),(43088,.nested 7 8),(47408,.late 1 9)],0x10000002c8fe2b38100000029b72971810000002743882381000000274388238100000021f72d93810000001ddf037f81000000175e787381000000175e78738100000010dded67810000001149004b010000000bd865f20100000003dcd74f8100000000f73140010000001a33ab1601000000142eb8aa01000000142eb8aa010000000e29c63e010000000edf052b0100000009ea037201000000021fe16601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,31],⟨[0],[1]⟩⟩,[(22654,.vote 6 7),(26035,.vote 7 8),(234,.successor 5),(6365,.both 6 7),(14179,.nested 7 8),(4761,.late 1 7),(25772,.late 1 9)],0x10000001f56ed8b210000001d819866410000001bed5f2c210000001bed5f2c210000001883d0cd210000001520f44c210000001223810df1000000126ed0cc010000000f8c23c2610000000a5d66965100000007c60bd1a1000000067a737de100000002975b56010000000911c160f100000007c611c06100000003e3023f5100000002975525a10000000297677521000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,7,7,15,63,63,127,5,0,0,0] [0,0,1,7,15,15,31,63,31,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.all validated39)) (Vetted.join (Vetted.all validated40) (Vetted.all validated41)))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated42) (Vetted.all validated43)) (Vetted.join (Vetted.all validated44) (Vetted.all validated45))) (Vetted.join (Vetted.join (Vetted.all validated46) (Vetted.all validated47)) (Vetted.join (Vetted.all validated48) (Vetted.all validated49)))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H4_R1.H1 := by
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
