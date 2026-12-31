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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,15,15,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,95],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255],true⟩ [⟨[],[0]⟩]]],.leaf ⟨[0,0,1,7,15,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,15,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,15,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,31,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,63],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,255],true⟩ [⟨[],[0]⟩],.reserve,.reserve],.reserve,.reserve],.reserve]]]]],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,7,15,15,31,63,31,0,0,0,0] [0,0,1,7,15,31,63,63,127,255,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,63],⟨[],[0]⟩⟩,[(3290,.height 7),(22913,.height 8),(63986,.vote 5 6),(9811,.slope 7 8)],0x100000017cd3c2a0100000014df8fa90100000014df8fa90100000011f1e3280100000011f1e328010000000f0436a7010000000c168a2601000000063b312401000000063b312401000000034d84a30100000004648dbe0100000002edb3d40100000002eda52e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,95],⟨[],[0]⟩⟩,[(44460,.height 8),(55488,.vote 6 7),(52,.gap 6 7)],0x100000031aba514010000002cb3a250010000002cb3a2500100000027bb9f8c0100000027bb9f8c0100000022c39cc8010000001dcb9a040100000018d5141c0100000013db947c010000000ee50e940100000009f5f8f80100000009f00588010000000002f9b801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000399923dc01000000327bffb381000000327bffb3810000002b5edb8b010000002441b762810000001d24933a010000001d24933a0100000016076f118100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e401000000362916e4010000002f63f407810000002f63f40781000000289ed12b0100000021d9ae4e810000001b148b72010000001b148b7201000000144f689581000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa0100000038169daa01000000311676c541000000311676c5410000002a164fe081000000231628fbc10000001c160217010000001c160217010000001515db32410000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000037ab9d160100000030b629734100000030b629734100000029c0b5d08100000022cb422dc10000001bd5ce8b010000001bd5ce8b0100000014e05ae84100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,1],⟨[],[0]⟩⟩,[(51512,.height 9),(48488,.nested 8 9)],0x10000003d850dd0010000003991b3900100000036dc13340100000032751e3a0100000032751e3a010000002b5888e401000000243bf38e010000001d1f5e38010000001d1f5e38010000001602c8e2010000001602c8e2010000000ee6338c0100000000ad08e00100000036308730010000002f6a764a010000002f6a764a0100000028a465640100000021de547e010000001b184398010000001b18439801000000145232b201000000145232b2010000000d8c21cc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,2],⟨[],[0]⟩⟩,[(51501,.height 9),(48499,.nested 8 9)],0x10000003c9a39d881000000362b531861000000398e8de601000000327234fcc10000002fbc6c58410000002b55dc13810000002439832a410000001d1d2a41010000001d1d2a41010000001600d157c10000001600d157c10000000ee4786e8100000000abc69c010000003633acda010000002f6d373ec100000028a6c1a38100000021e04c08410000001b19d66d010000001b19d66d01000000145360d1c1000000145360d1c10000000d8ceb3681000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,3],⟨[],[0]⟩⟩,[(51464,.height 9),(48536,.nested 8 9)],0x10000003c1a555e01000000362013c30100000036cda7cc0100000032686a46010000002fb21a22010000002b4cdc9c0100000024314ef2010000001d15c148010000001d15c1480100000015fa339e0100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000021e6e9c2010000001b1f2168010000001b1f2168010000001457590e010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,5],⟨[],[0]⟩⟩,[(51442,.height 9),(48558,.nested 8 9)],0x10000003b9f457601000000361963b9c1000000356bbb8c810000002fabf71681000000326297cb810000002b4782fb01000000242c6e2a810000001d11595a010000001d11595a0100000015f644898100000015f64489810000000edb2fb90100000000a50618010000002f7bfc5f8100000028b36a9b0100000021ead8d6810000001b224712010000001b224712010000001459b54d810000001459b54d810000000d91238901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,7],⟨[],[0]⟩⟩,[(51406,.height 9),(48594,.nested 8 9)],0x10000003b1f65dd810000003560a913810000003560a913810000002fa1ec49810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,15],⟨[],[0]⟩⟩,[(52688,.height 9),(47312,.nested 8 9)],0x10000003b7bf7600100000035988cf00100000035988cf0010000002fb52280010000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,31],⟨[],[0]⟩⟩,[(52490,.height 9),(47510,.nested 8 9)],0x10000003972e5d201000000339525940100000033952594010000002db76556010000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,47],⟨[],[0]⟩⟩,[(86047,.height 8),(13953,.height 9)],0x100000067b39a86010000005c8694a6010000005c8694a60100000051598ec60100000051598ec601000000462c88e6010000003aff8306010000002fd27d26010000002fd27d260100000024a577460100000024a57746010000001978716601000000031e65a60100000026774c34010000001cd9792701000000133ba61a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,63],⟨[],[0]⟩⟩,[(86301,.height 8),(13699,.height 9)],0x100000067a511d2010000005c780bf2010000005c780bf201000000514b061201000000514b061201000000461e0032010000003af0fa52010000002fc3f472010000002fc3f472010000002496ee92010000002496ee92010000001969e8b201000000030fdcf2010000001cef463501000000134a2ece01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,95],⟨[],[0]⟩⟩,[(87097,.height 8),(12903,.height 9)],0x1000000677785aa010000005c4a7fca010000005c4a7fca01000000511d79ea01000000511d79ea0100000045f0740a010000003ac36e2a010000002f96684a010000002f96684a010000002469626a010000002469626a01000000193c5c8a0100000002e250ca010000001d339871010000001377baf601000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de010000005c0961de0100000050dc5bfe0100000050dc5bfe0100000045af561e010000003a82503e010000002f554a5e010000002f554a5e010000002428447e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,47],⟨[],[0]⟩⟩,[(9778,.height 5),(53094,.height 7),(24752,.nested 5 6),(12376,.successor 6)],0x1000000385e59ec01000000315791a401000000315791a4010000002a50c95c010000002a50c95c01000000234a0114010000001e565798010000000da6da9e0100000016c0c1b2010000000919e714010000000919e71401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 5 6)],0x100000037f6dbc80100000031befc400100000031befc40010000002b871cb8010000002b871cb801000000254f3d30010000001f175da80100000012a79e980100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,0],⟨[],[0]⟩⟩,[(51473,.height 7),(48527,.nested 6 7)],0x1000000326acc03c10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,0],⟨[0],[]⟩⟩,[(51473,.height 6),(48527,.nested 5 6)],0x10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,1],⟨[],[0]⟩⟩,[(51387,.height 7),(48613,.nested 6 7)],0x10000002f28b874810000002b3a22e8810000002882b8c90100000024203c37c100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,2],⟨[],[0]⟩⟩,[(52753,.height 7),(47247,.nested 6 7)],0x10000002fc7bb3e0100000029397ccf610000002c86546981000000254f1e0f4100000022ab3e60c10000001e17e7b50100000016e0b15ac10000000fa97b0081000000013b0e4c01000000279a1b398100000021006c05410000001a66bcd10100000013cd0d9cc10000000d335e6881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,3],⟨[],[0]⟩⟩,[(52677,.height 7),(47323,.nested 6 7)],0x10000002f41292b410000002925a576e100000029cee2f701000000253e44184100000022994e17c10000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,5],⟨[],[0]⟩⟩,[(52632,.height 7),(47368,.nested 6 7)],0x10000002ec33eac010000002919e5f50100000028707f4201000000228eaefa01000000253449c6010000001dffac180100000016cb0e6a010000000f9670bc01000000012d35600100000021160ef6010000001a780bf80100000013da08fa010000000d3c05fc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,7],⟨[],[0]⟩⟩,[(52542,.height 7),(47458,.nested 6 7)],0x10000002e37eaf2810000002858add8810000002858add881000000227970be81000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,15],⟨[],[0]⟩⟩,[(54717,.height 7),(45283,.nested 6 7)],0x10000002f71db9981000000295464528100000029546452810000002336ed0b810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,0],⟨[],[0]⟩⟩,[(51410,.height 8),(41902,.nested 6 8),(6688,.nested 7 8)],0x100000034d86b25810000002dbe061d010000002dbe061d0100000026a3a1148100000026a3a114810000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b010000002a98a55b0100000023ceee9e8100000023ceee9e810000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,0],⟨[0],[]⟩⟩,[(32815,.height 7),(35296,.nested 5 6),(31889,.nested 6 7)],0x10000001dc5400a010000001dc5400a010000001936514c410000001936514c4100000014a7628e81000000101873d0c10000000c85f9fb01000000016f32af810000000a4689f8010000000034fc74010000002130c249c10000001cbc51c6010000001cbc51c6010000001847e142410000001847e1424100000013d370be810000000f5f003ac10000000be7049f01000000010539c78100000009dc911001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,1],⟨[],[0]⟩⟩,[(34165,.height 8),(33553,.nested 6 7),(32282,.nested 7 8)],0x1000000223c5c25c10000001f9ec1b0c10000001dd0f579c10000001ae663a6410000001ae663a641000000162e059bc10000001175a791410000000dad46e781000000025c9011010000000a3763cb81000000006bbf02010000001d8406a6c10000001901881d410000001901881d41000000147f0993c10000000ffc8b0a410000000c6a09e1810000000185120d01000000095fe5c781000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,2],⟨[],[0]⟩⟩,[(34119,.height 8),(33603,.nested 6 7),(32277,.nested 7 8)],0x1000000219184cbc10000001d4def4ce10000001f8f17ae410000001ad813b581000000190a59ce0100000016210fbcc1000000116a0bc4010000000da360b9810000000254a6eb810000000a364626810000000069666c010000001d8017924100000018fdc6cf81000000147b760cc10000000ff9254a010000000c672d75810000000181da13810000000963794e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,3],⟨[],[0]⟩⟩,[(34074,.height 8),(33622,.nested 6 7),(32304,.nested 7 8)],0x10000002135001a810000001d3fa046810000001db32778810000001acb586e8100000018fd3ba68100000016156c9c81000000115f80ca810000000d9a10b101000000024d419c010000000a2f64ad01000000006547bc01000000190395a08100000014804dac810000000ffd05b8810000000c6a397d010000000182b224010000000964d53501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,5],⟨[],[0]⟩⟩,[(35558,.height 8),(32277,.nested 6 7),(32165,.nested 7 8)],0x100000022e0d31d210000001f0dd885c10000001e9ad095e10000001aa17e03e10000001c6d9dc361000000178e3b51a100000012aed8dfe10000000eb65361e10000000329d496e10000000a88edd18100000000c2262601000000192420ed0100000014a5d18e410000001027822f810000000c900fc48100000001c5b71f810000000904a18581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,7],⟨[],[0]⟩⟩,[(35540,.height 8),(32273,.nested 6 7),(32187,.nested 7 8)],0x100000022905e30a10000001e978f74a10000001e978f74a10000001a9ec0b8a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,15],⟨[],[0]⟩⟩,[(35484,.height 8),(32258,.nested 6 7),(32258,.nested 7 8)],0x1000000219e2dc3410000001da6f92f410000001da6f92f4100000019afc49b4100000019afc49b4100000015b890074100000012a8159cc10000000eb0e108c100000003278f3ac10000000a7475570100000000b897dc01000000103916eb010000000c9e2e450100000001cd7453010000000903459f01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,31],⟨[],[0]⟩⟩,[(18742,.height 6),(18742,.height 7),(18742,.height 8),(27685,.vote 6 7),(16089,.vote 7 8)],0x1000000388dbfb60100000032451c300100000032451c30010000002bfc78aa010000002bfc78aa0100000025b3d524010000001f6b319e0100000019228e18010000000c91470c010000000a79108a0100000004306d04010000000c91470c0100000004306d040100000004306d0401000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,0],⟨[],[0]⟩⟩,[(50296,.height 9),(4841,.nested 7 9),(44863,.nested 8 9)],0x100000039b1ee4b8100000032af70a58100000032af70a5810000002bacf2ff810000002bacf2ff8100000024aa7559810000001da7f7b38100000016a57a0d810000000fa2fc67810000001321f6c8c10000000ccc99d081000000019e011b810000000021dfe00100000038e6af0b8100000031f521558100000031f52155810000002b03939f810000002b03939f81000000241205e9810000001d20783381000000162eea7d810000000f3d5cc78100000012cd4718c10000000c88da1081000000015a415b81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,0],⟨[0],[]⟩⟩,[(47579,.height 8),(5067,.wait 6 7 6),(47355,.nested 7 8)],0x10000002feda6ad410000002feda6ad410000002949b214010000002949b2140100000022a5bd7ac10000001c01c8e181000000156b6d5ee10000000eb9dfaf010000001245c798c10000000c32cad0810000000156c44f41000000000cd140010000003644b3c6810000002fa727cd410000002fa727cd4100000029099bd40100000029099bd401000000226c0fdac10000001bce83e181000000153e90fee10000000e936bef010000001225bc78c10000000c19285081000000013d21cf41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,1],⟨[],[0]⟩⟩,[(50940,.height 9),(5685,.nested 7 9),(43375,.nested 8 9)],0x100000037bd789e8100000033dff04e8100000031222138810000002ccfa10f810000002ccfa10f8100000025bf51d0810000001eaf029181000000179eb35281000000108e641381000000133a919cc10000000cf5921881000000026dc59581000000006b93100100000031904776810000002ab5c1bf810000002ab5c1bf8100000023db3c08810000001d00b651810000001626309a810000000f4baae381000000122da1f4c10000000c1e6bf88100000001969f7581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,2],⟨[],[0]⟩⟩,[(47375,.height 9),(7841,.wait 7 8 7),(44784,.nested 8 9)],0x100000033da3ab5810000002deea8de81000000310f75c0810000002a83baef81000000280317078100000023f8001e810000001d6c454d8100000016f59558610000001054cfab81000000119672f4010000000beb0d560100000003134451c10000000094421a010000002de00a3181000000279e706d81000000215cd6a9810000001b1b3ce58100000014eeadfd610000000e98095d810000001023cdb3010000000ac289220100000001eac01dc1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,3],⟨[],[0]⟩⟩,[(47333,.height 9),(7848,.wait 7 8 7),(44819,.nested 8 9)],0x1000000335eacc6810000002ddf09db210000002e7f52e0410000002a75afab8100000027f48b970100000023eae862410000001d6021190100000016ea697ac1000000104a928681000000118e969fc10000000be457ce81000000030ae49e01000000008fda2c0100000027a66ccf810000002163929c410000001b20b8690100000014f2ede0c10000000e9b0402810000001026f531c10000000ac4a3768100000001eb304601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,5],⟨[],[0]⟩⟩,[(47316,.height 9),(7835,.wait 7 8 7),(44850,.nested 8 9)],0x100000032ea82e7010000002dd6414d410000002d35dbe68100000027ec232a810000002a6db8c58100000023e3353c010000001d58b1b28100000016e334e5a10000001043aa9f81000000118c29e5810000000be1cf9d010000000304961341000000008d1b0c0100000027ac31898100000021683b86010000001b2445828100000014f5563ba10000000e9c597b81000000102b6647810000000ac799850100000001ea5ffb41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,7],⟨[],[0]⟩⟩,[(47275,.height 9),(7840,.wait 7 8 7),(44885,.nested 8 9)],0x1000000326ed70f010000002d264a9e010000002d264a9e0100000027ddbe2d0100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,15],⟨[],[0]⟩⟩,[(47639,.height 9),(9126,.wait 7 8 7),(43235,.nested 8 9)],0x1000000326d5fd0610000002d1a695b610000002d1a695b6100000027c772e66100000027c772e66100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,31],⟨[],[0]⟩⟩,[(47423,.height 9),(9163,.wait 7 8 7),(43414,.nested 8 9)],0x100000030f018a4d10000002ba35037d10000002ba35037d1000000265687cad1000000265687cad10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63],⟨[],[0]⟩⟩,[(16152,.height 7),(16152,.height 8),(16152,.height 9),(29309,.vote 7 8),(22235,.vote 8 9)],0x1000000345942a8010000002eeeec50010000002eeeec5001000000298495f801000000298495f801000000241a3fa0010000001eafe94801000000194592f00100000015a95960010000000e70e640010000000ad4acb00100000009068fe801000000039c3990010000000ad4acb001000000039c399001000000039c399001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,95],⟨[],[0]⟩⟩,[(39222,.height 8),(39222,.height 9),(21556,.vote 6 7)],0x10000005348dba6010000004a848ea2010000004a848ea20100000041c0419e0100000041c0419e0100000038fbf49a010000003037a7960100000027735a92010000001d3900b8010000001d3900b80100000015eac08a010000000d2673860100000008c44d04010000000d2673860100000008c44d0401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127],⟨[],[0]⟩⟩,[(36937,.height 8),(36937,.height 9),(26127,.vote 6 7)],0x10000004e6ebeb101000000462d315b01000000462d315b010000003deba405010000003deba4050100000035aa16af010000002d688959010000002526fc03010000001b852c74010000001ce56ead0100000014a3e157010000000c6254010100000008418d560100000008418d5601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,95],⟨[],[0]⟩⟩,[(42251,.height 6),(50596,.height 8),(4769,.nested 6 7),(2384,.successor 7)],0x10000005767376b810000004d06d7ae810000004d06d7ae8100000042a677f18100000042a677f18100000038461834810000002de5b8778100000023eba9f741000000102a030e010000001af0ccbfe10000000ac6b678010000000ac6ba2181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 6 7)],0x100000053488ebe810000004a6a056b810000004a6a056b81000000418b7c1881000000418b7c188100000038acf2c5810000002fce69728100000026efe01f810000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,0],⟨[],[0]⟩⟩,[(51515,.height 8),(48485,.nested 7 8)],0x100000039928f4a010000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,0],⟨[0],[]⟩⟩,[(51515,.height 7),(48485,.nested 6 7)],0x10000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,1],⟨[],[0]⟩⟩,[(51464,.height 8),(48536,.nested 7 8)],0x10000003659efc60100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c1480100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,2],⟨[],[0]⟩⟩,[(51438,.height 8),(48562,.nested 7 8)],0x1000000356a809b810000002efd2d9ac1000000326188cc810000002b4689f501000000288fda9a01000000242b8b1d810000001d108c460100000015f58d6e810000000eda8e970100000000a490e8010000002f7cfcb88100000028b446550100000021eb8ff1810000001b22d98e01000000145a232a810000000d916cc701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,3],⟨[],[0]⟩⟩,[(51387,.height 8),(48613,.nested 7 8)],0x100000034e6ea15810000002eeec4f1e10000002f9c9f79c10000002b3a22e8810000002882b8c90100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,5],⟨[],[0]⟩⟩,[(51354,.height 8),(48646,.nested 7 8)],0x10000003468b483810000002ee5722a410000002e37796c01000000287a397e010000002b321c77010000002418eb0c810000001cffb9a20100000015e68837810000000ecd56cd01000000009af3f80100000028c64c970100000021fa9528810000001b2eddba010000001463264b810000000d976edd01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,7],⟨[],[0]⟩⟩,[(52688,.height 8),(47312,.nested 7 8)],0x100000035988cf0010000002fb52280010000002fb522800100000029d1b8100100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,15],⟨[],[0]⟩⟩,[(52542,.height 8),(47458,.nested 7 8)],0x10000003417280c810000002e37eaf2810000002e37eaf2810000002858add8810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,31],⟨[],[0]⟩⟩,[(54717,.height 8),(45283,.nested 7 8)],0x1000000358f52e0810000002f71db99810000002f71db9981000000295464528100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,0],⟨[],[0]⟩⟩,[(51445,.height 9),(41796,.nested 7 9),(6759,.nested 8 9)],0x10000003c042d10a100000034e907c56100000034e907c5610000002dcde27a210000002dcde27a2100000026b2bd2ee10000001f9797e3a1000000187c72986100000011614d4d21000000032b02b6a10000000cf837960100000000a55dfc010000003827236681000000315ead1941000000315ead19410000002a9636cc010000002a9636cc0100000023cdc07ec10000001d054a3181000000163cd3e4410000000f745d970100000001e370fc810000000bad7b9e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,0],⟨[0],[]⟩⟩,[(32148,.height 8),(35933,.nested 6 7),(31920,.nested 7 8)],0x100000021629913c100000021629913c10000001ce686d3c10000001ce686d3c1000000186a7493c100000013ee6253c10000000f725013c10000000bf7411d8100000000fd160a010000000a24389181000000000d0bd80100000025906443c1000000211ad7efc1000000211ad7efc10000001ca54b9bc10000001ca54b9bc1000000182fbf47c100000013ba32f3c10000000f44a69fc10000000bd01d958100000000e2fe5a010000000a0a20e181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,1],⟨[],[0]⟩⟩,[(51403,.height 9),(41941,.nested 7 9),(6657,.nested 8 9)],0x100000038c2c1f66100000034d3929b61000000321c5f6a610000002db95231e10000002db95231e1000000269f11c8610000001f84d15ee1000000186a90f5610000001150508be1000000031bcfb8e10000000cf8dc618100000000a080de0100000031622529010000002a98252e810000002a98252e8100000023ce2534010000001d04253981000000163a253f010000000f7025448100000001dc254f810000000bb7daa581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,2],⟨[],[0]⟩⟩,[(51382,.height 9),(42023,.nested 7 9),(6595,.nested 8 9)],0x100000037ce7511a1000000316288f3e100000034c7e47ea10000002dae1945210000002af69cd62100000026944e0ba10000001f7a82d2210000001860b798a10000001146ec5f21000000031355ec210000000cfa08ac81000000009e2848010000003162b7a5010000002a98008f8100000023cd497a010000001d029264810000001637db4f010000000f6d24398100000001d7b60e810000000bbdb81c81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,3],⟨[],[0]⟩⟩,[(51339,.height 9),(42057,.nested 7 9),(6603,.nested 8 9)],0x10000003749a34c810000003152cf61010000003200d4f0810000002da00dfe810000002ae7f7c081000000268730ce810000001f6e539e810000001855766e81000000113c993e81000000030adede810000000cf2bcff8100000000994b2a010000002aa1962c8100000023d55e91810000001d0926f681000000163cef5b810000000f70b7c08100000001d8488a810000000bc026ab81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,5],⟨[],[0]⟩⟩,[(34137,.height 9),(33576,.nested 7 8),(32287,.nested 8 9)],0x100000025b609b741000000220bdc122100000021986470810000001dc7b995810000001f95981c010000001addfdfdc1000000162663df81000000116ec9c1410000000da75721010000000257d3e8810000000a354224010000000069db9c010000001d844e10010000001901a1bfc1000000147ef56f810000000ffc491f410000000c69c44d0100000001841cb08100000009618aec01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,7],⟨[],[0]⟩⟩,[(34101,.height 9),(33597,.nested 7 8),(32302,.nested 8 9)],0x1000000255b6f22c1000000218bcbf3c1000000218bcbf3c10000001dbc28c4c10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,15],⟨[],[0]⟩⟩,[(35749,.height 9),(31982,.nested 7 8),(32268,.nested 8 9)],0x100000026dde1308100000022df17b18100000022df17b1810000001ee04e32810000001ee04e32810000001ae184b38100000017c987ad8100000012e3f1b5810000000ee31c8801000000034e6f03010000000a7de6550100000000c72f360100000014cab0a4810000001048b247810000000cab74b50100000001ddf6660100000008ef87e901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,31],⟨[],[0]⟩⟩,[(71138,.height 7),(17480,.height 9),(11382,.nested 8 9)],0x1000000558baa16410000004ba44878410000004ba448784100000041bce6da4100000041bce6da4100000037d5853c410000002dee239e4100000024582b10c10000001a1f60624100000005adcb054100000012a068e401000000015cee2c010000001fcd156e810000001642c1d601000000032e1aa5010000000fe68c8c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,63],⟨[],[0]⟩⟩,[(41951,.height 7),(29024,.height 8),(29024,.height 9)],0x10000006494f2f5010000005967f468010000005967f468010000004e3af5db010000004e3af5db01000000430df74e0100000037e0f8c1010000002cb3fa34010000002186fba7010000001037eaa00100000013d4871081000000067cc4400100000013d4871081000000067cc440010000000960749a01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,0],⟨[],[0]⟩⟩,[(50376,.height 10),(4908,.nested 8 10),(44716,.nested 9 10)],0x100000040daf9540100000039d6c43a0100000039d6c43a0100000032d28f200100000032d28f20010000002bce5a060100000024ca24ec010000001dc5efd20100000016c1bab8010000000fbd859e01000000132914af010000000cd465aa0100000001b51b6a01000000002b07a0010000003fc347c40100000038d4967a0100000038d4967a0100000031e5e5300100000031e5e530010000002af733e6010000002408829c010000001d19d15201000000162b2008010000000f3c6ebe0100000012bd819f010000000c7e566a01000000015f0c2a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,0],⟨[0],[]⟩⟩,[(47611,.height 9),(5101,.wait 7 8 7),(47287,.nested 8 9)],0x100000036a2cb598100000036a2cb59810000002ffe68e3410000002ffe68e341000000295a066d0100000022b5a3f6c10000001c11418081000000157a8f7ca10000000ec87c94010000001249def5c10000000c376d5681000000016456c2c100000000128a18010000003cceac33c100000036338ec98100000036338ec9810000002f98715f410000002f98715f4100000028fd53f5010000002262368ac10000001bc71920810000001539ac28a10000000e90de4c01000000121b85b9c10000000c12592681000000013f4292c1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,1],⟨[],[0]⟩⟩,[(50950,.height 10),(5643,.nested 8 10),(43407,.nested 9 10)],0x10000003ecf29de810000003af13fe6810000003833956f8100000033e0b9b90100000033e0b9b9010000002cd0338b8100000025bfad5e010000001eaf273081000000179ea10301000000108e1ad5810000001340dcf0c10000000cfa25f881000000026d0e7a81000000006cb808010000003864efb681000000318ac58d01000000318ac58d010000002ab09b638100000023d6713a010000001cfc47108100000016221ce7010000000f47f2bd81000000123110dcc10000000c20b5e88100000001939e6a81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,2],⟨[],[0]⟩⟩,[(50971,.height 10),(5678,.nested 8 10),(43351,.nested 9 10)],0x10000003df1174881000000378f7523a10000003afc2a170100000033eb308e41000000312dd2fec10000002cda37058100000025c93d7cc10000001eb843f40100000017a74a6b41000000109650e2810000001340dcf0c10000000cfaf30c8100000002745dd101000000006f1f440100000038616e7f0100000031880498410000002aae9ab18100000023d530cac10000001cfbc6e40100000016225cfd410000000f48f31681000000122b0ec6c10000000c1cb4848100000001961f4901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,3],⟨[],[0]⟩⟩,[(50940,.height 10),(5685,.nested 8 10),(43375,.nested 9 10)],0x10000003d6ee052810000003782fcb201000000383270778100000033dff04e8100000031222138810000002ccfa10f8100000025bf51d0810000001eaf029181000000179eb35281000000108e641381000000133a919cc10000000cf5921881000000026dc59581000000006b93100100000031904776810000002ab5c1bf8100000023db3c08810000001d00b651810000001626309a810000000f4baae381000000122da1f4c10000000c1e6bf88100000001969f7581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,5],⟨[],[0]⟩⟩,[(51399,.height 10),(7382,.nested 8 10),(41219,.nested 9 10)],0x10000003e4105ee0100000038bc6c4221000000380e9cb6c100000032501331c10000003507515f410000002ded28c38100000026d30027c10000001fb8d78c01000000189eaef041000000118486548100000012d69377c10000000cc46b16810000000350351d0100000000a01a54010000003196c091410000002acca51f81000000240289adc10000001d386e3c01000000166e52ca410000000fa4375881000000114651a5c10000000b84366e810000000210007501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,7],⟨[],[0]⟩⟩,[(51370,.height 10),(7375,.nested 8 10),(41255,.nested 9 10)],0x10000003dbf94b9010000003801df9b010000003801df9b0100000032442a7d0100000032442a7d010000002de2498f8100000026c8c041010000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df78100000024073905010000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,15],⟨[],[0]⟩⟩,[(9710,.height 8),(46507,.height 10),(43783,.nested 9 10)],0x100000040d36bbc010000003a8b0a21010000003a8b0a21010000003442a886010000003442a886010000002dfa46eb0100000028eb0e6141000000216983b50100000019e7f908c100000012666e5c8100000013df13dec10000000d73575c810000000363590401000000009bde5801000000262da5d5410000001efa0a550100000017c66ed4c10000001092d3548100000012596802c10000000c3b9aac81000000022b9c5401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,31],⟨[],[0]⟩⟩,[(11570,.height 8),(46779,.height 10),(41651,.nested 9 10)],0x100000042d878d8c10000003c531801c10000003c531801c100000035cdb72ac100000035cdb72ac10000002f485653c100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,63],⟨[],[0]⟩⟩,[(11494,.height 8),(47126,.height 10),(41379,.nested 9 10)],0x1000000421749e4010000003b8a2830010000003b8a28300100000034fd067c0100000034fd067c010000002e6fe4c80100000027e2c314010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127],⟨[],[0]⟩⟩,[(33333,.height 8),(33333,.height 9),(33333,.height 10)],0x10000006ed386f64100000063a688694100000063a6886941000000587989dc41000000587989dc410000004d4c8b4f41000000421f8cc24100000036f28e35410000002bc58fa8410000002186fba7010000001a13a7490100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,191],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000737be76001000000684ee18001000000684ee180010000005d21dba0010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,255],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000743aa38001000000690d9da001000000690d9da0010000005de097c0010000005de097c00100000052b391e00100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,7,15,15,31,63,31,0,0,0,0] [0,0,1,7,15,31,63,63,127,255,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3))) (Vetted.join (Vetted.all validated4) (Vetted.join (Vetted.all validated5) (Vetted.all validated6))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,15,15,31,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,63,95,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,191],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,63,95,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,351],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,15,31,63,95,351],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,63,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,127,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,15,31,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,95,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,95,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,95],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,127,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,15,31,127,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,127,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,255,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,1535],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,511,2047],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,127,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩]]]]],.leaf ⟨[0,0,1,7,15,15,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,15,63],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,15,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,31],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,15,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,63,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,15,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,15,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,31,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,31,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,63,191,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,703],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,959],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,31,63,63,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,31,63,63,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,31,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,127,191,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,703],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,191,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,31,63,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,31,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,191],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,255,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,1535],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,511,2047],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,31,63,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩]]]],.leaf ⟨[0,0,1,7,15,31,31,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,31,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,31,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,127,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,639],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,895],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,1535],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,511,2047],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,639],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,895],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,63,63,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.reserve,.reserve],.reserve,.reserve],.reserve]]]]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,7,15,15,31,63,31,0,0,0,0] [0,0,1,7,15,31,63,63,127,255,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,63,31],⟨[0,1,2],[3,5]⟩⟩,[(55985,.vote 4 5),(23145,.vote 7 8),(5889,.nested 7 8),(11300,.late 3 9),(3681,.slope 6 7)],0x100000009d12c314100000009237a07c1000000088de08541000000074a94d94100000004c3fd8141000000046fbf57c1000000035692c0810000000441ed9b41000000033dd34d81000000028a4f7e0100000001359eb201000000013be0de410000000069457681000000013be0de4100000000d295e98100000000d2a0e601000000000000000,0x10300000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,47],⟨[0,1,2],[3,5]⟩⟩,[(35401,.vote 4 5),(8256,.vote 7 8),(9554,.nested 4 5),(11072,.nested 7 8),(10804,.late 3 7),(23394,.late 3 9),(1518,.slope 6 7)],0x10000001a92449d810000001884997b4100000016bfdafb810000001331c73f010000000dc55a3c010000001425bcdc010000000d58c6d3010000000843362401000000084336240100000006e2ad1e0100000002c1120c010000000be286b801000000067619b50100000002c1120c0100000002c1120c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,63],⟨[0,1,2],[3,5]⟩⟩,[(54315,.vote 4 5),(3194,.vote 7 8),(5402,.nested 4 5),(10515,.nested 7 8),(2917,.late 3 7),(18545,.late 3 9),(5113,.slope 6 7)],0x100000010900dcbe10000000f462791a10000000e2a0569e10000000beaa06361000000078cd329610000000a444f986100000006a71b2da10000000505cdf4610000000505d372a1000000047cb3620100000001cb7af401000000028710318100000001cb85f08100000001cb7af401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,3],⟨[0,1,2],[5]⟩⟩,[(15742,.gap 7 8),(41941,.nested 8 9),(42317,.late 5 10)],0x1000000265a9296a1000000268d11ef0100000022fe5b3bc10000001d17ac01010000001730fcc6410000001a76b4f381000000149005b8c1000000114a4d8b810000000edb9ad6e10000000c826bf241000000085e1e9181000000057cef160100000003afcb5401000000001583d00100000025e43d9ea10000002292c82bc10000001cb6dad90100000016daed86410000001a2b679b81000000144f7a48c100000010ff0033810000000ea5d14ee10000000c4ca26a41000000083316f1810000000547258e010000000384c3b401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,5],⟨[0,1,2],[3]⟩⟩,[(13144,.gap 7 8),(42780,.nested 8 9),(44076,.late 3 10)],0x10000002777a5340100000027361c998100000023bc9b75010000001d9d98ac01000000177e95e3010000001bec886a0100000015cd85a101000000115f931a010000000faa396e810000000e3f082301000000099812e20100000005218d880100000003846bd001000000004a286001000000259e3e89810000002249d195010000001c4fe2fc010000001655f463010000001ad7d5740100000014dde6db01000000105c05ca010000000ee3f842010000000d85a333010000000903c22201000000046828980100000002f01b1001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,7],⟨[0,1,2],[3,5]⟩⟩,[(12059,.gap 7 8),(42802,.nested 8 9),(45139,.late 3 10)],0x100000028668a6e0100000025b0b1d1e1000000248d3f52810000001e4faa9c01000000181215e5810000001cb3cb2801000000167636718100000011d4812f010000001038a1bb010000000f336f46810000000a4edd5101000000055957c20100000003bd784e010000000085b9660100000021f0a054810000001bf5e8510100000015fb304d810000001a9ce5900100000014a22d8c810000001000784a010000000ea77589010000000de51fc78100000009436a8501000000040b08430100000002b2058201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,15],⟨[0,1,2],[3,5]⟩⟩,[(32024,.gap 7 8),(33168,.nested 8 9),(34808,.late 3 10)],0x10000001e336648010000001c1c5ac3010000001a4f88e0010000001758e7e4010000001287ce10010000001287ce10010000000db6b43c01000000114aeb04010000000c79d13001000000041480940100000002d79d88010000000ba73ef00100000007e41c7001000000005dd7700100000015b29e6c01000000111070500100000011107050010000000c6e423401000000100278fc010000000b604ae0010000000329e5fc01000000021beea8010000000abca4580100000007286d9001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,31],⟨[0,1,2],[3,5]⟩⟩,[(23330,.vote 8 9),(372,.successor 5),(372,.successor 6),(10124,.both 7 8),(21289,.nested 8 9),(6363,.late 3 8),(38149,.late 3 10)],0x10000002b911524d100000028e4dfd0d100000026979584d100000021a8ba80d10000001d84dbc8010000001c1480b08100000017ddd9a90100000017ddce730100000012d79369a10000000f12e2fb010000000b4e2ca7010000000c8fb07201000000096bc76ae100000003c4bca80100000010545215c10000000c8fa3b1010000000c8fa27881000000096bbbc5a100000005a70b570100000003c4b3570100000005a705d8c100000003c4afad81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,47],⟨[0,1,2],[3,5]⟩⟩,[(12197,.vote 4 5),(23961,.vote 7 8),(20801,.vote 8 9),(10760,.nested 4 5),(10760,.late 3 8),(10760,.late 3 9),(10760,.late 3 10)],0x100000020c4ce2e010000001ed49e7d010000001d2944660100000019dab0c4010000001209b0e8010000001772ff940100000010d5d850010000000fa1ffb8010000000e6e272001000000099ec4c001000000073713900100000006033af80100000006033af8010000000267b130010000000dd43ad401000000086aec28010000000737139001000000039b89c8010000000267b130010000000267b13001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,63],⟨[0,1,2],[3,5]⟩⟩,[(28558,.vote 4 5),(20566,.vote 7 8),(18371,.vote 8 9),(296,.successor 6),(8052,.both 8 9),(8348,.late 3 8),(15809,.late 3 10)],0x10000001a871e07c10000001913cad1e100000017d3fae0c10000001520d7b9c10000000fba916bc10000000fa9a17bc10000000d0fe4ef010000000ddcd907810000000b322dd8810000000776d16c8100000005991cf181000000066615d9e100000004aa3ff12100000001ddb932810000000687dcbe41000000059902410100000002cc826e4100000001ddaa8c8100000001ddad2801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,95],⟨[0,1,2],[3,5]⟩⟩,[(24351,.vote 7 8),(37946,.vote 8 9),(179,.successor 5),(4871,.both 7 8),(7650,.nested 8 9),(25003,.late 3 10)],0x10000001bb0247ae10000001a2fd035c100000018e4cd09e1000000161e94a1e100000013533d30e1000000133ec10ce10000001082c6d9910000001217191da10000000f05ad00210000000ae1d9a03100000008e2d43a6100000006b35afeb10000000622e018c100000003e0f256010000000483c8f0a10000000362d5fe210000000120ef8e6100000001b1720cb10000000120f6e161000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,127],⟨[0,1,2],[3,5]⟩⟩,[(60021,.vote 4 5),(16096,.vote 7 8),(6928,.vote 8 9),(4162,.both 8 9),(4468,.late 3 8),(8325,.late 3 10)],0x10000000dddd50a810000000d192fd6210000000c6fd24f810000000b01cf94810000000825ca1e810000000825ca1e8100000006b7c76381000000076c1f2d4100000005fe1c724100000003dbc1ed8100000002ff14ddc1000000036d6674f1000000027f37a79100000000ffb6814100000002fef8ee8100000000ffa7db4100000000ffa93801000000000000000,0x4000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,63,95,191],⟨[0,1,2],[3,5]⟩⟩,[(61370,.vote 4 5),(15409,.vote 7 8),(13690,.vote 8 9),(4,.late 3 9),(9528,.late 3 10)],0x10000000cc852d8010000000c35cddd810000000bb79c64010000000aa6e5f001000000088579080100000008857908010000000774c294010000000774c2940100000006640c2001000000055355ac0100000004429f3801000000044264a0010000000331cb78010000000221325001000000000057e40100000000003a9801000000000000000,0x1000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,3],⟨[0,1,2],[5]⟩⟩,[(2487,.vote 8 10),(7872,.wait 8 9 8),(44430,.nested 9 10),(45211,.late 5 11)],0x1000000320f6c8741000000324accf1610000002e7b1772e1000000282fce6f6100000021e8bf0d8100000021de2ef9810000001b92e5f6010000001bc7b65a0100000015674d2e81000000153d0cde810000000f06e4030100000015d4f37c01000000106ae2b8810000000b00d1f501000000024611ac01000000002cb06e01000000310349f3410000002d854d15e100000027505c4961000000211fa51e810000002115150a810000001ae0243e010000001b14f4a20100000014cae3ad8100000014a0a35d810000000e80d2b901000000154ee232010000000ffb29a5810000000aa771190100000001ecb0d001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,5],⟨[0,1,2],[3]⟩⟩,[(7042,.wait 8 9 8),(46043,.nested 9 10),(46915,.late 3 11)],0x100000033e87e9e2100000033a9ffd8810000002ff3922561000000296bff2c2100000022e833c94100000022dec0d1610000001c572dd8210000001c866caf8100000015ebf3c68100000015c627e7010000000f517add81000000172a4cbd01000000116c32e9c10000000bae191681000000021c890b810000000031e57001000000327e9f38810000002ee1243d61000000287283fc210000002207ab514100000021fe3859610000001b8f9818210000001bbed6ef81000000153d50be81000000151784df010000000ebbca8d8100000016949c6d0100000010ef7551c10000000b4a4e368100000001b8be2b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,7],⟨[0,1,2],[3,5]⟩⟩,[(5474,.nested 8 10),(43603,.nested 9 10),(50923,.late 3 11)],0x1000000381c4b8581000000350d8a886100000033ca6700410000002cba75238100000025aa8346c100000025aa8346c10000001e9a916a010000001e9a916a01000000178a9f8d41000000178a9f8d41000000107aadb081000000199a589901000000134e2ab3c10000000d01fcce81000000025ac9f7010000000069a104010000003185716a410000002aaa500f8100000023cf2eb4c100000023cf2eb4c10000001cf40d5a010000001cf40d5a010000001618ebff410000001618ebff410000000f3dcaa481000000185d758d0100000012461829c10000000c2ebac681000000018787ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,15],⟨[0,1,2],[3,5]⟩⟩,[(7695,.wait 8 9 8),(44885,.nested 9 10),(47420,.late 3 11)],0x100000033d3ae49a100000030fac5cf210000002e86fbd5a10000002a7b54456100000023f1b83d4100000023e764f6310000001d59a79e710000001d8d4801c100000016eae41be100000016c196ffa10000001048803601000000175763b50100000011a5ce3a410000000bf438bf810000000303b86a4100000000910dca0100000027a60f53610000002164fa3041000000215aa6e9310000001b157076710000001b4910d9c100000014ef33d8e100000014c5e6bca10000000e9556d80100000015a43a5701000000103b2bc1410000000ad21d2b8100000001e19cd641000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,31],⟨[0,1,2],[3,5]⟩⟩,[(7760,.wait 8 9 8),(44952,.nested 9 10),(47287,.late 3 11)],0x100000031e2ffca010000002f0c22ac610000002c9a1b7501000000275137200100000023ce9e6f01000000214129b0010000001d39caed010000001d6ddaf40100000016ce9dd70100000016a4f76b01000000102f60ba01000000173733f601000000118acdff010000000bde68080100000002f0e6800100000000859c1a0100000021755ffa010000001b235a85010000001b576a8c0100000014fafb7c0100000014d15510010000000e9e8c6c0100000015a65fa801000000103cc7be010000000ad32fd40100000001e5ae4c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,47],⟨[0,1,2],[3,5]⟩⟩,[(8475,.wait 8 9 8),(43473,.nested 9 10),(48052,.late 3 11)],0x100000032e0bdc9b10000002ffe1e5a310000002d81f66db100000028232f11b100000022231e17d100000024ed4793410000001e578ec6810000001c2287f49100000017e3f39cb100000017b676c37100000011377c63510000001525207f8100000011efc355410000000c4c83498100000003de8df091000000010603320100000020922000f10000001a7f68cd31000000148ecf3c6100000014615263210000000e65599c010000000f60bb58410000000a407ce58100000002126e5b41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,63],⟨[0,1,2],[3,5]⟩⟩,[(8573,.wait 8 9 8),(43522,.nested 9 10),(47905,.late 3 11)],0x1000000323dd239610000002f5d753e010000002ce33f86610000002788acd36100000022093296b10000002265756f010000001e422de5810000001c0d1bf37100000017d2d2a99100000017a4cf28d10000001129f30cb100000014fe931d0100000011d0921a810000000c33fac50100000003d833d2f100000000facc1a010000001a8cf26d51000000149afd3e61000000146cf9bda10000000e6f83ae810000000f5d93d9810000000a3e6291010000000218908ec1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,95],⟨[0,1,2],[3,5]⟩⟩,[(27828,.vote 9 10),(14196,.nested 9 10),(20508,.late 3 9),(2763,.late 3 10),(34705,.late 3 11)],0x10000003cfa382b41000000397f0d3641000000367f8343410000003004ce5b41000000296d70ad0100000029bdafa5010000002342fabd0100000022f3f6b6010000001d08319a010000001d00b2a80100000016eb87670100000016eb8eba0100000012560d3f010000000dc08bc4010000000b75c3b381000000049588ce010000001255e8a0010000000f479730010000000b75b16401000000092af4500100000006e0373c0100000004957a280100000004957a2801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,127],⟨[0,1,2],[3,5]⟩⟩,[(27517,.vote 9 10),(16107,.nested 9 10),(20134,.late 3 9),(36242,.late 3 11)],0x10000003b57376a8100000037f4a48d81000000350a4942810000002ebd5b1a810000002840e11ce100000028c6023fc100000022791417c1000000214d8989610000001c80a19f410000001c5a3b9ae10000001680823f21000000159a1d3a8100000012006db0c10000000d80548e810000000b404369810000000480224a010000000f003ac1410000000b402c862100000006c017f7c100000004800ffa81000000048013a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,191],⟨[0,1,2],[3,5]⟩⟩,[(19155,.vote 8 9),(21230,.vote 9 10),(13248,.nested 9 10),(16560,.late 3 9),(29807,.late 3 11)],0x1000000307cd58c010000002db41caf610000002b4e437f01000000261fb1720100000020f11f650100000022cae875010000001d9c5668010000001bc28d5801000000186dc45b010000001b4514fb8100000015b7c11e810000001165693e010000000e10a041010000000b1a9914010000000940db008100000003b3837a010000000ece4880010000000b1ab6600100000003b392200100000003b3922001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,255],⟨[0,1,2],[3,5]⟩⟩,[(25135,.vote 4 5),(14185,.vote 8 9),(16748,.vote 9 10),(9763,.nested 9 10),(12203,.late 3 9),(21966,.late 3 11)],0x100000023bb66024100000021ae2cfde10000001fe9d0c7410000001c183b8c410000001846a6514100000019a3c7c24100000015d2328741000000147511164100000012009d4c41000000138fdddae100000010041d36210000000cd1e6a0410000000a5d72d641000000082ed3a28100000006d1a7350100000002ba42e201000000082ede9f0100000002ba4dde8100000002ba42e201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,351],⟨[0,1,2],[3,5]⟩⟩,[(43851,.vote 7 8),(21502,.late 3 10),(30265,.late 3 11),(4382,.slope 9 10)],0x100000036f614eb0100000033da5abd61000000312d0416010000002b63f34101000000259ae26c01000000259ae26c010000001fd1d197010000001fd1d197010000001a08c0c2010000001840fdf4010000001277ed1f0100000014b178580100000011a6fecb010000000d3d3d438100000008ad8e430100000005c90982010000000b9230500100000008ada43c0100000005c9182801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,383],⟨[0,1,2],[3,5]⟩⟩,[(45808,.vote 7 8),(19401,.late 3 10),(29661,.late 3 11),(5130,.slope 9 10)],0x10000003416e9cb010000003124c3f2c10000002e9b3cf901000000291f90270100000023a3e3550100000023a3e355010000001e283683010000001e2836830100000018ac89b10100000016cdf97c0100000011524caa0100000015ceaf7b01000000105302a9010000000c4642f2010000000839833b01000000057bacd2010000000839833b01000000057bacd201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,511],⟨[0,1,2],[3,5]⟩⟩,[(61324,.vote 4 5),(11289,.vote 9 10),(13694,.late 3 10),(13694,.late 3 11)],0x100000020238ee2010000001e7e917f810000001d13fb2e010000001a04677a0100000013e540120100000013e540120100000010d5ac5e0100000010d5ac5e010000000dc618aa010000000dc618aa010000000ab684f6010000000f4de284010000000c3e4ed001000000092ebb1c0100000004975d8e01000000030f93b401000000030f93b401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,767],⟨[0,1,2],[3,5]⟩⟩,[(54526,.vote 8 9),(177,.wait 8 9 8),(45296,.late 3 11)],0x1000000379b6ffde100000034e32d93e1000000328b822de10000002d7b945de1000000286ba68de10000002870b6f0e10000002360c920e1000000235c3257c10000001e5154eac10000001e55ebb3e10000001946777dc1000000193b63840100000014308617010000000f25a8aa010000000a360393810000000a1fdba001000000000b13f9c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb417800100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,351],⟨[0,1,2],[3,5]⟩⟩,[(16839,.vote 7 8),(5749,.gap 7 8),(32957,.late 3 8),(44455,.late 3 10)],0x100000045daae4f010000004134c18d810000003d33e7e301000000348d2177010000002be65b0b010000002be65b0b01000000233f949f010000002792f7d5010000001eec31690100000011f207c7010000000d9ea491010000001ec4063501000000173c23638100000009efbc4a010000000cfa29a20100000008a6c66c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,383],⟨[0,1,2],[3,5]⟩⟩,[(54150,.vote 7 8),(194,.gap 7 8),(45656,.late 3 10)],0x100000032f5a29e010000003037d795010000002ddb68160100000028c12d8e0100000023a6f3060100000023a6f306010000001e8cb87e010000001e9245640100000019780adc010000001458436e010000000f4395cc010000000f6a7016010000000a4aa8a8010000000a34751001000000000b19cc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,511],⟨[0,1,2],[3,5]⟩⟩,[(27584,.vote 7 8),(7394,.wait 1 2 1),(7394,.gap 7 8),(57628,.late 3 10)],0x10000003c3ce6a6a10000003c3cf1b7a100000037733d1ea100000031027d0aa10000002a9a9eba01000000292ca8340100000022bbe8200100000024fd69ec010000001e62c7300100000017485e7e0100000011ab29b0010000001c3da2220100000014f956c8010000000ce1802801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,3],⟨[0,1,2],[5]⟩⟩,[(2162,.vote 7 9),(7882,.wait 7 8 7),(44730,.nested 8 9),(45227,.late 5 10)],0x10000002bb3785b210000002beacd1941000000281cc7bbc100000021cee437410000001b7d7a31a10000001b880db501000000154f51374100000015250329c10000000eec46ac0100000010619659810000000af53453010000000226319581000000001c7046010000002b170eda21000000278e965dc1000000214eeafc410000001b0bb919a10000001b164c9d0100000014ebc8424100000014c17a34c10000000e96f5da01000000101a7daa810000000abc53c70100000001ed510981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,5],⟨[0,1,2],[3]⟩⟩,[(8489,.wait 7 8 7),(45034,.nested 8 9),(46477,.late 3 10)],0x10000002d84fab8610000002d3ec86f8100000029955eb8e100000023218b4a610000001ca9ebda110000001cb54fdf810000001658447be1000000162ab466210000000fcda9028100000010d56e1c810000000b5479f90100000002b8720fc1000000005291b2010000002b78a71c8100000027f8863ee100000021adfba9610000001b5fa512110000001b6b0917810000001537468ce10000001509b677210000000ed5f3ec81000000100701df810000000aaf56950100000002134eabc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,7],⟨[0,1,2],[3,5]⟩⟩,[(7754,.wait 7 8 7),(44856,.nested 8 9),(47390,.late 3 10)],0x10000002e8106f4c10000002ba89487810000002a760604c100000023e95980c10000001d593523a10000001d639caf0100000016ebbf41c100000016c2211441000000104a43a701000000119d7cb6010000000beea8300100000003074c71810000000090ff240100000027a10a50c1000000215cdd5ec10000001b153893a10000001b1fa01f0100000014f04243c100000014c6a416410000000e97463b010000001032fedc010000000acca9e80100000001e54e2981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,15],⟨[0,1,2],[3,5]⟩⟩,[(7720,.wait 7 8 7),(44949,.nested 8 9),(47332,.late 3 10)],0x10000002d23ad2a010000002a4c1ef88100000027d97f3e0100000023d0d165c10000001d41af71810000001d4c0b4f0100000016d5150a4100000016aba594410000001034af4f810000001194c851410000000be5f9498100000002f3e3da0100000000885b3a01000000216b36e0c10000001b204289810000001b2a9e670100000014f7d5bf4100000014ce6649410000000e9b9da181000000103fe440410000000ad542d58100000001e32d6601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,31],⟨[0,1,2],[3,5]⟩⟩,[(9488,.gap 7 8),(43130,.nested 8 9),(47382,.late 3 10)],0x10000002c1eab8c0100000029465899c100000026d30f6a0100000021877348010000001dd72900010000001b6e2e390100000017570f7a8100000017570f7a8100000010d6f5f50100000011453d28810000000bd497d30100000003d6c2ea0100000000f34d28010000001a38b42601000000143241348100000014324134810000000e2bce43010000000ee4fc448100000009edfd8301000000021ee86001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,47],⟨[0,1,2],[3,5]⟩⟩,[(16992,.vote 8 9),(24868,.nested 4 5),(12920,.nested 8 9),(16150,.late 3 8),(29070,.late 3 10)],0x1000000285e19c90100000025a7026f810000002350589d010000001ef4761c0100000014fb22be01000000233990180100000016dcb30401000000112eefee01000000120c8d54010000000e707110010000000ad454cc01000000090646aa01000000039c1c440100000016972d2a010000000c085e3801000000090646aa01000000056a2a6601000000039c1c4401000000039c1c4401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,63,127,63],⟨[0,1,2],[3,5]⟩⟩,[(27046,.vote 8 9),(23374,.nested 4 5),(48,.successor 6),(1297,.both 7 8),(11584,.nested 8 9),(11838,.late 3 8),(24814,.late 3 10)],0x10000001fd594a3f10000001da230df710000001bbcf55ff1000000184b852e7100000010492b0b710000001d041d666100000012ba9c20310000000d4ea5f7710000000ec92e35110000000bd42c5fd100000008df194fa10000000764971a8100000002f506d40100000009db87a43100000007649d2311000000046f9b4dd100000002f50ba7a100000002f50ba7a1000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,95],⟨[0,1,2],[3,5]⟩⟩,[(37783,.vote 4 5),(15796,.vote 7 8),(11638,.vote 8 9),(6596,.both 7 8),(10553,.nested 8 9),(17634,.late 3 10)],0x1000000137b637341000000126c54a0810000001182e02d410000000f8a5ce7410000000b99565b410000000b99565b4100000009aeb1e8810000000ba733c2c1000000097ef3048100000005a1edb60100000004bf7aee0100000003f4ee69a100000001952d9601000000061d1435c100000004bf6a428100000001951fc20100000001952abe81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,127],⟨[0,1,2],[3,5]⟩⟩,[(24692,.vote 4 5),(18942,.vote 7 8),(12189,.vote 8 9),(14726,.nested 4 5),(6545,.nested 8 9),(8181,.late 3 8),(14726,.late 3 10)],0x1000000159f9252c1000000143f75efa100000013103271c100000010ea26ad410000000b565f33c100000012be4934c10000000c11a036c10000000a0eaf43410000000af8c0870100000006f2e074c1000000057c60438100000004924d2b0100000001d41ede01000000057c63ed0100000001d422878100000001d41ede01000000000000000,0x20000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,191],⟨[0,1,2],[3,5]⟩⟩,[(49304,.vote 4 5),(3304,.vote 8 9),(15797,.nested 4 5),(15797,.late 3 9),(15797,.late 3 10)],0x10000001c78286ec10000001a9284310100000018f03f10c100000015d952de810000000f019fcf8100000017cc8b29810000000fdabe16010000000c23911c010000000c23911c010000000c821854010000000961923f01000000054bde0d010000000387e95e01000000054bde0d010000000387e95e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,255],⟨[0,1,2],[3,5]⟩⟩,[(59237,.vote 4 5),(13588,.nested 4 5),(13588,.late 3 9),(13588,.late 3 10)],0x1000000182bb24b010000001689f7240100000015222f53010000001279dcba010000000cb7d46e81000000143273be010000000d5d0d10010000000a1fb490010000000a1fb490010000000aa14a64010000000797c76c01000000048e447401000000030982f801000000030982f801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,383],⟨[0,1,2],[3,5]⟩⟩,[(20167,.vote 7 8),(12909,.wait 7 8 7),(19947,.late 3 8),(46977,.late 3 10)],0x10000003daf03016100000039aa4d24e100000036344cfd610000002eb996f961000000273ee0f561000000273ee0f5610000001fe6cf93c100000023702f79610000001c181e17c100000010ac1a47010000000cdd68cb0100000016a4b579710000000a800ba601000000079d5254c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127,511],⟨[0,1,2],[3,5]⟩⟩,[(48741,.vote 4 5),(4907,.successor 1),(4907,.nested 4 5),(4907,.gap 7 8),(36536,.late 3 10)],0x100000025adc9e64100000025adbe5d410000002224e02f410000001f4b73658100000016f6ba1a01000000198133d481000000140cec52010000001351bc6601000000105536a0010000000eb00acd010000000b272116010000000d58b0da01000000082a9b5001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,191],⟨[0,1,2],[3,5]⟩⟩,[(23358,.vote 6 7),(23360,.wait 6 7 6),(2186,.late 3 7),(51096,.late 3 9)],0x10000002d0735960100000029d431cb410000002712cc9001000000211e638a010000001b68ab1c010000001e04db0201000000184f2294010000000f0277e0010000000be8ef58010000001606966b010000000b6bbc90010000000633222c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,255],⟨[0,1,2],[3,5]⟩⟩,[(64198,.vote 4 5),(3820,.both 1 2),(3540,.nested 4 5),(28443,.late 3 9)],0x10000001abacf53810000001abac48461000000185790c30100000015431ff1010000000ef87bb90100000010e2011b010000000cb70b04010000000bec7b8c0100000009894843010000000989484301000000065b858201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,3],⟨[0,1,2],[5]⟩⟩,[(244,.vote 7 8),(30771,.wait 5 6 5),(34305,.nested 7 8),(34680,.late 5 9)],0x10000001aae6ea9a10000001ad8c5d52100000017edf041e1000000136af20ec10000001205bd5b01000000091aa5820100000007b570ce4100000015981bfaf100000009c099a38100000007b0cd79410000000015752a010000001a4324d7a1000000178d6104e100000013151d66c100000011baa3480100000008da460401000000077fcbe54100000015627711f10000000995af4f810000000785e32541000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,5],⟨[0,1,2],[3]⟩⟩,[(32902,.wait 5 6 5),(33021,.nested 7 8),(34078,.late 3 9)],0x1000000198db879c1000000195a44100100000016aaed018100000012480f1501000000113a3a8b41000000082122ff0100000007134e7541000000162d96f80100000009b2cf5d81000000088439ce81000000003c7b6601000000182bdb1201000000159ac1b6810000001156217d0100000010668aa641000000076bb0cd01000000067c19f64100000015966279010000000939d89181000000080b430281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,7],⟨[0,1,2],[3,5]⟩⟩,[(34502,.wait 5 6 5),(31836,.nested 7 8),(33661,.late 3 9)],0x100000018a2550d41000000169ceb0b6100000015c2fdfb410000001178d3468100000010ad2d7c81000000077220c00100000006a67af60100000016aeae64a100000009b5f15e01000000094041be8100000000686d660100000013ed11b0410000000fd71dae810000000f3fae97810000000638d88e0100000005a169770100000015a99ce5a100000008e5169201000000086f66f281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,15],⟨[0,1,2],[3,5]⟩⟩,[(13856,.vote 7 8),(10894,.wait 5 6 5),(24212,.nested 7 8),(7455,.late 3 6),(43583,.late 3 9)],0x10000002a7572ff610000002764ed7a2100000024c13d85610000001fd771d8a10000001d0b89d6c100000016ddc47401000000128959920100000018b146e5a10000000f6c9cba010000000ad30897a100000004546ae2010000001289577a81000000100e4930c100000009e083ce0100000007b64e5d010000000dde3bb0a100000006c3c6f601000000045468ca81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,31],⟨[0,1,2],[3,5]⟩⟩,[(12258,.vote 7 8),(17564,.both 5 6),(8137,.successor 6),(21593,.nested 7 8),(40448,.late 3 9)],0x100000023ea134bc1000000217c560bc10000001f64d94bc10000001b048e86810000001a9f1a806100000011b03c110100000010c9b3018100000015050038810000000c973b66610000000a8939e1610000000436e44a010000000e0c4972c1000000065253edc10000000a892c25c10000000436d94d810000000436e39d81000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,95,47],⟨[0,1,2],[3,5]⟩⟩,[(11389,.vote 4 5),(46562,.vote 5 6),(25128,.vote 7 8),(8460,.late 3 8),(8460,.late 3 9)],0x100000012e8d9d00100000011e4c49f010000001104c408010000000f20ae40010000000b5882b00100000009746ce8010000000790572001000000069e4c3c0100000005ac41580100000002d620ac0100000001e415c80100000003c82b900100000002d620ac0100000001e415c801000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,63],⟨[0,1,2],[3,5]⟩⟩,[(15318,.vote 4 5),(45577,.vote 5 6),(23335,.vote 7 8),(7885,.late 3 8),(7885,.late 3 9)],0x1000000119fd54c0100000010ad6d6c410000000fdca65e010000000e197770010000000a9319940100000008cfeaa601000000070cbbb801000000062b24410100000005498cca0100000002a4c6650100000001c32eee0100000002a4c6650100000001c32eee01000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,95],⟨[0,1,2],[3,5]⟩⟩,[(12363,.vote 5 6),(5458,.vote 7 8),(27393,.wait 5 6 5),(27393,.late 3 8),(27393,.late 3 9)],0x10000002c0fd33ae100000028c5b11c2100000025f06294e1000000201a753ec10000001d0abcebc100000013488d53010000001038d500010000001d54403ba10000001038d50001000000100661e6b1000000061f70a601000000100661e6b1000000061f70a60100000006b27745c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,127],⟨[0,1,2],[3,5]⟩⟩,[(49052,.vote 5 6),(19031,.vote 7 8),(1809,.gap 5 6),(15054,.late 3 8),(15054,.late 3 9)],0x10000001dad4dab010000001bde80ec810000001a4fe8170100000016f282830100000013c8de72010000001037b75b010000000d0e134a010000000c95e992010000000a1830bc0100000005739b6401000000035d659401000000035d659401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,223],⟨[0,1,2],[3,5]⟩⟩,[(2237,.vote 5 6),(31599,.wait 5 6 5),(66163,.late 3 9)],0x10000003849157c21000000345012340100000030e425332100000029d401cc4100000025f71f80410000001a608776010000001683a52a0100000026b356fe61000000162ed0db010000001c247be4510000000ec9e0920100000007b9b5be41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95,255],⟨[0,1,2],[3,5]⟩⟩,[(43347,.vote 5 6),(6708,.wait 5 6 5),(24972,.late 3 9),(24972,.late 5 9)],0x10000002e8e94a5010000002e8e94a5010000002a7986258100000024f69dd70100000020219feb0100000019a8cb540100000014d3cd680100000018606f75c100000010beba580100000012629103010000000b29d19001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,3],⟨[0,1,2],[5]⟩⟩,[(49731,.nested 7 8),(50269,.late 5 9)],0x10000002e2776bae10000002e64c1d4410000002a2a40db8100000023285786410000001c266e31010000001c266e3101000000152484dbc1000000152484dbc10000000e229b8681000000001ec8dc010000002d9ceedce100000029af1d6b8100000022bc9884410000001bca139d010000001bca139d0100000014d78eb5c100000014d78eb5c10000000de509ce81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,5],⟨[0,1,2],[3]⟩⟩,[(49196,.nested 7 8),(50804,.late 3 9)],0x10000002ef9fec9010000002eacd333810000002aac5bbe01000000239ef791010000001c919364010000001c9193640100000015842f370100000015842f37010000000e76cb0a01000000005c02b0010000002d0ec71b81000000293c50fe01000000225cee29010000001b7d8b54010000001b7d8b5401000000149e287f01000000149e287f010000000dbec5aa01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,7],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 7 8),(51406,.late 3 9)],0x10000002fa1ec49810000002c8bbeaa410000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,15],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 7 8),(52688,.late 3 9)],0x10000002fb52280010000002c8b40220100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,31],⟨[0,1,2],[3,5]⟩⟩,[(33008,.vote 7 8),(20613,.nested 7 8),(46379,.late 3 9)],0x10000002b93e6a50100000028cafe8fe10000002664fcb401000000213612c3010000001ccbbd87010000001ba4de77810000001709640e410000001709640e4100000011470a958100000005c257a4010000000b84b69b0100000008a388f44100000008a388f44100000005c25b4d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,47],⟨[0,1,2],[3,5]⟩⟩,[(35372,.vote 7 8),(15207,.nested 4 5),(15207,.nested 7 8),(34215,.late 3 9)],0x10000001e97262b810000001c893823e10000001ac4400681000000175e1ebac10000000feeb4dd61000000197e01f58100000010fea67ac10000000cbef5fe410000000cbefb7c81000000043fa580010000000cbf117581000000065f88bac1000000043fb07c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,63],⟨[0,1,2],[3,5]⟩⟩,[(44599,.vote 4 5),(20266,.vote 7 8),(8267,.nested 4 5),(8267,.nested 7 8),(18601,.late 3 9)],0x100000010a17201810000000f8385fb210000000e8d4436810000000cb437bfc100000008a96cd3e10000000d65981301000000093d3e51c100000006edf1074100000006edef3281000000024f50f4010000000376f3efc1000000024f4d4a81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,95],⟨[0,1,2],[3,5]⟩⟩,[(48842,.vote 5 6),(12729,.vote 7 8),(1431,.gap 5 6),(11384,.nested 7 8),(25614,.late 3 9)],0x100000019eb6d6f010000001861b4d7c1000000170e9ae5010000001431c85b01000000117de6c6010000000e782347010000000bc441b2010000000d0adefa01000000098abdcc01000000032e3f4401000000051740d001000000032e3f4401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,127,3],⟨[0,1,2],[5]⟩⟩,[(31428,.nested 7 8),(34030,.nested 8 9),(34542,.late 5 10)],0x10000002331b61841000000235ddd4e81000000207502ef010000001ba55afa8100000016d5b3060100000016d5b3060100000012060b118100000012060b11810000000e172d800100000002b648d10100000009027fde01000000001d4c000100000022909418410000001fe286ef010000001b2184fa8100000016608306010000001660830601000000119f811181000000119f8111810000000dbf498001000000027bb0d10100000008c7e7de01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,5],⟨[0,1,2],[3]⟩⟩,[(33434,.nested 7 8),(32723,.nested 8 9),(33843,.late 3 10)],0x10000002226cae84100000021f2afeca10000001f4896f9810000001a9647d64100000015e3f8b30100000015e3f8b3010000001131a98fc10000001131a98fc10000000d6e7de801000000022b98aa8100000009d78f530100000000401640010000002092358ca10000001e0827b9810000001975e3b64100000014e39fb30100000014e39fb30100000010515bafc100000010515bafc10000000cae3b280100000001ab6c2a81000000095762d301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,7],⟨[0,1,2],[3,5]⟩⟩,[(42015,.nested 7 9),(6631,.nested 8 9),(51354,.late 3 10)],0x10000003208a81d010000002ef3471d410000002da759ab81000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c01000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f6810000001d0926f681000000163d6f8801000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,15],⟨[0,1,2],[3,5]⟩⟩,[(33597,.nested 7 8),(32302,.nested 8 9),(34101,.late 3 10)],0x1000000218bcbf3c10000001f7f9e84e10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,31],⟨[0,1,2],[3,5]⟩⟩,[(32233,.nested 7 8),(32190,.nested 8 9),(35577,.late 3 10)],0x100000022505ed401000000202d813fa10000001e568119010000001a5ca35e010000001795c2810100000015c947340100000012b5a71f8100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f41000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,47],⟨[0,1,2],[3,5]⟩⟩,[(12539,.vote 7 8),(19946,.vote 7 9),(4035,.vote 8 9),(14107,.nested 8 9),(17633,.late 3 8),(31740,.late 3 10)],0x10000003165e00e210000002e6ef268410000002be14d6721000000265cbac02100000020a5b4c10100000021a1f579a10000001bb87c22610000001aeeaec1e100000015cf02cb210000000a87a350210000000bd2e7b20100000003f0f7e60100000013b4f873810000000fc3fb0f410000000bd2fdab0100000003f102e28100000003f0f7e601000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,63],⟨[0,1,2],[3,5]⟩⟩,[(23161,.vote 7 8),(14072,.vote 8 9),(13948,.nested 8 9),(17435,.late 3 8),(31384,.late 3 10)],0x10000003284a87f810000002f963edf610000002d0fef7681000000279b366d810000002215dccd010000002247be93810000001d36c917810000001c6f41fd81000000175e4c81810000000bb107d20100000009be2b148100000003e5b228010000000f968e08010000000bb0ea860100000003e5a3820100000003e5a38201000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,95],⟨[0,1,2],[3,5]⟩⟩,[(24293,.vote 7 8),(15156,.vote 8 9),(13456,.nested 8 9),(16820,.late 3 8),(30275,.late 3 10)],0x1000000309f58ff010000002dcb6f69610000002b5bf2ea0100000026188cd50100000020e531320100000020b511dc010000001b71abc7010000001c32291f01000000168e845e010000000b473adc0100000009660c7c8100000003c26412010000000f09cae0010000000b4758280100000003c272b80100000003c272b801000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,127],⟨[0,1,2],[3,5]⟩⟩,[(26526,.vote 7 8),(17684,.vote 8 9),(10724,.nested 8 9),(15916,.late 3 8),(2510,.late 3 9),(26640,.late 3 10)],0x10000002e3a3fdf010000002b858685410000002930e6a10100000024278d63010000001f1e3425010000001f1e3425010000001a14dae7010000001a14dae701000000155835e4010000000aac1af20100000008e4cd5401000000038eb888010000000aac0c4c01000000038ea9e201000000038eb88801000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,3],⟨[0,1,2],[5]⟩⟩,[(2335,.vote 8 10),(7680,.nested 8 10),(40754,.nested 9 10),(49231,.late 5 11)],0x1000000366347116100000036a32b5501000000327d1605810000002ba2261b0100000024c736308100000024c73630810000001dec4646010000001dec4646010000001711565b8100000010366671010000001186710d810000000bbe29a3010000000280869c01000000002d9ace010000003551a63d6100000031824298810000002abe20150100000023f9fd918100000023f9fd91810000001d35db0e010000001d35db0e010000001671b88a810000000fad96070100000011146e0a810000000b62f407010000000225510001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,5],⟨[0,1,2],[3]⟩⟩,[(6626,.nested 8 10),(42928,.nested 9 10),(50446,.late 3 11)],0x100000037a8cf500100000037664383c10000003367f9db810000002c62443c01000000255c8e9c81000000255c8e9c810000001e56d8fd010000001e56d8fd010000001751235d81000000104b6dbe01000000127d46c0010000000c6487f8010000000240027f0100000000330a680100000036340513c1000000324f409f810000002b631034010000002476dfc8810000002476dfc8810000001d8aaf5d010000001d8aaf5d01000000169e7ef1810000000fb24e860100000011fdacbc010000000bfe73280100000001d9edaf01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,7],⟨[0,1,2],[3,5]⟩⟩,[(5668,.nested 8 10),(43399,.nested 9 10),(50933,.late 3 11)],0x1000000382e51c781000000351f6970a100000033dc11b4c10000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab9753010000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,15],⟨[0,1,2],[3,5]⟩⟩,[(7876,.wait 8 9 8),(44793,.nested 9 10),(47331,.late 3 11)],0x100000033cccb1fc100000030f540dda10000002e82a486c10000002a78e05c8100000023ee5754c100000023ee5754c10000001d63ce4d010000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000002160d386c10000001b1ee75d010000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,31],⟨[0,1,2],[3,5]⟩⟩,[(14291,.vote 9 10),(19046,.nested 9 10),(23808,.late 3 9),(42855,.late 3 11)],0x100000045d413d9a100000041d3610a010000003e60d574a100000036ed970fa10000002fecc2d0d10000002faeb28d0100000028c3ae6c8100000028c3ae6c8100000021598096010000001a57b79a0100000014eec95d810000000fb319c5410000000d4dd54f8100000005525ca6010000001c618b3f81000000170f40e901000000170f40e90100000011bcf692810000000d4db9d84100000007fb6a0381000000055246ad0100000005524e0001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,47],⟨[0,1,2],[3,5]⟩⟩,[(16978,.vote 9 10),(18449,.nested 9 10),(23062,.late 3 9),(41511,.late 3 11)],0x100000044814ae00100000040a0b856210000003d49d8190100000036126552010000002ed26bdd610000002f3d6d8fd10000002841d97c410000002758fe860100000020a580dfc100000019c6099861000000149e6895410000000f76cfcf810000000ce30baa0100000005279e44010000001b7dd79f4100000016563ed981000000112ea613c10000000ce2fdee6100000007bb5ceb41000000052793478100000005279e4401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,63],⟨[0,1,2],[3,5]⟩⟩,[(16941,.vote 9 10),(17802,.nested 9 10),(23236,.late 3 9),(984,.late 3 10),(41038,.late 3 11)],0x100000045317ae101000000414660d3410000003de66f0301000000369b6325010000002f3b1e89c10000002f511ff601000000288568878100000027b068740100000020e4b1058100000019f7e89fc100000014c6575c810000000f94c09b010000000cfbefbc01000000053193180100000016818e7f01000000114ff7bd810000000cfbf8e3c100000007ca67a08100000005319a6b010000000531931801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,95],⟨[0,1,2],[3,5]⟩⟩,[(16506,.vote 9 10),(18554,.nested 9 10),(23193,.late 3 9),(41747,.late 3 11)],0x100000044c645cf8100000040e00f1b010000003d84530b8100000036426047810000002f133ca5110000002ed4310d0100000027923e49010000002858a6858100000020d500e88100000019eb88e64100000014bc69db810000000f8d504f010000000cf5c90701000000052f1d36010000001676c2d3010000001147a946810000000cf5bfdf4100000007c6a0d481000000052f15e301000000052f1d3601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,127],⟨[0,1,2],[3,5]⟩⟩,[(9163,.wait 8 9 8),(43414,.nested 9 10),(47423,.late 3 11)],0x100000030f018a4d10000002e17245c310000002ba35037d1000000265687cad10000002109bf5dd10000002109bf5dd10000001bbcf6f0d10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,255],⟨[0,1,2],[3,5]⟩⟩,[(28640,.vote 8 9),(36119,.vote 9 10),(3857,.both 8 9),(6172,.nested 9 10),(25211,.late 3 11)],0x10000001f5fa9cda10000001ddc230a810000001c8e5eeca100000019bd140ba100000016ebc92aa100000016ebc92aa1000000141a7e49a1000000141a7e49a100000011514fbf710000000f8b2334e10000000b9e814fd1000000096fd18da1000000061b43014100000004416b9a0100000002c6e066e100000000ecfa59a100000000ecebb3a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,383],⟨[0,1,2],[3,5]⟩⟩,[(31225,.vote 7 8),(34387,.late 3 10),(34387,.late 3 11)],0x10000004904944b0100000044e36e92c10000004154f0790100000039a54ca70100000031f5a8d50100000031f5a8d5010000002a460503010000002a460503010000002296613101000000199eccbc01000000199eccbc010000001337198d010000000b8775bb0100000007afa3d2010000000b8775bb0100000007afa3d201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,511],⟨[0,1,2],[3,5]⟩⟩,[(44849,.vote 7 8),(26776,.late 3 10),(27842,.late 3 11),(533,.slope 9 10)],0x100000039fd04b50100000036b577ad4100000033e26287010000002dc7c0590100000027ad1e2b0100000027ad1e2b0100000021927bfd0100000021927bfd010000001b77d9cf01000000143f5ceb010000001537181b810000000f1c75ed810000000927f34501000000061aa22e01000000061aa22e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,767],⟨[0,1,2],[3,5]⟩⟩,[(13091,.wait 8 9 8),(29750,.late 3 9),(57159,.late 3 11)],0x1000000594a4165a100000054125963c10000004f93c4dea100000045dd4857a10000003c26cbd0a10000003c26cbd0a100000032704f49a100000032704f49a100000028dcf46e4100000022c8c42be10000001529b80901000000103cec5d010000001c4862dd110000000cc6aa0a0100000009d9a50d41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,383],⟨[0,1,2],[3,5]⟩⟩,[(13263,.nested 7 8),(6632,.successor 8),(28448,.late 3 8),(51658,.late 3 10)],0x10000004d32ce9081000000486378c2c1000000443ef4b2810000003b4b1ad481000000325740f681000000325740f68100000029636718810000002963671881000000218c28b9c10000000f18ab780100000019291319a10000000a10688c010000000a10738881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,511],⟨[0,1,2],[3,5]⟩⟩,[(22277,.vote 7 8),(9203,.nested 7 8),(34260,.late 3 10),(34260,.late 5 10)],0x100000046fb7f566100000046fb7f56610000004161bef9e100000039b95f81e100000032110009e100000032110009e10000002a68a091e10000002a68a091e10000002302144c2100000014ea84d601000000198b5e5e810000000f50bef001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,3],⟨[0,1,2],[5]⟩⟩,[(49579,.nested 8 9),(50421,.late 5 10)],0x1000000355286bf210000003594549d810000003154640ac10000002a4f37bf81000000234a0b7441000000234a0b74410000001c44df29010000001c44df2901000000153fb2ddc10000000e3a86928100000000302dfc010000003461a0d321000000307b951cc1000000298e7fcf8100000022a16a824100000022a16a82410000001bb45535010000001bb455350100000014c73fe7c10000000dda2a9a81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,5],⟨[0,1,2],[3]⟩⟩,[(49114,.nested 8 9),(50886,.late 3 10)],0x10000003620051d0100000035d06a8fc100000031cf7356810000002ac04cb90100000023b1261b8100000023b1261b810000001ca1ff7e010000001ca1ff7e010000001592d8e0810000000e83b24301000000006565080100000033d57167c100000030072cb281000000292ab89901000000224e447f81000000224e447f810000001b71d066010000001b71d0660100000014955c4c810000000db8e83301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,7],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 8 9),(51473,.late 3 10)],0x100000036d05bef8100000033b926aa21000000326acc03c10000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,255,15],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 8 9),(51406,.late 3 10)],0x10000003560a91381000000324a7b74410000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,31],⟨[0,1,2],[3,5]⟩⟩,[(47323,.nested 8 9),(52677,.late 3 10)],0x10000003524430a4100000031fa8bf5610000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,47],⟨[0,1,2],[3,5]⟩⟩,[(47374,.nested 8 9),(52626,.late 3 10)],0x10000003432316f810000003109430ac10000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,63],⟨[0,1,2],[3,5]⟩⟩,[(47510,.nested 8 9),(52490,.late 3 10)],0x10000003395259401000000306e4e5a410000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,95],⟨[0,1,2],[3,5]⟩⟩,[(47615,.nested 8 9),(52385,.late 3 10)],0x1000000330193de410000002fdc59d2e10000002d26d4ab41000000274c15784100000021aa19372100000020ffd061810000001b25112e810000001dce348501000000169ee3a6c10000000f6f92c8810000000110f10c010000001a9b61610100000013f48908c10000000d4db0b081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,127],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 8 9),(54717,.late 3 10)],0x1000000358f52e08100000032464046a10000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,3],⟨[0,1,2],[5]⟩⟩,[(38832,.nested 8 10),(10769,.nested 9 10),(50398,.late 5 11)],0x1000000387c29c44100000038bd4c9001000000347e2cbac10000002d79809c010000002674d47d410000002674d47d410000001f70285e810000001f70285e81000000186b7c3fc10000001166d02101000000035d77e3810000000b34b0c401000000002d9ace01000000376a88f0410000003383594dc10000002c957a960100000025a79bde4100000025a79bde410000001eb9bd26810000001eb9bd268100000017cbde6ec100000010ddffb70100000003024247810000000ad97b2801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,5],⟨[0,1,2],[3]⟩⟩,[(41784,.nested 8 10),(7374,.nested 9 10),(50842,.late 3 11)],0x1000000388297440100000038344afd4100000034339852810000002d2563680100000026172e7d8100000026172e7d810000001f08f993010000001f08f9930100000017fac4a88100000010ec8fbe0100000002d025e9010000000c6d57d40100000000605bf80100000035f2232d4100000032219e7e810000002b43979001000000246590a181000000246590a1810000001d8789b3010000001d8789b30100000016a982c4810000000fcb7bd601000000020f6df9010000000bac9fe401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,7],⟨[0,1,2],[3,5]⟩⟩,[(41902,.nested 8 10),(6688,.nested 9 10),(51410,.late 3 11)],0x1000000393bba490100000036257cec4100000034d86b25810000002dbe061d0100000026a3a1148100000026a3a114810000001f893c0c010000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e8100000023ceee9e810000001d0537e2010000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,15],⟨[0,1,2],[3,5]⟩⟩,[(42015,.nested 8 10),(6631,.nested 9 10),(51354,.late 3 11)],0x100000037c5e80b0100000034b0870b410000003208a81d010000002da759ab81000000268e284101000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de650100000023d4de65010000001d0926f6810000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,31],⟨[0,1,2],[3,5]⟩⟩,[(32308,.nested 8 9),(32159,.nested 9 10),(35533,.late 3 11)],0x1000000271d106be100000024fadffc01000000232474f4e10000001f2bd97de10000001c65ef35e10000001a99e56f6100000017874edba100000017874edba100000012a8ae81610000000eb123de210000000325b7bba10000000a88f8ce0100000000c10fd40100000019211310c100000014a2faa08100000014a2faa0810000001024e230410000000c8ddf770100000001c38328810000000906d92601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,47],⟨[0,1,2],[3,5]⟩⟩,[(32209,.nested 8 9),(32152,.nested 9 10),(35639,.late 3 11)],0x100000026a9a8a8c10000002485d71b2100000022ae04d3c10000001eb260fec10000001a43c120c10000001c82ad4dc100000017a11166c100000015d52142c100000012bf757fc10000000ec43a09810000000334415a010000000a8ed29b8100000000c7871a0100000019244760c100000014a66f06c1000000102896acc10000000c911ec38100000001c8ad2e0100000008ffc46781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,63],⟨[0,1,2],[3,5]⟩⟩,[(32233,.nested 8 9),(32190,.nested 9 10),(35577,.late 3 11)],0x1000000264a3c8f0100000024275efaa100000022505ed4010000001e568119010000001a3643c2410000001aa96295810000001795c2810100000015c947340100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,95],⟨[0,1,2],[3,5]⟩⟩,[(32224,.nested 8 9),(32212,.nested 9 10),(35564,.late 3 11)],0x100000025faec9a8100000023d8422e0100000022016e16810000001e07ef92810000001a34d7610100000019c1a4698100000015c825e5810000001794f1c38100000012b50d50810000000ebba4c581000000032ee40f810000000a8072300100000000bfcd900100000014b28eaa01000000103290ff010000000c990f3c0100000001cc1c16010000000900d71001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,127],⟨[0,1,2],[3,5]⟩⟩,[(16967,.vote 9 10),(8911,.nested 9 10),(25450,.late 3 9),(14312,.late 3 10),(34361,.late 3 11)],0x10000004e2569cda100000049b20b748100000045dcbcbca10000003d940faba1000000354b629aa1000000354b629aa10000002d02b589a10000002d02b589a100000024f9c4ffe10000001c715b67a10000001110d330810000000e38a6d60100000005b042bc0100000013e8fccbe10000000e38b491a100000005b04db88100000005b042bc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,255],⟨[0,1,2],[3,5]⟩⟩,[(49937,.late 3 9),(25031,.late 3 10),(25031,.late 3 11)],0x10000006494f2f5010000005e93d508610000005967f468010000004e3af5db01000000430df74e01000000430df74e0100000037e0f8c10100000037e0f8c1010000002cb3fa34010000002186fba7010000000dfcb6990100000014f22114010000000598490a0100000014f22114010000000598490a010000000b296b0601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,3],⟨[0,1,2],[5]⟩⟩,[(7590,.nested 9 11),(41860,.nested 10 11),(50550,.late 5 12)],0x10000003edb369c410000003f20d883810000003adc4ae90100000033d459ff810000002ccc6916010000002ccc69160100000025c4782c8100000025c4782c810000001ebc87430100000017b496598100000010aca5700100000012287271010000000c2ff20e01000000029cc39d01000000003ef148010000003d421648410000003962a33901000000327a2af3810000002b91b2ae010000002b91b2ae0100000024a93a688100000024a93a68810000001dc0c2230100000016d849dd810000000fefd19801000000118b173d010000000bb20f7e01000000021ee10d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,5],⟨[0,1,2],[3]⟩⟩,[(7024,.nested 9 11),(42373,.nested 10 11),(50603,.late 3 12)],0x10000003f0f7c8b410000003ec847fda10000003ac909b60100000033bff5a9410000002cb6e19c810000002cb6e19c8100000025adcd8fc100000025adcd8fc10000001ea4b98301000000179ba576410000001092916981000000126ea63e410000000c60c4d581000000028069500100000000450204010000003d07bae3a1000000392afd9e0100000032446a93410000002b5dd788810000002b5dd788810000002477447dc10000002477447dc10000001d90b1730100000016aa1e68410000000fc38b5d8100000011c22134410000000bd6c0cd8100000001f6654801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(5626,.nested 9 11),(43436,.nested 10 11),(50938,.late 3 12)],0x10000003f3da800810000003c2eabfcc10000003aeb3a270100000033daf5e4810000002ccab1a2010000002ccab1a20100000025ba6d5f8100000025ba6d5f810000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f50810000002ab1f74a010000002ab1f74a0100000023d75f438100000023d75f43810000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(5668,.nested 9 11),(43399,.nested 10 11),(50933,.late 3 12)],0x10000003ddf8636810000003ad09ddfa1000000382e51c78100000033dc11b4c10000002ccbe8e9810000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd810000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(43706,.nested 10 11),(9722,.late 3 10),(46572,.late 3 12)],0x100000041c66371010000003e651340c10000003b7bcddf010000003531384d01000000308772d5010000002e163aae010000002904412f810000002904412f8100000021810f8a0100000019fddde481000000127aac3f0100000013eb2132810000000d7e159b01000000037448f40100000000a3fe6c010000002d537ab901000000262248498100000026224849810000001ef115da0100000017bfe36a81000000108eb0fb0100000012512524810000000c3618c301000000022c4c1c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,47],⟨[0,1,2],[3,5]⟩⟩,[(43780,.nested 10 11),(9658,.late 3 10),(46562,.late 3 12)],0x100000040d7c504010000003d779805810000003a8f4d70010000003446d5dc010000002d61cc7e810000003070a56e0100000028ef0a4701000000267cc32101000000216d6f200100000019ebd3f901000000126a38d20100000013e70d7f010000000d79c3a6010000000367028401000000009f2ff4010000002d54b5aa010000002622b27d010000001ef0af500100000017beac2301000000108ca8f6010000001259159d010000000c3b63be010000000228a29c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(43822,.nested 10 11),(9688,.late 3 10),(46490,.late 3 12)],0x1000000405a58dc810000003cfad123c10000003a1314e68100000033cbd0f0810000002d504f90c10000002ded07ce0100000028df345281000000266c535d81000000215e7fe20100000019ddcb7181000000125d17010100000013db4041810000000d6fb8d901000000035bae20010000000098aa08010000002630372e810000001efbd7c20100000017c7785581000000109318e901000000125d972d810000000c3e64c901000000022a5a1001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,95],⟨[0,1,2],[3,5]⟩⟩,[(41595,.nested 10 11),(11554,.late 3 10),(46851,.late 3 12)],0x10000004350defd810000003fcf1be4a10000003cc9e3fe810000003642e8ff810000002fed83c9e10000002f58c26dc100000028d1c76ec10000002b24ccdf4100000023744f28010000001bc3d170c1000000141353b981000000145e8943c10000000df89b928100000004b2584b01000000012cc030010000002617b428410000001efd96890100000017e378e9c100000010c95b4a81000000116ea8cbc10000000b9f1b32810000000295200c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(41651,.nested 10 11),(11570,.late 3 10),(46779,.late 3 12)],0x100000042d878d8c10000003f57921ce10000003c531801c100000035cdb72ac10000002f485653c10000002f485653c100000028c2f57cc100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(12275,.vote 10 11),(29242,.late 3 10),(29242,.late 3 11),(29242,.late 3 12)],0x1000000629b3e82010000005d56c78ec100000058cd6218010000004eff85ae010000004531a944010000004531a944010000003b63ccda010000003b63ccda010000003195f0700100000027c81406010000001f785e6b810000001887d99a010000001265e3338100000010571a060100000006893d9c0100000015c978080100000010571a060100000009cddc6a0100000006893d9c0100000006893d9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(206,.vote 10 11),(33265,.late 3 10),(33265,.late 3 11),(33265,.late 3 12)],0x10000006ea27d404100000068a4821421000000637b54d74100000058542c6e410000004d2d0405410000004d2d0405410000004205db9c410000004205db9c4100000036deb333410000002bb78aca41000000217e506a010000001a0ee02401000000129f6fde01000000129698af01000000076f704601000000129698af01000000076f704601000000076f704601000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,767],⟨[0,1,2],[3,5]⟩⟩,[(2024,.height 11),(50000,.late 3 11),(47976,.late 3 12)],0x1000000737be760010000006d99e21301000000684ee180010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(5267,.height 11),(50000,.late 3 11),(44733,.late 3 12)],0x1000000743aa380010000006e8a779821000000690d9da0010000005de097c00100000052b391e00100000052b391e00100000047868c000100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,1535],⟨[0,1,2],[3,5]⟩⟩,[(9680,.height 11),(50000,.late 3 10),(40320,.late 3 12)],0x10000006fc23ac0010000006a55e44201000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,511,2047],⟨[0,1,2],[3,5]⟩⟩,[(11319,.height 8),(4406,.height 11),(42137,.late 3 12),(42137,.late 5 12)],0x10000007507aa46a10000007507aa46a10000006c625f4a01000000613560bd01000000560862300100000056086230010000004adb63a3010000004adb63a3010000003fae651601000000348166890100000027a49ee0010000002a2c4c8a010000001dbb7728010000001dbb77280100000013d24f7001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,767],⟨[0,1,2],[3,5]⟩⟩,[(50000,.late 3 9),(50000,.late 3 11)],0x1000000684ee18001000000624dbfa4010000005d21dba00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(873,.height 8),(49564,.late 3 11),(49564,.late 5 11)],0x10000006ca32faf010000006ca32faf01000000646fffba810000005942f287810000004e15e554810000004e15e5548100000042e8d8218100000042e8d8218100000037bbcaee810000002c8ebdbb81000000213c397801000000216e2d8e010000001628265001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,3],⟨[0,1,2],[5]⟩⟩,[(49424,.nested 9 10),(50576,.late 5 11)],0x10000003c84fd16010000003ccb6484010000003885e8e001000000317d6924010000002a74e968010000002a74e96801000000236c69ac01000000236c69ac010000001c63e9f001000000155b6a34010000000e52ea78010000000041eb00010000003b1a709601000000373c51e0010000003054c7a401000000296d3d6801000000296d3d68010000002285b32c010000002285b32c010000001b9e28f00100000014b69eb4010000000dcf147801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,5],⟨[0,1,2],[3]⟩⟩,[(49057,.nested 9 10),(50943,.late 3 11)],0x10000003d418462410000003cf038cb2100000038eee8c20100000031de8908410000002ace294e810000002ace294e8100000023bdc994c100000023bdc994c10000001cad69db01000000159d0a21410000000e8caa6781000000006beaf4010000003a9eac8d2100000036d351fe010000002ff8e7be41000000291e7d7e81000000291e7d7e810000002244133ec10000002244133ec10000001b69a8ff01000000148f3ebf410000000db4d47f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(48485,.nested 9 10),(51515,.late 3 11)],0x10000003df99fbb410000003ae1c5302100000039928f4a010000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 9 10),(51473,.late 3 11)],0x10000003c910372810000003979ce2d2100000036d05bef81000000326acc03c10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(48613,.nested 9 10),(51387,.late 3 11)],0x10000003aa51bb681000000378f38db6100000034e6ea15810000002f28b874810000002b3a22e8810000002882b8c90100000024203c37c100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,47],⟨[0,1,2],[3,5]⟩⟩,[(47247,.nested 9 10),(52753,.late 3 11)],0x10000003b924844010000003867661ea100000035ad01c1010000002fc7bb3e0100000029397ccf610000002c86546981000000254f1e0f4100000022ab3e60c10000001e17e7b50100000016e0b15ac10000000fa97b0081000000013b0e4c01000000279a1b398100000021006c05410000001a66bcd10100000013cd0d9cc10000000d335e6881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(47323,.nested 9 10),(52677,.late 3 11)],0x10000003b075ce94100000037dda5d4610000003524430a410000002f41292b410000002925a576e100000029cee2f701000000253e44184100000022994e17c10000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,95],⟨[0,1,2],[3,5]⟩⟩,[(47368,.nested 9 10),(52632,.late 3 11)],0x10000003a86df3c01000000375dd93b0100000034a50ef4010000002ec33eac010000002919e5f50100000028707f4201000000228eaefa01000000253449c6010000001dffac180100000016cb0e6a010000000f9670bc01000000012d35600100000021160ef6010000001a780bf80100000013da08fa010000000d3c05fc01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(47458,.nested 9 10),(52542,.late 3 11)],0x100000039f665268100000036cec14d410000003417280c810000002e37eaf2810000002858add8810000002858add881000000227970be81000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 9 10),(54717,.late 3 11)],0x10000003bacca27810000003863b78da1000000358f52e0810000002f71db9981000000295464528100000029546452810000002336ed0b810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(10769,.vote 9 10),(44615,.late 3 10),(44615,.late 3 11)],0x1000000608a9e23810000005b2f08dc410000005691ba19810000004c98d60f81000000429ff20581000000429ff2058100000038a70dfb8100000038a70dfb810000002eae29f18100000024b545e7810000001abc61dd8100000009f8e40a0100000009f8e40a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,47],⟨[0,1,2],[3,5]⟩⟩,[(21162,.vote 4 5),(24258,.nested 4 5),(12129,.successor 5),(42451,.late 3 7)],0x10000001f2d35b2810000001ca0ae86610000001a6ead498100000017b8aa0d010000000a2a8ee20100000010f1a1f5c100000006c709ec0100000006c7113f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,63],⟨[0,1,2],[3,5]⟩⟩,[(60568,.vote 4 5),(4026,.wait 1 2 1),(4026,.nested 4 5),(31380,.late 3 7)],0x100000016dc947f8100000016dc9365810000001441291f8100000010dc2af701000000099eff58010000000ba5543701000000070393f801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,3],⟨[0,1,2],[5]⟩⟩,[(61694,.vote 0 1),(22139,.vote 5 6),(2051,.nested 0 1),(1515,.successor 2),(1010,.successor 3),(505,.successor 4),(3566,.nested 5 6),(7519,.late 5 7)],0x1000000054d1777e1000000046aeb6181000000046ae7b8010000000388ba1b8100000002a68c7f0100000000e231460100000002356b02e100000001c453e60100000001533eec8100000000e229f301000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,5],⟨[0,1,2],[3]⟩⟩,[(80647,.vote 1 2),(8809,.nested 5 6),(10544,.late 3 7)],0x10000000704a1224100000006e09165c10000000615f8550100000004a94c0241000000033c9faf810000000063470a01000000058518c2c100000004ec23370100000003b11a69410000000276119b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,7],⟨[0,1,2],[3,5]⟩⟩,[(53733,.vote 5 6),(15604,.nested 5 6),(30663,.late 3 7)],0x100000015cee2c00100000013f78e0c6100000012d13802010000000ef455b6010000000b17736a01000000035daed20100000008b82b8c01000000068a20a901000000045c15c601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,3],⟨[0,1,2],[5]⟩⟩,[(18721,.vote 5 6),(3339,.vote 5 7),(28686,.vote 6 7),(8420,.nested 5 6),(15155,.nested 6 7),(25680,.late 5 8)],0x10000001673ea9dc10000001725dba74100000014b38b598100000011a4a942410000000e1d543501000000070eaa1a8100000008968b26010000000670e85c81000000025a3ece010000000bddcffec10000000b4a9021810000000968cd7141000000070e97cb01000000025a2c7e8100000003875e3501000000025a3ece01000000000000000,0x200800,5⟩,
  ⟨⟨[0,0,1,7,15,31,15,5],⟨[0,1,2],[3]⟩⟩,[(12025,.vote 6 7),(31290,.nested 5 6),(27328,.nested 6 7),(29357,.late 3 8)],0x100000015fdfa6a0100000015c1a706210000001379886301000000104df5ef810000000b62c81501000000018c6c60010000000e3f4db78100000009a63c5f01000000007419ae0100000013b733772100000011a921ab010000000eb79c0e810000000a067b0b0100000000a43904010000000d1d0d848100000008be090301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,7],⟨[0,1,2],[3,5]⟩⟩,[(34601,.nested 5 6),(32212,.nested 6 7),(33187,.late 3 8)],0x100000018e147e38100000016e3271961000000161230f981000000126dca84410000000cda6b698100000001b3ad34010000000f0bc26a410000000a1a6faf810000000037ca3a01000000153308118100000011aa86b9410000000c330cbb81000000014418c0010000000e8048d94100000009aadb3b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,15],⟨[0,1,2],[3,5]⟩⟩,[(23456,.vote 5 6),(16972,.vote 6 7),(10183,.nested 5 6),(18330,.nested 6 7),(31059,.late 3 8)],0x10000001b7c037b81000000199e987f6100000018036892810000001556be8641000000111232c08100000008891b3501000000097bd67d41000000071ce1532100000002d85bf6010000000b617ca94100000008891ede8100000002d863490100000004448472c100000002d8584c81000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,31],⟨[0,1,2],[3,5]⟩⟩,[(33631,.vote 5 6),(17632,.vote 6 7),(7751,.nested 5 6),(16245,.both 6 7),(24740,.late 3 8)],0x100000015279e331100000013ab54d9910000001263cd07110000000ff99588610000000cfe53db21000000067f2bd061000000075015ed71000000056a015641000000022a68d221000000067f1964c1000000022a5a2c21000000022a650c81000000000000000,0xc000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,7,15,31,15,63,3],⟨[0,1,2],[5]⟩⟩,[(1557,.vote 7 8),(25863,.nested 5 6),(27664,.wait 6 7 6),(22332,.nested 7 8),(22584,.late 5 9)],0x100000011ac25a88100000011c7d4cb810000000fe16dc0810000000dbeca8ac10000000995b336810000000143848e010000000b1ec83ec10000000773755381000000002b33920100000001185fa201000000000e6b6801000000115cd6ec810000000f9954b8810000000d7de736c1000000095c05968100000001184256010000000af38606c1000000074f68cf81000000000e5cc20100000000fb88d201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,5],⟨[0,1,2],[3]⟩⟩,[(8395,.wait 6 7 6),(45162,.nested 7 8),(46443,.late 3 9)],0x100000027142cc32100000026d055050100000023267429a10000001cc936d7c1000000163eea98a10000000fb49e59810000001657a4840100000010d40e8c810000000b5078950100000002a005db4100000000494ca6010000002561d5c70100000021dc9b3ea10000001ba4043fc1000000153e5e53a10000000ed8b86781000000157bbe9201000000101cceed810000000abddf4901000000020d6c8f41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,7],⟨[0,1,2],[3,5]⟩⟩,[(7564,.wait 6 7 6),(45016,.nested 7 8),(47420,.late 3 9)],0x100000027fd87008100000025249e860100000023f2cf4e810000001d786ea70100000016d574e28100000010327b1e010000001762a2200100000011ac5d4e010000000bf6187c0100000002ec87950100000000898ed8010000002187cc82810000001b5233470100000014f400ee810000000e95ce960100000015c5f5980100000010547832010000000ae2facc0100000001d969e501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,15],⟨[0,1,2],[3,5]⟩⟩,[(26545,.nested 5 6),(27734,.wait 6 7 6),(22362,.nested 7 8),(23359,.late 3 9)],0x100000011ce8145810000001067723ce10000000f3232d8810000000e3e21650100000009f995fe8100000001707f31810000000bda59d2c1000000080240808100000000520ddc01000000014afd248100000000390c7e010000000d69f4fd010000000941efd58100000000f1e586810000000b38f99141000000077d667e01000000000c80af0100000000d8e42881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,31],⟨[0,1,2],[3,5]⟩⟩,[(20316,.vote 5 6),(6808,.vote 6 7),(22079,.vote 7 8),(9331,.wait 6 7 6),(15630,.nested 7 8),(25836,.late 3 9)],0x10000001a10c0c09100000018839e9411000000172d943c910000001463723a31000000117ab6af610000000c8c2e61510000000a886da501000000092002cc8100000006d8012f0100000005b3ff6b910000000247fdf4010000000aa2bcd36100000006d80c2341000000036c07ea8100000002480547010000000248019541000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,63],⟨[0,1,2],[3,5]⟩⟩,[(44585,.vote 5 6),(23695,.vote 6 7),(9029,.vote 7 8),(4303,.both 6 7),(6884,.nested 7 8),(11503,.late 3 9)],0x10000000cb15ab2810000000c0089b7e10000000b684035810000000a283227b100000008d60b3b810000000631bd6321000000047a900c3100000003ac91ac310000000318dcb6610000000294c5c8f100000001084d22010000000318d5fd2100000001084272610000000108511861000000000000000,0x4200000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,79],⟨[0,1,2],[3,5]⟩⟩,[(49528,.nested 5 6),(14502,.successor 6),(472,.late 3 8),(35498,.late 3 9)],0x10000001caa94c2010000001a81acb34100000018a5789c0100000017a184c201000000109b40500100000002a9b97c0100000020ae00c70100000017608de60100000004e76ab8010000000273b55c0100000004b166980100000014f7cb46010000000dff07dc01000000001b021001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,95],⟨[0,1,2],[3,5]⟩⟩,[(49548,.nested 5 6),(15719,.successor 6),(452,.late 3 8),(34281,.late 3 9)],0x10000001bf79fc50100000019e1bb61210000001815e7ae0100000017584e150100000010527780010000000260a76e010000001f7dc309010000001671cada010000000459da7c01000000022ced3e010000000426204c010000000dfebe9e010000000019dd1801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,127],⟨[0,1,2],[3,5]⟩⟩,[(49450,.nested 5 6),(20186,.successor 6),(38,.late 3 8),(29984,.late 3 9),(342,.slope 7 8)],0x10000001936b9ab0100000017693f56c100000015dbc9f9010000001624129c810000000f25ea950100000001299a86010000001903dede810000001101fd95010000000217a4060100000001242aec01000000021d13a0010000000015be6801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,191],⟨[0,1,2],[3,5]⟩⟩,[(34276,.vote 5 6),(6662,.vote 6 7),(7636,.nested 5 6),(19090,.wait 6 7 6),(9545,.successor 7),(22790,.late 3 9)],0x100000017ec686601000000168e1869c10000001560617401000000133e337ec100000010339ff8610000000a5c93b2810000000766b6630100000005ebc51c010000000470d3d5010000000766afd4e100000002f5e28e0100000002f5dd4f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,63,255],⟨[0,1,2],[3,5]⟩⟩,[(25490,.nested 5 6),(12745,.successor 6),(47445,.late 3 9),(14319,.late 5 9)],0x100000038245a3b210000003627297ae100000032195f49c10000002d553efe4100000023b3468a8100000015e9c7840100000026130127810000001d08f75b01000000106f55a301000000106f55a3010000000af4e3c201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,79],⟨[0,1,2],[3,5]⟩⟩,[(23951,.nested 5 6),(11976,.successor 6),(11079,.late 3 6),(52994,.late 3 8)],0x1000000340b04238100000030322121210000002ce1df788100000027baad3cc10000001e8f9ba0c10000000dc0a910010000001e8f89514100000016eba77221000000092b119c010000000dc094ebc1000000092b0df281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,95],⟨[0,1,2],[3,5]⟩⟩,[(49661,.nested 5 6),(11473,.successor 6),(38866,.late 3 8)],0x10000001e453cee810000001befd0f1c100000019ed45d8810000001840c18741000000113d57ac81000000033683f70100000022ff13412100000018ff56e561000000061f70a6010000000de0081181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,127],⟨[0,1,2],[3,5]⟩⟩,[(49716,.nested 5 6),(18884,.successor 6),(31400,.late 3 8)],0x10000001a12231a01000000182f7a4301000000168fc6a201000000168d496d010000000f8b0db2010000000186963c010000001a6e4a6901000000121638ea0100000002cc2bd801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,3],⟨[0,1,2],[5]⟩⟩,[(43547,.vote 5 6),(9034,.vote 6 7),(77,.nested 5 6),(22968,.nested 6 7),(24375,.late 5 8)],0x100000016658ed5210000001693ac8ec1000000147e9463c10000001120ece4c10000000dc3d263810000000707696a01000000005b862d010000000050825a0100000014fb444021000000133c8afbc1000000100724a9c10000000cd24b5581000000066664b601000000000581e981000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,5],⟨[0,1,2],[3]⟩⟩,[(9543,.vote 5 6),(23663,.vote 5 7),(8609,.vote 6 7),(9946,.nested 5 6),(17903,.nested 6 7),(30336,.late 3 8)],0x100000019e3451da1000000191111ec2100000016ff66fce1000000131b6e1da10000000f7e98e9e1000000085640688100000008563cbf0100000002c76c06010000000dbd8c65410000000d0f9779010000000a8f549cc10000000856356c0100000002c7685c8100000002c764b301000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,7],⟨[0,1,2],[3,5]⟩⟩,[(29202,.vote 5 7),(12102,.nested 5 6),(21784,.nested 6 7),(36912,.late 3 8)],0x10000001d8d8d9dc10000001b562abbc10000001a094dbfc1000000154d6e7dc100000010e81ea841000000087413e8010000000a24dd5d010000000361a190010000000e339847c10000000b2889cdc100000008740ac0410000000361a1900100000003619a3d01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,15],⟨[0,1,2],[3,5]⟩⟩,[(19445,.vote 5 6),(23819,.vote 6 7),(9698,.nested 5 6),(17457,.nested 6 7),(29580,.late 3 8)],0x100000019e79ba6810000001820ec9e01000000169951428100000013c7e3974100000010421a0c01000000082110af8100000006c62c5d4100000002b5af02010000000a4bff104100000008210d060100000002b5b2ab8100000002b5a7af01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,3],⟨[0,1,2],[5]⟩⟩,[(5255,.vote 7 8),(25144,.nested 5 6),(25144,.nested 6 7),(22105,.nested 7 8),(22353,.late 5 9)],0x1000000123b3d60c100000012569ed0a100000010753404610000000d57924aa10000000ba1a0a4e10000000296fd0961000000084da77b0100000000aab3f3810000000a0062fc01000000018411b4010000000722d20401000000000e30d00100000011f44950c10000001035585c610000000d1ecf0aa10000000b6ff5cce100000002738301610000000823150b01000000008e52538100000009d5d08c010000000167b014010000000706706401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,5],⟨[0,1,2],[3]⟩⟩,[(631,.vote 7 8),(25721,.nested 5 6),(25721,.nested 6 7),(23821,.nested 7 8),(24107,.late 3 9)],0x100000013fe835b0100000013e0b8016100000011f72ff7c10000000e9b1979010000000caef417c10000000316e4df410000000930e416810000000108c5fb810000000a40b02a810000000190ac05810000000750707b8100000000105d7401000000138ee4bd6100000011ad8b6dc10000000e59a3a9010000000c75ad01c100000002edfb3d4100000008ffcbba8100000000e80b13810000000a0f97ce81000000016ff11d81000000072fb59381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,7],⟨[0,1,2],[3,5]⟩⟩,[(25213,.nested 5 6),(25213,.nested 6 7),(24136,.nested 7 8),(25439,.late 3 9)],0x1000000158572656100000013fe6a70c1000000135a43ee610000000fd5d0cb610000000dba0a6be100000003dfca9ee10000000a22552b8100000001b0c222010000000abc66168100000001fdca978100000007a07da581000000004a8eea01000000120ac0d1610000000eab9523610000000cb51638e100000003256555e10000000942a86d81000000011ba44e0100000009dcb958810000000168acc381000000070b5fd181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,15],⟨[0,1,2],[3,5]⟩⟩,[(7326,.vote 5 6),(4089,.vote 5 7),(8201,.vote 5 8),(9002,.nested 5 6),(16203,.nested 6 7),(21964,.nested 7 8),(33216,.late 3 9)],0x10000001f355fd8a10000001d36ccf0a10000001b7f0e98a10000001865d6a1a100000014c6bc11c10000000b51477dc10000000d42bd584100000006499c8c010000000dcda382e1000000064997f821000000078b8ffb010000000283d838010000000f986a1b010000000d3b3369c1000000064997f82100000006f920cc410000000283d83801000000078406f6e10000000283d48e810000000283df8b01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,31],⟨[0,1,2],[3,5]⟩⟩,[(18928,.vote 5 6),(12619,.vote 6 7),(6309,.vote 7 8),(4583,.nested 5 6),(11238,.nested 6 7),(16561,.nested 7 8),(3736,.late 3 6),(26026,.late 3 9)],0x10000001d2b7947610000001b61fe10a100000019d7f9e16100000016847a7b610000001418984be10000000cb12d8d010000000a93be5f8100000006589b5a610000000a93de6aa10000000549f17f410000000549f61321000000021d9776010000000cb12d8d0100000006588bca010000000549d60801000000021d7dd3810000000658b41281000000021d902301000000021d93cc81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,63],⟨[0,1,2],[3,5]⟩⟩,[(33214,.vote 5 6),(31017,.vote 6 7),(15994,.vote 7 8),(4395,.nested 6 7),(9888,.late 3 8),(5493,.late 3 9)],0x100000010159eb7c10000000f293194e10000000e5d90e8c10000000ca58319c10000000b0ce4c701000000075dea3081000000044c17890100000003aeef9a0100000004e95aef410000000311d566a100000001d777cd01000000013a4fde0100000003aefa9681000000013a4fde01000000013a5ada81000000000000000,0x2c00000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,95],⟨[0,1,2],[3,5]⟩⟩,[(31000,.vote 5 6),(14640,.nested 5 6),(7320,.successor 6),(15180,.late 3 8),(28740,.late 3 9),(3120,.slope 7 8)],0x100000023fec86001000000215bac9a010000001f1638b0010000001a2da90001000000167f3d3c010000000d0dacc0010000001188f1ec01000000095aad1c010000000e50f86c010000000622b39c010000000a39d6040100000004172268010000000a39d6040100000004172268010000000417226801000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,127],⟨[0,1,2],[3,5]⟩⟩,[(58293,.vote 5 6),(5395,.late 3 8),(26006,.late 3 9),(10305,.slope 7 8)],0x10000001971605101000000178eb38aa100000015eefc8601000000126c98bb010000000eea34f0010000000847637a010000000847637a0100000004c4ffaf0100000008c60bcb010000000543a0ad010000000543a0ad0100000003826b1e0100000003825c7801000000000000000,0x8000000000,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,159],⟨[0,1,2],[3,5]⟩⟩,[(21043,.nested 6 7),(10522,.successor 7),(28073,.late 3 6),(1769,.late 3 7),(38594,.late 3 9)],0x100000037b13d35e10000003395498a61000000300b44f9e100000028654cbde10000002282e0d22100000014ea70b1c100000014ea76300100000009697f0e010000001c3c77abc10000000fafc913a10000000fafcda78100000006464af0010000000fafdb6321000000064655ec810000000646599601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,191],⟨[0,1,2],[3,5]⟩⟩,[(26515,.nested 6 7),(13258,.successor 7),(6912,.late 3 7),(53314,.late 3 9)],0x100000035c87ad5c1000000322ab9ff010000002f0d666fc100000028525209c100000023d0348c010000001dd81ef8c100000011e81def810000000d6e175e010000001dd80de1c1000000166209f4210000000d6e08b80100000008f405d00100000008f4022681000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,31,223],⟨[0,1,2],[3,5]⟩⟩,[(15077,.gap 5 7),(7539,.successor 7),(27384,.late 3 6),(50000,.late 3 9)],0x10000003f10e8ec810000003a6b6a5981000000366aef94810000002dc4f63c8100000025f6ae2d8100000012fb58eb810000001fa2dc1b010000000e3c839b010000001fa2cb04010000000e3c74f50100000017ba184301000000097da34e01000000097da34e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,31,255],⟨[0,1,2],[3,5]⟩⟩,[(24158,.gap 5 7),(12079,.successor 7),(44965,.late 3 9),(18798,.late 5 9)],0x100000037e13e0cc1000000364f055f2100000031e1eb1f010000002ac1a4f60100000024faf40a01000000171ac3b0010000001ddaade101000000115412c4010000001ddaade101000000115412c40100000016ba67b8010000000b8d61d801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,3],⟨[0,1,2],[5]⟩⟩,[(1798,.vote 7 8),(8488,.wait 6 7 6),(44749,.nested 7 8),(44965,.late 5 9)],0x1000000254d85bfa100000025808ded0100000021ba2a4bc10000001b73a2ef010000001543e2ed410000000ee694358100000010076a3e410000000ab3bad981000000022bf6c601000000000c5c1001000000250fb96fa100000021828c03c10000001b4232af010000001518a0b5410000000ec18005810000000fe88416410000000a9b02b98100000002133ea601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,5],⟨[0,1,2],[3]⟩⟩,[(8661,.wait 6 7 6),(45032,.nested 7 8),(46307,.late 3 9)],0x100000026f3f8458100000026b05b9f61000000230935ba810000001c9a43138100000016428ea1e10000000fbc5dc58100000010ae6b8a010000000b3743f20100000002affc0cc10000000048f4c201000000254393d56100000021c0e851810000001b76700b81000000154335fae10000000ee17f7f810000000ff807a5010000000aa55a6e01000000021e1288c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,7],⟨[0,1,2],[3,5]⟩⟩,[(7840,.wait 6 7 6),(44885,.nested 7 8),(47275,.late 3 9)],0x100000027ddbe2d0100000025071047e100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,15],⟨[0,1,2],[3,5]⟩⟩,[(9126,.wait 6 7 6),(43235,.nested 7 8),(47639,.late 3 9)],0x100000027c772e66100000024eb2ca4c100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,31],⟨[0,1,2],[3,5]⟩⟩,[(5763,.vote 6 7),(60883,.vote 7 8),(3521,.wait 6 7 6),(5898,.nested 7 8),(23935,.late 3 9)],0x1000000176e7489c100000015fe8ae92100000014c1ab5cc10000001214e22fc10000000f9bbb8a210000000d327acdf10000000b5eca5a8100000008ec8e310100000005c0d40981000000040815de010000000303553a41000000029523ffc1000000014a93af8100000000dc62750100000000dc5f15c1000000000000000,0xc0000200000,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,3],⟨[0,1,2],[5]⟩⟩,[(1891,.vote 8 9),(9397,.gap 6 8),(24848,.nested 7 8),(31766,.nested 8 9),(32098,.late 5 10)],0x10000001db718dac10000001dde11cc810000001b2af24f0100000016b16840810000001237de32010000000e9d9e01010000000c565ad181000000099b647e01000000045653c641000000015e8fa7010000000b5da90c010000000717430801000000023fb1ee010000000012ff48010000001d4e9ccec10000001acbf5e701000000165beb7c8100000011ebe112010000000e5b2085010000000c13dd5581000000096266a6010000000426d5924100000001389117010000000b24ab340100000006f14478010000000219b35e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,5],⟨[0,1,2],[3]⟩⟩,[(8789,.gap 6 8),(25574,.nested 7 8),(32345,.nested 8 9),(33293,.late 3 10)],0x10000001f55b9b4e10000001f24aaba810000001c848df4a100000017e4af46e10000001344d099210000000f5bdd4fe10000000d6be192410000000a7e62d80100000004ae492b6100000001c7b7d1810000000bb5c051010000000791af5d010000000263668e0100000000363eb8010000001dfa51c6810000001b75545ca100000016f0950ae1000000126bd5b9210000000e9e01cbe10000000cae060e4100000009dba6b0010000000426ac5f61000000015b3a61810000000b13042901000000072531ed0100000001f6e91e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,7],⟨[0,1,2],[3,5]⟩⟩,[(6835,.gap 6 8),(27582,.nested 7 8),(31928,.nested 8 9),(33655,.late 3 10)],0x10000001f50d459810000001d4b81f3e10000001c7251ae8100000017cb132f810000001323d4b0810000000f41de58010000000e70501a810000000b51e6cb010000000468d10d0100000001fff392010000000beb7b3301000000087a753501000000024cbdc6010000000062d1da010000001a84386c81000000160e62da8100000011988d48810000000de7ffdd010000000d16719f810000000a29713d010000000371c46c01000000013a4fde010000000ac305a50100000007b4d1810100000001871a1201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,15],⟨[0,1,2],[3,5]⟩⟩,[(6846,.gap 6 8),(27630,.nested 7 8),(31959,.nested 8 9),(33565,.late 3 10)],0x10000001e4c0d02e10000001c481cc5010000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,31],⟨[0,1,2],[3,5]⟩⟩,[(9452,.vote 7 8),(13300,.vote 7 9),(3914,.vote 8 9),(10329,.nested 7 8),(18592,.nested 8 9),(12911,.late 3 7),(31502,.late 3 10)],0x10000002a5c41882100000027b191c6410000002565970121000000206eec7a210000001bfd3ceb21000000173a49254100000013c3c228210000001003609ce10000000da45d690100000007ded51e810000000e6dbdd6e100000008a8384b810000000736dca18100000002e2b75401000000119a8a51010000000e6de275e10000000af75b78c100000008a85597810000000736eef10100000002e2c5fa010000000736f384e100000002e2c9a38100000002e2c5fa01000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,63],⟨[0,1,2],[3,5]⟩⟩,[(15366,.vote 7 8),(15662,.vote 8 9),(8674,.both 6 7),(13879,.nested 7 8),(18553,.nested 8 9),(27865,.late 3 10)],0x10000001c7f9e90810000001ad34c2821000000196265358100000016452bda81000000133a2ff92100000011b12321810000000da7e9e6210000000c7d110ec10000000a682b62f1000000063e866981000000095dc0588100000005341ceab100000005340f2f110000000214d640010000000a68354181000000063e8e4ec1000000053413c2f10000000214d9e98100000005341479c10000000214da7bc10000000214cf7f41000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,95],⟨[0,1,2],[3,5]⟩⟩,[(10872,.vote 6 7),(39802,.vote 7 8),(29967,.vote 8 9),(1306,.nested 7 8),(2738,.both 8 9),(15315,.late 3 10)],0x100000013555f59c10000001269f5eda1000000119f34f0c10000000fe90a87c10000000e32e01ec10000000d21b421b10000000b56ad6cc100000009a9da5f41000000076a5de6e10000000613cf0bc10000000526c7fb210000000396007141000000043d400ba100000002db2d4b4100000001578ee5610000000118527d81000000005d747541000000005d699301000000000000000,0xc80000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,127],⟨[0,1,2],[3,5]⟩⟩,[(9773,.vote 6 7),(41377,.vote 7 8),(30501,.vote 8 9),(802,.nested 7 8),(1681,.both 8 9),(15866,.late 3 10)],0x10000001428373a7100000013345596b10000001262492c71000000109c5b1e710000000ed66d10710000000da34acff10000000bfd7248010000000a44529921000000082a14fd71000000069ed9bee1000000055473b55100000003a57811a100000004c50b0fd10000000332bdf3a100000000ac18be4100000000395dd7a100000000395d0f01000000000000000,0x19000000000000000000,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,3],⟨[0,1,2],[5]⟩⟩,[(1803,.vote 8 10),(26155,.wait 6 7 6),(6673,.wait 8 9 8),(32377,.nested 9 10),(32992,.late 5 11)],0x1000000202843d2c100000020543d29410000001d8be8980100000018f46be94100000014a320052100000012a166cac10000000ae7c51261000000094e7dc28100000015fef43d510000000b3ad1af010000000e11d3580100000005d44d6b4100000011c7a4bef100000007d45521810000000a11d998c100000001e80775c100000006ab5d0b41000000002330ca010000001f4386b1c10000001cb8c3dc010000001832df924100000013f32c13210000001214a3a2c10000000a5b01ea6100000008d352ff810000001583c97a510000000ad13f51010000000d96a89501000000057c537241000000116faac5f1000000078df38d8100000009a8473ac100000001a1a5e1c10000000664fb7741000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,5],⟨[0,1,2],[3]⟩⟩,[(28826,.wait 6 7 6),(5962,.wait 8 9 8),(32266,.nested 9 10),(32946,.late 3 11)],0x10000001f068831010000001ed9ad5f410000001c3eb94a8100000017a958c5010000001361540c41000000122dc32dc1000000099bdb67c1000000084f32c70100000016969e09610000000b0db8c2010000000de63453010000000575e1aa8100000012cad651a100000007fc83ff010000000a6b2e188100000001c2f7c9810000000759f955810000000026e8f0010000001ddcc347410000001b5543aa8100000016d3579d01000000129ec75c410000001185932101000000090037a7c100000007c7037f01000000160e6ec1610000000a98fdf2010000000d5e050b0100000005149b528100000012698ff9a100000007aeb21f0100000009f6734881000000017525e981000000070c277581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,7],⟨[0,1,2],[3,5]⟩⟩,[(31001,.wait 6 7 6),(4981,.wait 8 9 8),(31428,.nested 9 10),(32590,.late 3 11)],0x10000001d9c65df410000001ba77250010000001ad8c7f8410000001653954b41000000122194ab21000000113b6e1d410000000870cb3761000000076fe8a6c100000017030e47910000000ae1dc35810000000dcc7115c10000000538ab800100000013b53119b1000000082fdef8010000000acb40854100000001bcbad8c100000008194347c100000000427d7c010000001949d7104100000014e5e3214100000010d5213f210000001010396f410000000766d5476100000006873174c1000000161a5715910000000a1a63c1810000000ce3b9e3c1000000049271ca01000000130ef763b100000007aae400010000000a03c811410000000137bfe0c10000000794484fc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,15],⟨[0,1,2],[3,5]⟩⟩,[(31094,.wait 6 7 6),(5008,.wait 8 9 8),(31385,.nested 9 10),(32512,.late 3 11)],0x10000001c8f4c25410000001a9b8b854100000018ed1f2541000000162b6dcc0100000011fc371681000000111b7b5bc1000000085001e6810000000754650fc10000001701c565810000000ada9c79810000000db50efa410000000527692a4100000013b1af658100000008273eb7810000000ace71bc8100000001ba6a1001000000081b13fa8100000000407cca0100000014c8bf750100000010b9c724810000000ff949cec1000000074e0ebe810000000672b04cc1000000162010a2810000000a19261b810000000cd35a374100000004863131410000001310776c8100000007a64523810000000a0cfb5e810000000139707c01000000079a1a6681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,31],⟨[0,1,2],[3,5]⟩⟩,[(2248,.height 6),(14126,.both 6 7),(24400,.nested 9 10),(17413,.late 3 9),(41813,.late 3 11)],0x10000003a96c99391000000370867cbd100000033b8008d910000002cd937879100000026c6a8b0f100000020994546610000001bc994586100000016de67d1e1000000205d0fedd100000015e6f9be0100000016de5a49d10000000eec723ee100000015e6e981210000000d63013b810000001183a55a2100000009baf31b0100000009bae592f100000003e4613e010000001bc9841b8100000016de5a49d10000001295652c810000000eec723ee100000015e6e981210000000d63013b810000000eec620201000000074cf316c10000000d62f3b37100000006d139580100000009bae592f100000003e4613e0100000003e4566ac1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,63],⟨[0,1,2],[3,5]⟩⟩,[(5260,.vote 9 10),(15610,.both 6 7),(7231,.successor 7),(19191,.nested 9 10),(16758,.late 3 9),(35949,.late 3 11)],0x100000034fb38fe9100000031d10bdc710000002f1743659100000029334dcc9100000023702b88b10000001fba73a4e10000001909aaaec1000000165d48ab210000001b19f23d5100000011bcc3e9c1000000165d3c7df10000000da93e6be100000011bcb54d210000000a3ef7cc2100000010dafeb561000000095d404a01000000095d341cd100000003bee684010000001499c451f10000000c7c43a3e100000010daf93721000000095d3bb6210000000c7c350741000000059e4a8a01000000095d2f88f100000003bee2da81000000095d341cd100000003bee6840100000003bedcc641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,95],⟨[0,1,2],[3,5]⟩⟩,[(38985,.vote 6 7),(28213,.vote 9 10),(10934,.late 3 9),(10934,.late 3 10),(10934,.late 3 11)],0x10000002307a0e401000000210f6b19410000001f5d27de010000001bb2aed801000000180835d201000000142999a1010000001324e9ca010000000f7a70c4010000000d711116010000000c383e14010000000ea9e4180100000009c6981001000000088dc50e010000000754f20c0100000008257eb801000000061c1f0a0100000003aa7906010000000271a604010000000a9724bc0100000008257eb801000000061c1f0a0100000003aa7906010000000271a604010000000271a60401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,127],⟨[0,1,2],[3,5]⟩⟩,[(38120,.vote 6 7),(27872,.vote 9 10),(11336,.late 3 9),(11336,.late 3 10),(11336,.late 3 11)],0x10000002451553001000000224695b70100000020845b28010000001cb761200100000018ea67180100000014e75f2c0100000013d919b801000000100c1fb0010000000def94c8010000000cab4170010000000f33e820010000000a229ac00100000008de4768010000000799f4100100000008722ba0010000000655a0b80100000003ccfa08010000000288a6b00100000008722ba0010000000655a0b80100000003ccfa08010000000288a6b0010000000288a6b001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,191],⟨[0,1,2],[3,5]⟩⟩,[(2596,.vote 6 7),(25772,.both 6 7),(23877,.late 3 9),(23877,.late 3 10),(23877,.late 3 11)],0x10000004262e814410000003e15d7e5a10000003a6186f741000000326025da410000002a94f6950100000023bf9028a10000001cede4a34100000018040d220100000026d73586a1000000180423570100000018dcdf9b810000000d5796c08100000019495f0d410000000d57a1db0100000019495f0d410000000d57a1db010000000e66a8f2e1000000055640be0100000019495f0d410000000d57a1db010000000e66a8f2e1000000055640be010000000e66a8f2e1000000055640be01000000062f133781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,255],⟨[0,1,2],[3,5]⟩⟩,[(32069,.vote 6 7),(17973,.both 6 7),(16652,.late 3 9),(16652,.late 3 10),(16652,.late 3 11)],0x10000002e4c6b64b10000002b4c879b3100000028b72ab8b10000002321ea0cb10000001db274c8c100000018ee66e4f1000000142d018d3100000010bfc278410000001ad76a558100000010bfc204010000001156efde61000000094e16ae21000000117021a5d1000000094e167401000000117021a5d1000000094e16740100000009e543da2100000003b8d5c801000000094e16740100000003b8d5c80100000003b8d5c801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,319],⟨[0,1,2],[3,5]⟩⟩,[(789,.height 6),(23968,.both 6 7),(11103,.successor 7),(37622,.late 3 10),(26518,.late 3 11)],0x10000004137370f010000003d5d4c668100000039f594dc0100000032b3f2a9010000002ba4b728010000002880d8ba010000001cbca55e0100000019af6059010000002099aa230100000013c1fe31010000002099b6e18100000013c1fd0f010000001aac50e8010000000ed180798100000013c1f6750100000008e40ee6010000000ed17a078100000005ed5f440100000013c20b4c0100000008e41fb7010000000ed18c570100000005ed6dea0100000005ed68c201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,383],⟨[0,1,2],[3,5]⟩⟩,[(10901,.vote 6 7),(34042,.vote 7 8),(27529,.late 3 10),(27529,.late 3 11)],0x10000003b08a3730100000037ba52fe4100000034e16a9d010000002eba31c7010000002892f8f101000000226bc01b0100000021d7b899010000001bb07fc301000000189ce358010000001482bd74010000001bb07fc3010000001482bd74010000001482bd74010000000f620e17010000000c4e71ac01000000093ad54101000000093ad54101000000062738d601000000093ad54101000000062738d601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,447],⟨[0,1,2],[3,5]⟩⟩,[(31372,.wait 6 7 6),(34314,.late 3 10),(34314,.late 3 11)],0x1000000442c800a81000000400d98d7010000003c81098e8100000034d59312810000002d7e4d85010000002954666d010000001d7efeb00100000019551798010000002a2f185d410000001990e0480100000023d44ebf0100000013d4ffea010000002283a46b81000000132ca836010000001990ef85810000000b8131ba01000000132cb4e94100000007ab767c01000000132cb4e94100000007ab767c0100000007ab80a501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,511],⟨[0,1,2],[3,5]⟩⟩,[(28816,.both 6 7),(35592,.late 3 10),(35592,.late 3 11)],0x1000000485ae6dc010000004414b5a60100000040664fac010000003871b87c0100000030b9b9d1010000002cb35ae00100000020575a67010000001bd7ca6c010000002a741490810000001a84a2a0010000002585de9a0100000015e064d2010000002295b3710100000013e379f801000000188dc064810000000beee2c80100000012d8f1320100000007f497300100000007f4973001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,703],⟨[0,1,2],[3,5]⟩⟩,[(11030,.height 6),(16426,.both 6 7),(7609,.successor 7),(28663,.late 3 9),(36272,.late 3 11)],0x100000046de1c956100000042f7f98dc10000003e60bc4e6100000035e35c07610000002d88865c81000000274a476d710000001ee9ac63610000001a7a0e738100000024165293d1000000167d4b30010000001a7a1301c10000000da9e03741000000167d5205610000000a75dc3a010000001f619b83610000001224835c810000001224890e51000000081b80200100000010044c1ad100000006681c2a01000000066820b841000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,767],⟨[0,1,2],[3,5]⟩⟩,[(23700,.wait 8 9 8),(13338,.late 3 9),(62962,.late 3 11)],0x10000004ce1ec3781000000484d173f01000000445af653810000003bd4006f81000000334d0a8b810000002b05aed5010000002e07b9bd8100000025c05e0701000000271366050100000020c8a2808100000019788eb20100000014333de401000000158645e2010000000fcff26a0100000026f6c7cc810000001c8f9021c1000000151c1262010000000e12b6ec0100000008c6892f01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,959],⟨[0,1,2],[3,5]⟩⟩,[(37118,.height 6),(8328,.wait 6 7 6),(54554,.late 3 11)],0x100000054caba9b010000005184296b410000004a8bf8d301000000404d370b010000003624ceb20100000030fa455c01000000217a9844010000001c500eee010000002ee9f45601000000186335b8010000002b30e3f6010000001686ad880100000025daa6e101000000124a684a0100000025daa6e101000000124a684a010000001c286e45810000000c319adc010000000a5523c201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191,1023],⟨[0,1,2],[3,5]⟩⟩,[(1455,.height 6),(49272,.late 3 11),(49272,.late 5 11)],0x10000006c4faf16010000006c4faf1601000000641810be0100000058eb1231010000004dbe13a40100000042a5e57581000000421432e0010000003710d51001000000378db747010000002c0d774001000000378db747010000002c0d7740010000002c75891881000000210a1970010000002c75891881000000210a197001000000215d5aea010000001606bba001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,3],⟨[0,1,2],[5]⟩⟩,[(1942,.vote 8 10),(8239,.wait 8 9 8),(44513,.nested 9 10),(45306,.late 5 11)],0x10000003255bc278100000032916271c10000002ebf8d20810000002870f455c100000022225b8b010000001bf13dcdc10000001bc5053981000000158c88b8e1000000158c88b8e10000000f27d3a40100000015b8e26d01000000105601df41000000105601df410000000af3215181000000025e697a41000000002d60360100000031457ae3810000002dc5fbf781000000278e1347c100000021562a98010000001b3bbcf5c10000001b0f84618100000014edb7fbe100000014edb7fbe10000000e9fb302010000001530c1cb010000000fe49158410000000fe49158410000000a9860e5810000000203a90e41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,5],⟨[0,1,2],[3]⟩⟩,[(7031,.wait 8 9 8),(46040,.nested 9 10),(46929,.late 3 11)],0x100000033fd207f4100000033be5fa5e10000003007c7fe41000000297fd3f94100000022f7dff4410000001c891470c10000001c6357ae8100000015ee420aa100000015ee420aa10000000f536fa481000000172e0c3601000000116f40c601000000116f40c6010000000bb0755601000000021dcad8410000000032de7601000000328d28e1e10000002ef000754100000028817bab410000002212f6e1410000001bbd9a98c10000001b97ddd681000000153c376da1000000153c376da10000000ebad44281000000169570d40100000010f0149f0100000010f0149f010000000b4ab86a0100000001b80dec41000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,7],⟨[0,1,2],[3,5]⟩⟩,[(6326,.wait 8 9 8),(45865,.nested 9 10),(47809,.late 3 11)],0x10000003506992d010000003227b5f5a100000030f6d2ecc10000002a56f2070100000023b71121410000001d2dd2f2810000001d0bdee001000000167cf80381000000167cf803810000000fcc1d1481000000181acc1f01000000122fe83b41000000122fe83b410000000c45045781000000026a673681000000006f3c90010000002e9305d4c1000000282ac3370100000021c28099410000001b70e0b2810000001b4eeca00100000014f7a40b8100000014f7a40b810000000e7e67648100000016cd166f010000001119d0d3410000001119d0d3410000000b668b3781000000018bee1681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,15],⟨[0,1,2],[3,5]⟩⟩,[(6367,.wait 8 9 8),(45870,.nested 9 10),(47763,.late 3 11)],0x100000033b13835c100000030d30a01a10000002e5ab58cc10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,31],⟨[0,1,2],[3,5]⟩⟩,[(7655,.wait 8 9 8),(44973,.nested 9 10),(47372,.late 3 11)],0x10000003289b68e410000002fb18af5c10000002d3e63aa4100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,63],⟨[0,1,2],[3,5]⟩⟩,[(9082,.wait 8 9 8),(43280,.nested 9 10),(47638,.late 3 11)],0x10000003210340be10000002f33f1b9a10000002cbd44e9e1000000276a55c7e1000000221766a5e10000001e81b6d4e10000001be5d7db6100000017e0d8362100000017e0d83621000000113ff99761000000170c006401000000118757c401000000118757c4010000000c02af240100000003fe3c59e100000000f95de4010000001ac92ab08100000014a4fb03c100000014a4fb03c10000000e80cb5701000000141fe6b8010000000f17ed0a010000000f17ed0a010000000a0ff35c0100000002386bfd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,95],⟨[0,1,2],[3,5]⟩⟩,[(24742,.vote 9 10),(20075,.nested 9 10),(10016,.late 3 9),(37629,.late 3 11),(7539,.slope 8 9)],0x100000030f736e4810000002e1ad906a10000002ba4147d810000002650f2168100000020fdcfaf810000001b40b007310000001d239ddd810000001740e50a410000001621b831c1000000115e2c370100000012375b46610000000fb1db2ac10000000e92ae52410000000bc563008100000009cf30fd8100000003ec72ac010000000f6808da010000000b7b895cc1000000078f09df8100000005e2bc7cc100000003ec7da88100000003ec815201000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,127],⟨[0,1,2],[3,5]⟩⟩,[(33370,.vote 9 10),(1781,.wait 8 9 8),(17957,.nested 9 10),(8271,.late 3 9),(33399,.late 3 11),(5223,.slope 8 9)],0x10000002afff89b51000000287f72b7110000002657c8695100000021af9837510000001d0768055100000018256d67d100000019061275c100000014e31a14e100000013b76980210000000fcc6f82510000001000ec8fa10000000dce6a2e410000000ccd89aec10000000a5acf2d8100000008a0fffcf10000000373992c010000000a884e90e1000000072b709451000000052d6b404100000003739cd58100000003739a04c1000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,191],⟨[0,1,2],[3,5]⟩⟩,[(15892,.vote 6 7),(15839,.vote 9 10),(18063,.both 6 7),(16735,.late 3 9),(16735,.late 3 10),(16735,.late 3 11)],0x10000003066420d110000002d628a6f310000002ac9e1a611000000252d813f110000001fb71cb3410000001aecfbb9e100000016257c5d9100000012b3e12ec10000001cbf2a527100000012b3ec0201000000134bd605210000000b38bb6461000000134be0d8610000000b38c0ce010000000959f6010100000003bd959a0100000011866984710000000959f6010100000009f1ead76100000003bd959a0100000003bd959a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,255],⟨[0,1,2],[3,5]⟩⟩,[(49396,.vote 6 7),(16808,.vote 9 10),(5141,.wait 8 9 8),(9387,.nested 9 10),(18783,.late 3 11),(485,.slope 8 9)],0x10000001554808ec10000001433c85a21000000133b1dc1c10000001121baf4c10000000f085827c10000000ce43a42b10000000c31bb76c10000000a262497210000000a2624972100000008872c611100000009b6e88f4100000006c60f114100000006c60f11410000000590c66e810000000454f2da710000000219a4b8010000000347109511000000015d7cfe81000000015d83f6c1000000000000000,0x810000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,319],⟨[0,1,2],[3,5]⟩⟩,[(17212,.vote 7 8),(13220,.vote 9 10),(34784,.late 3 10),(34784,.late 3 11)],0x100000049dc62e00100000045af08b801000000421607a0010000003a4fac600100000032895120010000002ac2f5e0010000002ac2f5e00100000022fc9aa00100000022fc9aa0010000001b363f600100000023653b4b010000001cdef9d8010000001cdef9d80100000015a73b62010000000ba988e00100000007c65b40010000000f8cb680010000000ba988e0010000000ba988e00100000007c65b4001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,383],⟨[0,1,2],[3,5]⟩⟩,[(28234,.vote 7 8),(35883,.late 3 10),(35883,.late 3 11)],0x10000004c31cbe30100000047e2a878c1000000442c8e01010000003c27501f010000003422123d010000002c1cd45b010000002c1cd45b010000002417967901000000234a437c010000001abc239c01000000234a437c010000001abc239c010000001c12589701000000140d1ab5010000000c07dcd30100000008053de2010000000c07dcd30100000008053de201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,447],⟨[0,1,2],[3,5]⟩⟩,[(16100,.vote 9 10),(14593,.both 6 7),(34654,.late 3 10),(34654,.late 3 11)],0x100000048e5ab576100000044bc504ce10000004126c063610000003967d56f6100000031c79a55310000002b337b7f1100000025d4351ed10000001fd57c57a1000000265b85a3a10000001b1c365601000000269889cea10000001ac98145a10000002180c4189100000016103b44010000000b9e606e0100000007beeaf4010000000f1ec4c7a100000007beeaf401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,511],⟨[0,1,2],[3,5]⟩⟩,[(34611,.vote 7 8),(32695,.late 3 10),(32695,.late 3 11)],0x1000000456cd14f01000000417fafd3c10000003e1dfea50100000036cf2bfb010000002f80595101000000283186a701000000283186a70100000020e2b3fd0100000020279eec01000000185c138c0100000020e2b3fd010000001993e153010000001993e1530100000012450ea9010000000af63bff01000000074ed2aa01000000074ed2aa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,767],⟨[0,1,2],[3,5]⟩⟩,[(56258,.vote 8 9),(81,.wait 8 9 8),(43661,.late 3 11)],0x100000035a39c76e100000033047bdf0100000030c275bfe10000002be14f08e100000027002851e1000000221f3940c1000000222152dde10000001d4063ccc10000001d4063ccc100000018618e58c1000000185c7c8701000000137da71301000000137da713010000000e9ed19f0100000009cc71118100000009c24d6e01000000000511d1c1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(787,.height 6),(49607,.late 3 11),(49607,.late 5 11)],0x10000006c761cf5410000006c761cf54100000064439635e100000059168902e10000004de97bcfe100000042c7f231e10000004287363c010000003770ad320100000037a536e7010000002c5a24280100000037a8f798810000002c5a2428010000002c872c7a0100000021439b1e0100000021439b1e01000000162d121401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,319],⟨[0,1,2],[3,5]⟩⟩,[(17607,.nested 7 8),(8803,.successor 8),(28932,.late 3 7),(6923,.late 3 8),(37735,.late 3 10)],0x1000000416b2b64010000003cfffe6dc10000003931be220100000030f850e00100000028bee39e0100000023911a11210000001912233681000000158e40bac1000000158e46390100000009b3323e010000001d19bd2dc1000000102abce821000000102ac17c010000000677809801000000102abce82100000006777cee810000000677809801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,383],⟨[0,1,2],[3,5]⟩⟩,[(17175,.nested 7 8),(8587,.successor 8),(22091,.late 3 8),(52147,.late 3 10)],0x100000046b14b1ac1000000423c2839810000003e6553c0c100000036195c66c10000002dcd650cc100000026f1f32101000000274fc476810000002074528ac10000001378f990810000000e9aba4201000000207463a1c100000018574a44210000000e9ac8e80100000009bc85f00100000009bc824681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,447],⟨[0,1,2],[3,5]⟩⟩,[(17379,.gap 6 8),(23931,.late 3 7),(58690,.late 3 10)],0x1000000482a70c9810000004334724fa10000003eeea2828100000035b2d43b810000002c7705f48100000027d91b278100000019ff69668100000015617e9981000000215e517f010000000fcaf8000100000025e67de40100000013ad6732010000001bf08eb0010000000d1e44cc01000000093bc6f401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,511],⟨[0,1,2],[3,5]⟩⟩,[(20912,.vote 7 8),(9365,.nested 7 8),(34861,.late 3 10),(34861,.late 5 10)],0x100000048080acf2100000048080acf21000000425523b5010000003a8a60870100000032bf9d59010000002b403579410000002adbbbbba10000002353f461610000001c8d36728100000015486aec010000002270588ee100000019fe1fcf810000001760498a010000000f95865c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,95],⟨[0,1,2],[3,5]⟩⟩,[(65271,.vote 5 6),(24956,.late 3 9),(9772,.slope 7 8)],0x100000013093cd4010000001189a18181000000103f3da0010000000d753e6c010000000aab3f3801000000051740d0010000000364d5e001000000024d419c01000000051740d0010000000364d5e0010000000346bccc01000000022f288801000000000000000,0x2400000000,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,3],⟨[0,1,2],[5]⟩⟩,[(377,.vote 7 9),(11552,.gap 7 8),(43789,.nested 8 9),(44282,.late 5 10)],0x10000002b599b9a810000002b8fdfc2c100000027d628c28100000021aa09a6c10000001b7dea8b010000001551cb6f410000001551cb6f410000000f25ac53810000000ec10ee14100000009df71258100000002cd6e1c01000000001c35ae010000002abe745d8100000027491c5c81000000212b1817c10000001b0d13d30100000014ef0f8e4100000014ef0f8e410000000ed10b49810000000e7a88ae4100000009a705c981000000029502c001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,5],⟨[0,1,2],[3]⟩⟩,[(8394,.wait 7 8 7),(45083,.nested 8 9),(46523,.late 3 10)],0x10000002d8579cbe10000002d3f45f1410000002994e69b21000000231f6889e10000001ca9ea78a1000000165636918100000016292904010000000fca31b98100000010e26979c10000000b5d12e68100000002b2280981000000005265c0010000002b7a16514100000027f8e9db2100000021ac9ea9e10000001b605378a10000001535d271810000001508c4e4010000000ed300798100000010146b19c10000000ab8476681000000020d5c8981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,7],⟨[0,1,2],[3,5]⟩⟩,[(7660,.wait 7 8 7),(44905,.nested 8 9),(47435,.late 3 10)],0x10000002e819aad810000002ba8772c610000002a75a9df4100000023e75a0b810000001d590a37c100000016e99027c100000016c07322c10000001046b1d18100000011aa3d7b410000000bf7152b810000000300f525010000000090c48c0100000027a1d32341000000215be595810000001b15f807c100000014eee03dc100000014c5c338c10000000e94642d810000001040521d410000000ad58c138100000001df6c0d01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,15],⟨[0,1,2],[3,5]⟩⟩,[(8158,.gap 7 8),(44745,.nested 8 9),(47097,.late 3 10)],0x10000002cb8537c0100000029e46207a10000002774dec10100000023717490c10000001cedf54b01000000166a760541000000166a7605410000000fe6f6bf810000001154de03410000000bbac5b78100000002dff8340100000000869520010000002113d580c10000001ad3a0cb0100000014936c154100000014936c15410000000e53375f8100000010046933410000000aad9b778100000001d2cdf401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,31],⟨[0,1,2],[3,5]⟩⟩,[(9505,.gap 7 8),(43088,.nested 8 9),(47408,.late 3 10)],0x10000002c8fe2b38100000029b7297181000000274388238100000021f72d93810000001ddf037f81000000175e787381000000175e78738100000010dded67810000001149004b010000000bd865f20100000003dcd74f8100000000f73140010000001a33ab1601000000142eb8aa01000000142eb8aa010000000e29c63e010000000edf052b0100000009ea037201000000021fe16601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,63],⟨[0,1,2],[3,5]⟩⟩,[(22653,.vote 7 8),(26033,.vote 8 9),(234,.successor 6),(6368,.both 7 8),(14181,.nested 8 9),(4756,.late 3 8),(25774,.late 3 10)],0x10000001f56659d010000001d811c46410000001beced3701000000188374d1010000001520ae49010000001223564ac1000000126e91ad410000000f8c0181010000000a5d5d374100000007c607b981000000067a52e88100000002975b56010000000911969dc100000007c5ef7f0100000003e2f8e0410000000297510d8100000002974d6401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,95],⟨[0,1,2],[3,5]⟩⟩,[(28472,.vote 5 6),(1959,.vote 8 9),(17392,.nested 5 6),(17392,.late 3 8),(17392,.late 3 9),(17392,.late 3 10)],0x10000002b936dcb8100000028716a2d8100000025bea95b810000001fe9e4eb810000001a91862f8100000011d25f87810000001cb73afa6100000011d25f87810000000a0c0447810000000a0c04478100000009b7f2100100000003e32da001000000127718b80100000009b7f2100100000003e32da00100000003e32da001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,127],⟨[0,1,2],[3,5]⟩⟩,[(40551,.vote 5 6),(7666,.vote 8 9),(12946,.nested 5 6),(12946,.late 3 8),(12946,.late 3 9),(12946,.late 3 10)],0x1000000217a1f6a810000001f25219c410000001d22f5688100000018cbcb668100000014d13a3a010000000e4e7b370100000016439d90010000000e4e7b37010000000884eddf010000000884eddf01000000073bf0ae0100000002e4c6ac01000000073bf0ae0100000002e4c6ac0100000002e4c6ac01000000000000000,0x800000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,3],⟨[0,1,2],[5]⟩⟩,[(14697,.nested 8 10),(34985,.nested 9 10),(50318,.late 5 11)],0x1000000349315628100000034d1d4bec10000003095932a4100000029929caac1000000228fa62b410000001b8cafabc10000001f848c188100000018819599010000001489b92c4100000011b4e5c0c10000000f0476bd410000000a0f1b4b810000000683cc2d410000000463feeb81000000002464680100000033b8baf2810000002fcd6aee4100000028dca6a2c100000021ebe257410000001afb1e0bc10000001f052cac810000001814686101000000140a59c0410000001159eabcc10000000ea97bb94100000009c6527b810000000628d12941000000041b361b81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,5],⟨[0,1,2],[3]⟩⟩,[(12111,.nested 8 10),(37069,.nested 9 10),(50820,.late 3 11)],0x1000000349e9711c10000003450f1ee410000003050618ac10000002942a579c10000002234e968c10000001b272d57c100000020377ea4810000001929c2938100000014197146c10000001217a376810000001073ad16410000000b1710898100000005fdf924c1000000041dede881000000005dd77001000000321de54e410000002e4c40a2c1000000276d7049c1000000208e9ff0c100000019afcf97c10000001edd806c8100000017feb0138100000012d0ff3ec1000000111fdfba810000000f89127e410000000a5b61a98100000005135e8cc100000003623f0881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,7],⟨[0,1,2],[3,5]⟩⟩,[(11000,.nested 8 10),(37613,.nested 9 10),(51388,.late 3 11)],0x100000035273b89c1000000321154bf4100000030c4b7a58100000029aac9a1c10000002290db9e010000001b76ed9a4100000020b812e701000000199e24e341000000145cff9681000000128436df810000001150676f410000000bbfdd6d810000000629238f0100000004505ad801000000009ec96a010000002d5b63de810000002690da8fc10000001fc651410100000018fbc7f2410000001e3ced3f01000000177263f04100000012313ea38100000010a7daa1810000000fc36fe6410000000a824a9981000000049c2c06010000000312c80401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,15],⟨[0,1,2],[3,5]⟩⟩,[(10971,.nested 8 10),(37701,.nested 9 10),(51329,.late 3 11)],0x100000033ad67e7c100000030986948610000002df0df14c100000029907759c10000002277cd6ec10000001b5f2383c100000020a36e7a81000000198ac48f8100000014467998c100000012721aa4810000001148f723410000000bb8a7b981000000061525c2c10000000440c6ce81000000009808e60100000026984adbc10000001fcba563c100000018feffebc10000001e434ae2810000001776a56a8100000012325a73c100000010a9fff2810000000fcce0e4410000000a8895ed8100000004990f83c10000000310b50281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,31],⟨[0,1,2],[3,5]⟩⟩,[(13742,.gap 8 9),(41046,.nested 9 10),(45212,.late 3 11)],0x10000002dbede2d810000002b07e64f0100000028b157998100000023a3d105810000001fbbdfea010000001988c3dd810000001cfe83930100000016cb6786810000001355a7d10100000010a9bfdc410000000eec394b810000000a4246a90100000006ef6fb80100000004ef159c0100000000ee6164010000001b8b29a80100000015cf3e4d8100000019bc2eb5010000001400435a81000000101352f3010000000e55cc62410000000c9845d181000000086583e101000000049b7c3e01000000031252d401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,63],⟨[0,1,2],[3,5]⟩⟩,[(46328,.vote 8 9),(208,.gap 8 9),(25473,.nested 9 10),(27992,.late 3 11)],0x100000022fabf7761000000214c794e610000001fd9e3ef610000001cb908676100000019982cdf6100000017889d0681000000161c381d0100000013b18f09c100000013b78279c10000000fe0747d010000000c03731041000000083258838100000000ade49a0100000000a7f12a010000000090236a0100000015480f5e8100000011b91316c100000011bf0686c10000000e300a3f010000000a9b1a8741000000071211af810000000011da5001000000000be6e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,95],⟨[0,1,2],[3,5]⟩⟩,[(6427,.vote 8 9),(39872,.vote 9 10),(17901,.late 3 9),(17901,.late 3 10),(17901,.late 3 11)],0x1000000384eb393010000003515371f61000000324e3f0e010000002c4dca8901000000264d560401000000206b86f481000000200f9694010000001a0f220f010000001ac702d0010000001515558781000000100136b8010000000c00e90a010000000e010fe1010000000a00c2330100000004004dae0100000012015d8f010000000e010fe1010000000b14935481000000060074850100000004004dae0100000004004dae01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,127],⟨[0,1,2],[3,5]⟩⟩,[(20013,.vote 8 9),(26442,.vote 9 10),(17848,.late 3 9),(17848,.late 3 10),(17848,.late 3 11)],0x100000039d86d080100000036a162410100000033dc8510010000002de09d180100000027e4b5200100000021e8cd2801000000217c87df010000001b809fe7010000001dbd337e01000000174d37f2810000000ff51540010000000bf7cff0010000000df672980100000009f92d480100000003fd4550010000000df67298010000000bf7cff00100000005fbe7f80100000003fd45500100000003fd455001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,191],⟨[0,1,2],[3,5]⟩⟩,[(26714,.vote 8 9),(14225,.vote 9 10),(19687,.late 3 9),(19687,.late 3 10),(19687,.late 3 11)],0x10000003fce3cf1010000003c4264722100000039347d4201000000329abd93010000002c00fde40100000025673e350100000025673e35010000001ecd7e860100000020a36fb3010000001a66febc010000001199ff28010000000d337f5e010000000eaaff4c010000000b003f790100000004667fca010000001199ff28010000000d337f5e0100000004667fca010000000699bfaf0100000004667fca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,255],⟨[0,1,2],[3,5]⟩⟩,[(28404,.vote 8 9),(16159,.vote 9 10),(18479,.late 3 9),(18479,.late 3 10),(18479,.late 3 11)],0x10000003be3f6e901000000388fd3112100000035b1e632010000002f7fd57b01000000294dc4c401000000231bb40d01000000231bb40d010000001ce9a356010000001efa53930100000018c842dc01000000108581e8010000000c64216e010000000e74d1ab010000000a537131010000000421607a010000000c64216e010000000421607a010000000421607a01000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,383],⟨[0,1,2],[3,5]⟩⟩,[(68328,.vote 5 6),(10256,.vote 8 9),(10708,.late 3 10),(10708,.late 3 11)],0x100000018fabac80100000017b1899101000000169603500100000014314bd80100000011cc9460010000000d29f114010000000d29f114010000000ac5399c010000000b97989701000000091fd0c00100000007fa63900100000005fbcaac0100000004c96ef00100000003971334010000000264b7780100000003971334010000000264b77801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,511],⟨[0,1,2],[3,5]⟩⟩,[(75850,.vote 5 6),(2243,.late 3 10),(15436,.late 3 11),(6471,.slope 9 10)],0x100000011d690870100000010c6d0a0610000000fdcc3aa010000000de2f6cd010000000be929f0010000000835efb4010000000835efb401000000063c22d701000000063c22d701000000044255fa01000000044255fa010000000248891d010000000401f67c01000000030178dd010000000200fb3e0100000001f29e7c01000000000000000,0x1800000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,703],⟨[0,1,2],[3,5]⟩⟩,[(50000,.late 3 9),(50000,.late 3 11)],0x1000000649534e0010000005e9413040100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,767],⟨[0,1,2],[3,5]⟩⟩,[(50000,.late 3 9),(50000,.late 3 11)],0x1000000649534e0010000005e9413040100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000312c8040010000002540be4001000000165a0bc00100000010c388d001000000271d9490010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,191,1023],⟨[0,1,2],[3,5]⟩⟩,[(770,.height 5),(49615,.late 3 11),(49615,.late 5 11)],0x10000006c60c675610000006c60c67561000000642e668401000000590160a4010000004dd45ac4010000004289f55c0100000042b604a8010000003772f722010000003772f722010000002c5bf8e8010000002c5bf8e8010000002144faae010000002c5bf8e8010000002144faae01000000162dfc7401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,255],⟨[0,1,2],[3,5]⟩⟩,[(80199,.vote 5 6),(17495,.late 3 9),(2306,.late 3 10)],0x1000000127a03ca010000001149a5b1a1000000104380ef010000000e0cfe14010000000bd67b3901000000076975830100000007697583010000000532f2a80100000007277bdd0100000004f0f9020100000000c5ecf2010000000083f34c0100000003e9126a01000000000000000,0x20000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,383],⟨[0,1,2],[3,5]⟩⟩,[(54914,.vote 7 8),(151,.gap 7 8),(44935,.late 3 10)],0x1000000322b0bd3010000002f7855f7610000002d25720e01000000281fd84901000000231a3e84010000001e14a4bf010000001e18f6b40100000019135cef0100000014097135010000000f082965010000000a1c7b5e010000000a0b338a010000000008a3ea01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127,511],⟨[0,1,2],[3,5]⟩⟩,[(41762,.vote 5 6),(5946,.wait 1 2 1),(5946,.nested 5 6),(46345,.late 3 10)],0x100000030a35b9b8100000030a35a7aa10000002cc9a64c81000000279bb5618100000022984bea010000001858c461010000001b8eff1a0100000014b7c3ac0100000013638810010000000f89d2c1010000000f89d2c1010000000a5be1d601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,191],⟨[0,1,2],[3,5]⟩⟩,[(17242,.vote 5 6),(51722,.vote 6 7),(2,.gap 6 7),(31034,.late 3 9)],0x1000000221acfe401000000203dc748410000001ea2ec16010000001b2b08480100000017b3247a01000000115755ba010000000ddf6346010000000a678e1e0100000006f002340100000006efc79c0100000000001d4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,3],⟨[0,1,2],[5]⟩⟩,[(49579,.nested 8 9),(50421,.late 5 10)],0x1000000355286bf210000003594549d810000003154640ac10000002a4f37bf81000000234a0b74410000001c44df29010000001c44df2901000000153fb2ddc1000000153fb2ddc10000000e3a86928100000000302dfc010000003461a0d321000000307b951cc1000000298e7fcf8100000022a16a82410000001bb45535010000001bb455350100000014c73fe7c100000014c73fe7c10000000dda2a9a81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,5],⟨[0,1,2],[3]⟩⟩,[(49114,.nested 8 9),(50886,.late 3 10)],0x10000003620051d0100000035d06a8fc100000031cf7356810000002ac04cb90100000023b1261b810000001ca1ff7e010000001ca1ff7e010000001592d8e0810000001592d8e0810000000e83b24301000000006565080100000033d57167c100000030072cb281000000292ab89901000000224e447f810000001b71d066010000001b71d0660100000014955c4c8100000014955c4c810000000db8e83301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,7],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 8 9),(51473,.late 3 10)],0x100000036d05bef8100000033b926aa21000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,15],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 8 9),(51406,.late 3 10)],0x10000003560a91381000000324a7b74410000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,31],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 8 9),(52688,.late 3 10)],0x100000035988cf001000000326eaa92010000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,63],⟨[0,1,2],[3,5]⟩⟩,[(47510,.nested 8 9),(52490,.late 3 10)],0x10000003395259401000000306e4e5a410000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,95],⟨[0,1,2],[3,5]⟩⟩,[(42569,.vote 8 9),(28715,.late 3 9),(28715,.late 3 10)],0x100000039c3c4f2010000003650fe87c10000003358af10010000002ced992e010000002682834c0100000020176d6a0100000020176d6a0100000019ac57880100000019ac578801000000134141a601000000066b15e2010000000cd62bc40100000009a0a0d301000000066b15e201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,127],⟨[0,1,2],[3,5]⟩⟩,[(43808,.vote 8 9),(28096,.late 3 9),(28096,.late 3 10)],0x10000003884fe800100000035253fb001000000323d5400010000002bf5a9800100000025adff00010000001f665480010000001f66548001000000191eaa0001000000191eaa000100000012d6ff80010000000647aa8001000000096b7fc0010000000647aa8001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,255,191],⟨[0,1,2],[3,5]⟩⟩,[(24168,.vote 8 9),(25277,.gap 6 7),(25277,.late 3 9),(25277,.late 3 10)],0x1000000300612b7010000002cfcfdc3410000002a5fb6290100000024b9599b010000001f12fd0d010000001c3fcec60100000013c643f10100000010f315aa010000001c3fcec60100000010f315aa0100000005a65c8e010000000e1fe7630100000005a65c8e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,3],⟨[0,1,2],[5]⟩⟩,[(38832,.nested 8 10),(10769,.nested 9 10),(50398,.late 5 11)],0x1000000387c29c44100000038bd4c9001000000347e2cbac10000002d79809c010000002674d47d410000001f70285e810000001f70285e81000000186b7c3fc1000000186b7c3fc10000001166d02101000000035d77e3810000000b34b0c401000000002d9ace01000000376a88f0410000003383594dc10000002c957a960100000025a79bde410000001eb9bd26810000001eb9bd268100000017cbde6ec100000017cbde6ec100000010ddffb70100000003024247810000000ad97b2801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,5],⟨[0,1,2],[3]⟩⟩,[(41784,.nested 8 10),(7374,.nested 9 10),(50842,.late 3 11)],0x1000000388297440100000038344afd4100000034339852810000002d2563680100000026172e7d810000001f08f993010000001f08f9930100000017fac4a88100000017fac4a88100000010ec8fbe0100000002d025e9010000000c6d57d40100000000605bf80100000035f2232d4100000032219e7e810000002b43979001000000246590a1810000001d8789b3010000001d8789b30100000016a982c48100000016a982c4810000000fcb7bd601000000020f6df9010000000bac9fe401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,7],⟨[0,1,2],[3,5]⟩⟩,[(41902,.nested 8 10),(6688,.nested 9 10),(51410,.late 3 11)],0x1000000393bba490100000036257cec4100000034d86b25810000002dbe061d0100000026a3a114810000001f893c0c010000001f893c0c01000000186ed70381000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e810000001d0537e2010000001d0537e201000000163b812581000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,15],⟨[0,1,2],[3,5]⟩⟩,[(42015,.nested 8 10),(6631,.nested 9 10),(51354,.late 3 11)],0x100000037c5e80b0100000034b0870b410000003208a81d010000002da759ab81000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c01000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f6810000001d0926f681000000163d6f8801000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,31],⟨[0,1,2],[3,5]⟩⟩,[(33597,.nested 8 9),(32302,.nested 9 10),(34101,.late 3 11)],0x1000000255b6f22c1000000234f41b3e1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,63],⟨[0,1,2],[3,5]⟩⟩,[(32233,.nested 8 9),(32190,.nested 9 10),(35577,.late 3 11)],0x1000000264a3c8f0100000024275efaa100000022505ed4010000001e568119010000001a5ca35e010000001795c2810100000015c947340100000012b5a71f8100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f41000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,95],⟨[0,1,2],[3,5]⟩⟩,[(11598,.vote 9 10),(40403,.late 3 9),(23999,.late 3 10),(23999,.late 3 11)],0x10000005aae830a01000000555fabeca100000050cd56c70100000046ec2a84010000003d0afe41010000003329d1fe0100000032e09575010000002948a5bb010000002948a5bb010000001f677978010000000f5ad1100100000011fe63d701000000055d3bda0100000020638083010000001930f22d0100000011fe63d701000000055d3bda010000000907e0d201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,127],⟨[0,1,2],[3,5]⟩⟩,[(11769,.vote 8 10),(38816,.late 3 9),(24708,.late 3 10),(24708,.late 3 11)],0x10000005ab81ba601000000556bdd8f0100000050dbc52e0100000046ff6eb6010000003d23183e010000003346c1ea910000003346c18621000000296a6b0e21000000296a6bf8810000001f8e1580810000000dce81fc0100000013b8a946810000000585cd980100000018d906da0100000011bf972e010000000585cd980100000008ad11c001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,191],⟨[0,1,2],[3,5]⟩⟩,[(11769,.vote 8 10),(38816,.late 3 9),(24708,.late 3 10),(24708,.late 3 11)],0x10000005ab81bf2c1000000556bdddbc100000050dbc57ac100000046ff6f02c10000003d23188ac10000003346c1ea910000003346c27081000000296a6bf881000000296a6b0e210000001f8e1580810000000dce81fc0100000013b8a946810000000585cd980100000018d906da0100000011bf972e010000000585cd980100000008ad11c001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,255],⟨[0,1,2],[3,5]⟩⟩,[(49937,.late 3 9),(25031,.late 3 10),(25031,.late 3 11)],0x10000006494f2f5010000005e93d508610000005967f468010000004e3af5db01000000430df74e0100000037e0f8c10100000037e0f8c1010000002cb3fa34010000002cb3fa34010000002186fba7010000000dfcb6990100000014f22114010000000598490a0100000014f22114010000000598490a010000000b296b0601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,3],⟨[0,1,2],[5]⟩⟩,[(7590,.nested 9 11),(41860,.nested 10 11),(50550,.late 5 12)],0x10000003edb369c410000003f20d883810000003adc4ae90100000033d459ff810000002ccc69160100000025c4782c8100000025c4782c810000001ebc8743010000001ebc87430100000017b496598100000010aca5700100000012287271010000000c2ff20e01000000029cc39d01000000003ef148010000003d421648410000003962a33901000000327a2af3810000002b91b2ae0100000024a93a688100000024a93a68810000001dc0c223010000001dc0c2230100000016d849dd810000000fefd19801000000118b173d010000000bb20f7e01000000021ee10d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,5],⟨[0,1,2],[3]⟩⟩,[(7024,.nested 9 11),(42373,.nested 10 11),(50603,.late 3 12)],0x10000003f0f7c8b410000003ec847fda10000003ac909b60100000033bff5a9410000002cb6e19c8100000025adcd8fc100000025adcd8fc10000001ea4b983010000001ea4b98301000000179ba576410000001092916981000000126ea63e410000000c60c4d581000000028069500100000000450204010000003d07bae3a1000000392afd9e0100000032446a93410000002b5dd788810000002477447dc10000002477447dc10000001d90b173010000001d90b1730100000016aa1e68410000000fc38b5d8100000011c22134410000000bd6c0cd8100000001f6654801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(5626,.nested 9 11),(43436,.nested 10 11),(50938,.late 3 12)],0x10000003f3da800810000003c2eabfcc10000003aeb3a270100000033daf5e4810000002ccab1a20100000025ba6d5f8100000025ba6d5f810000001eaa291d010000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f50810000002ab1f74a0100000023d75f438100000023d75f43810000001cfcc73d010000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(5668,.nested 9 11),(43399,.nested 10 11),(50933,.late 3 12)],0x10000003ddf8636810000003ad09ddfa1000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab9753010000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(7375,.nested 9 11),(41255,.nested 10 11),(51370,.late 3 12)],0x10000003dbf94b9010000003aa9f4c3410000003801df9b0100000032442a7d010000002de2498f8100000026c8c0410100000026c8c041010000001faf36f2810000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df781000000240739050100000024073905010000001d3c1412810000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(43822,.nested 10 11),(9688,.late 3 10),(46490,.late 3 12)],0x1000000405a58dc810000003cfad123c10000003a1314e68100000033cbd0f0810000002d848cfa8100000028df345281000000266c535d81000000215e7fe201000000215e7fe20100000019ddcb7181000000125d17010100000013db4041810000000d6fb8d901000000035bae20010000000098aa08010000002630372e810000001efbd7c2010000001efbd7c20100000017c7785581000000109318e901000000125d972d810000000c3e64c901000000022a5a1001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,95],⟨[0,1,2],[3,5]⟩⟩,[(41602,.nested 10 11),(11556,.late 3 10),(46842,.late 3 12)],0x100000042eb0c18810000003f69648b410000003c64445e8100000035dd7ca4810000002f56b4ea81000000283b256bc10000002b230c43810000002372b50001000000211f95ed010000001bc25dbc810000001412067901000000145cff96810000000df746ff0100000004b157f201000000012bd5d00100000026195b21810000001efeeec60100000017e4826a8100000010ca160f01000000116f690e810000000b9f9b5f0100000002953d5801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(41687,.nested 10 11),(11580,.late 3 10),(46733,.late 3 12)],0x100000042676f78010000003ee71665a10000003be3164d01000000355ebd22010000002eda63f701000000282458ef2100000028b96e85c1000000235f408801000000210aea2d810000001bb0bc2fc1000000140237d781000000144a5db0c10000000de727cc8100000004a52f27010000000120bc04010000001f0f36410100000017f10feac100000010d2e99481000000117887a6c10000000ba5afc48100000002969ce801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,191],⟨[0,1,2],[3,5]⟩⟩,[(14501,.vote 10 11),(28500,.late 3 10),(28500,.late 3 11),(28500,.late 3 12)],0x10000006063482ed10000005b4108ac5100000056d51b7ad10000004d46eec6d100000043b8c212d10000003a0a4e66510000003a73350e0100000030e5085a01000000302835f9010000002756dba6010000001f18d6da810000001879b28e01000000125b45ea810000000fecf52c01000000065ec878010000001b9aba0801000000153bf190010000000fecf52c01000000098e2cb401000000065ec87801000000065ec87801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(12275,.vote 10 11),(29242,.late 3 10),(29242,.late 3 11),(29242,.late 3 12)],0x1000000629b3e82010000005d56c78ec100000058cd6218010000004eff85ae010000004531a944010000003b63ccda010000003b63ccda010000003195f070010000003195f0700100000027c81406010000001f785e6b810000001887d99a010000001265e3338100000010571a060100000006893d9c0100000015c978080100000010571a060100000009cddc6a0100000006893d9c0100000006893d9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(206,.vote 10 11),(33265,.late 3 10),(33265,.late 3 11),(33265,.late 3 12)],0x10000006ea27d404100000068a4821421000000637b54d74100000058542c6e410000004d2d0405410000004205db9c410000004205db9c4100000036deb3334100000036deb333410000002bb78aca41000000217e506a010000001a0ee02401000000129f6fde01000000129698af01000000076f704601000000129698af01000000076f704601000000076f704601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,767],⟨[0,1,2],[3,5]⟩⟩,[(2024,.height 11),(50000,.late 3 11),(47976,.late 3 12)],0x1000000737be760010000006d99e21301000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(5267,.height 11),(50000,.late 3 11),(44733,.late 3 12)],0x1000000743aa380010000006e8a779821000000690d9da0010000005de097c00100000052b391e00100000047868c000100000047868c00010000003c598620010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,1535],⟨[0,1,2],[3,5]⟩⟩,[(9680,.height 11),(50000,.late 3 10),(40320,.late 3 12)],0x10000006fc23ac0010000006a55e44201000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,511,2047],⟨[0,1,2],[3,5]⟩⟩,[(11319,.height 8),(4406,.height 11),(42137,.late 3 12),(42137,.late 5 12)],0x10000007507aa46a10000007507aa46a10000006c625f4a01000000613560bd0100000056086230010000004adb63a3010000004adb63a3010000003fae6516010000003fae651601000000348166890100000027a49ee0010000002a2c4c8a010000001dbb7728010000001dbb77280100000013d24f7001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,767],⟨[0,1,2],[3,5]⟩⟩,[(50000,.late 3 9),(50000,.late 3 11)],0x1000000684ee18001000000624dbfa4010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc42001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,255,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(873,.height 8),(49564,.late 3 11),(49564,.late 5 11)],0x10000006ca32faf010000006ca32faf01000000646fffba810000005942f287810000004e15e5548100000042e8d8218100000042e8d8218100000037bbcaee8100000037bbcaee810000002c8ebdbb81000000213c397801000000216e2d8e010000001628265001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,3],⟨[0,1,2],[5]⟩⟩,[(49424,.nested 9 10),(50576,.late 5 11)],0x10000003c84fd16010000003ccb6484010000003885e8e001000000317d6924010000002a74e96801000000236c69ac01000000236c69ac010000001c63e9f0010000001c63e9f001000000155b6a34010000000e52ea78010000000041eb00010000003b1a709601000000373c51e0010000003054c7a401000000296d3d68010000002285b32c010000002285b32c010000001b9e28f0010000001b9e28f00100000014b69eb4010000000dcf147801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,5],⟨[0,1,2],[3]⟩⟩,[(49057,.nested 9 10),(50943,.late 3 11)],0x10000003d418462410000003cf038cb2100000038eee8c20100000031de8908410000002ace294e8100000023bdc994c100000023bdc994c10000001cad69db010000001cad69db01000000159d0a21410000000e8caa6781000000006beaf4010000003a9eac8d2100000036d351fe010000002ff8e7be41000000291e7d7e810000002244133ec10000002244133ec10000001b69a8ff010000001b69a8ff01000000148f3ebf410000000db4d47f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(48485,.nested 9 10),(51515,.late 3 11)],0x10000003df99fbb410000003ae1c5302100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff807010000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 9 10),(51473,.late 3 11)],0x10000003c910372810000003979ce2d2100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 9 10),(51406,.late 3 11)],0x10000003b1f65dd810000003809383e410000003560a913810000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(47323,.nested 9 10),(52677,.late 3 11)],0x10000003b075ce94100000037dda5d4610000003524430a410000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,95],⟨[0,1,2],[3,5]⟩⟩,[(47374,.nested 9 10),(52626,.late 3 11)],0x10000003a13d5c58100000036eae760c10000003432316f810000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(47510,.nested 9 10),(52490,.late 3 11)],0x10000003972e5d201000000364c0e984100000033952594010000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,191],⟨[0,1,2],[3,5]⟩⟩,[(45150,.nested 9 10),(54850,.late 3 11)],0x10000003c48000a8100000038fce213c10000003626baa4810000003005753e8100000029e42fd88100000023f8bd224100000023574513010000001d35ffad010000001fbbdfea010000001857aa658100000010f374e101000000022b09d801000000193ac2620100000012ec11c9810000000c9d613101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 9 10),(54717,.late 3 11)],0x10000003bacca27810000003863b78da1000000358f52e0810000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(10769,.vote 9 10),(44615,.late 3 10),(44615,.late 3 11)],0x1000000608a9e23810000005b2f08dc410000005691ba19810000004c98d60f81000000429ff2058100000038a70dfb8100000038a70dfb810000002eae29f1810000002eae29f18100000024b545e7810000001abc61dd8100000009f8e40a0100000009f8e40a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,95],⟨[0,1,2],[3,5]⟩⟩,[(10538,.vote 5 6),(27527,.nested 5 6),(13763,.successor 6),(48172,.late 3 8)],0x100000028c300794100000025de88d4c10000002360ca35410000001dfe93f1410000001aeb0457810000000b894a7b01000000133a3aa32100000007b0e6160100000007b0e26c81000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,127],⟨[0,1,2],[3,5]⟩⟩,[(55233,.vote 5 6),(5301,.nested 5 6),(19733,.late 3 8),(19733,.late 5 8)],0x10000002110517ae10000002110517ae10000001dd6825fc1000000196d60c1c1000000152a298f810000000c0c117c010000000eb68d0f8100000008d2433c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,3],⟨[0,1,2],[5]⟩⟩,[(49851,.nested 6 7),(50149,.late 5 8)],0x1000000270a36e6a10000002743f25701000000230dbc00410000001c0e65d901000000150f0fb1c10000000e0fb98a8100000000110d3c0100000026c601f6a100000022d20dae410000001bdb3e250100000014e46e9bc10000000ded9f1281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,5],⟨[0,1,2],[3]⟩⟩,[(49311,.nested 6 7),(50689,.late 3 8)],0x100000027cefe0b0100000027853c2221000000238577db410000001c7a8b6501000000156f9eeec10000000e64b27881000000004ed98c010000002649d5f22100000022717e71410000001b8dfec10100000014aa7f10c10000000dc6ff6081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,7],⟨[0,1,2],[3,5]⟩⟩,[(48698,.nested 6 7),(51302,.late 3 8)],0x1000000286cd5c20100000025584161c1000000240d6363810000001cf54f9e0100000015dd3bd8810000000ec528130100000000950088010000002203e187810000001b364e06010000001468ba84810000000d9b270301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,15],⟨[0,1,2],[3,5]⟩⟩,[(47458,.nested 6 7),(52542,.late 3 8)],0x10000002858add881000000253109ff41000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,3],⟨[0,1,2],[5]⟩⟩,[(7451,.vote 7 8),(33163,.nested 6 7),(29495,.nested 7 8),(29891,.late 5 9)],0x10000001a0d37ca610000001a32c0b60100000017ae877241000000138460440100000010476c5a010000000b3011e78100000001015d02810000000e1ea6f3c10000000971523a810000000016a8c801000000199bebe26100000017488fee410000001329bd24010000000ff81d9e010000000aec178f8100000000d40b72810000000de600ffc1000000094400aa81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,5],⟨[0,1,2],[3]⟩⟩,[(34172,.nested 6 7),(32687,.nested 7 8),(33141,.late 3 9)],0x10000001d7b9f29810000001d51cac1210000001ab13ee9c10000001613474b810000001269ba7a410000000cd7580f0100000001b29338810000000e9333fd0100000009c020ca010000000019fa64010000001ccfe6cd210000001a3c5827c100000015ab5dbb81000000120ece1c410000000c8968e301000000017e9e70810000000e52420301000000098c2c0201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,7],⟨[0,1,2],[3,5]⟩⟩,[(34576,.nested 6 7),(32169,.nested 7 8),(33254,.late 3 9)],0x10000001d920606810000001b92dd96410000001ac0b5a741000000162336e281000000127d06a9c10000000ce839590100000001be9eb7810000000f18d017010000000a253c9401000000003e158e0100000019a954a841000000152ae0aa8100000011a3bb38c10000000c2df8af010000000142739b810000000e7d9a340100000009a9117801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,15],⟨[0,1,2],[3,5]⟩⟩,[(34601,.nested 6 7),(32212,.nested 7 8),(33187,.late 3 9)],0x10000001c96c4bc810000001a98a3f26100000018e147e381000000161230f981000000126dca84410000000cda6b698100000001b3ad34010000000f0bc26a410000000a1a6faf810000000037ca3a01000000153308118100000011aa86b9410000000c330cbb81000000014418c0010000000e8048d94100000009aadb3b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,31],⟨[0,1,2],[3,5]⟩⟩,[(7335,.vote 7 8),(32409,.nested 6 7),(29128,.nested 7 8),(31128,.late 3 9)],0x10000001a19970f81000000183b1c8e81000000169f02c78100000013246e7f810000001161ffd4410000000c2f45ef8100000001c9d226010000000eb335f54100000009f2f44381000000007270e0010000000fd174c4410000000ad7f34f8100000000e4f066010000000d951bc541000000090e128381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,63],⟨[0,1,2],[3,5]⟩⟩,[(36929,.vote 6 7),(14117,.vote 7 8),(10879,.nested 6 7),(24477,.late 3 8),(13598,.late 3 9)],0x10000002341e2388100000020f89edd610000001f008c97810000001abf36f68100000016cbb160c1000000123c8bb481000000091e405c010000000aa35e4fe10000000799435da1000000030a157401000000091e4b5881000000030a157401000000030a207081000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,127],⟨[0,1,2],[3,5]⟩⟩,[(58762,.vote 6 7),(22049,.vote 7 8),(9595,.late 3 8),(9595,.late 3 9)],0x1000000134d45d20100000012264c0bc100000011283e10010000000f03364e010000000cde2e8c010000000ab926ca01000000066f174601000000044a0f840100000003378ba301000000022507c201000000022507c201000000000000000,0xc000000000,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,159],⟨[0,1,2],[3,5]⟩⟩,[(49608,.nested 6 7),(10086,.successor 7),(40306,.late 3 9)],0x1000000239b381801000000212fa99f410000001f1a0e22010000001a98e42c01000000189b1d3e010000001196904001000000038d764401000000238ae94a0100000019c4cdbd0100000006c133c80100000014ca5c6a010000000ddc3d9c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,31,191],⟨[0,1,2],[3,5]⟩⟩,[(49620,.nested 6 7),(11547,.successor 7),(38833,.late 3 9)],0x1000000229cd124010000002047e702a10000001e45cbc10100000019eec65e01000000184506ab010000001140bb9801000000033825720100000022ef3a8d8100000018f405408100000006195144010000000ddd195601000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,31,255],⟨[0,1,2],[3,5]⟩⟩,[(49681,.nested 6 7),(15129,.successor 7),(35191,.late 3 9)],0x10000002023dbc9810000001e06ed23e10000001c350934810000001846369f81000000176b94c641000000106891758100000002628ad4010000001dca1b5341000000149b65b581000000047bf4f401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,3],⟨[0,1,2],[5]⟩⟩,[(2395,.vote 7 8),(33506,.nested 6 7),(31902,.nested 7 8),(32198,.late 5 9)],0x10000001b7f6bb5410000001ba5fc1c8100000018f0f93901000000147399b8810000000ff63a38010000000c68820901000000018e746501000000097e690f010000000010eff0010000001b2abc054100000018a4c18101000000142fd9f8810000000fbaf270010000000c35b23901000000016c948501000000095c892f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,5],⟨[0,1,2],[3]⟩⟩,[(33465,.nested 6 7),(32766,.nested 7 8),(33769,.late 3 9)],0x10000001d5d2509c10000001d2acab8610000001a815dd54100000015d0ddf3c100000011205e12410000000d5f3a6f81000000021f822f0100000009cc63378100000000396462010000001c0bd4ce61000000197f1a1c4100000014eb4c6bc100000010577ebb410000000cb30d498100000001acb96b0100000009599a7381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,7],⟨[0,1,2],[3,5]⟩⟩,[(33597,.nested 6 7),(32302,.nested 7 8),(34101,.late 3 9)],0x10000001dbc28c4c10000001baffb55e10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,15],⟨[0,1,2],[3,5]⟩⟩,[(19188,.vote 6 7),(21767,.nested 6 7),(28805,.nested 7 8),(30240,.late 3 9)],0x10000001b1fd13001000000194efd040100000017bea4d001000000152b7ff7c100000010fc4c10010000000d68c8b98100000003d2ffc78100000006b91eb08100000000521c820100000013e30defc10000000fdce849010000000c72733381000000032ec6c3810000000614e5ac81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,31],⟨[0,1,2],[3,5]⟩⟩,[(21622,.vote 6 7),(20020,.vote 7 8),(3416,.nested 6 7),(14677,.nested 7 8),(10660,.late 3 7),(29606,.late 3 9)],0x100000025ed4f7f0100000023825e6d41000000216d4a81010000001ced45830100000018d63ae8c10000001405aa69010000000a02cde1810000000857ae9e8100000003563e86010000000d286013c10000000a02eed701000000035650d58100000003564d2c01000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,63],⟨[0,1,2],[3,5]⟩⟩,[(28160,.vote 6 7),(42915,.vote 7 8),(2411,.nested 6 7),(4339,.nested 7 8),(22175,.late 3 9)],0x100000017b46e1101000000165f9224610000001539ff840100000012bf90f7010000001045226a010000000dfafb7b8100000008a58f248100000005557afd0100000003fc95880100000002053ae38100000000ac64148100000000ac72ba81000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,3],⟨[0,1,2],[5]⟩⟩,[(1937,.vote 7 9),(8158,.wait 7 8 7),(44699,.nested 8 9),(45205,.late 5 10)],0x10000002bc8afc4e10000002c001f7741000000283282788100000021e578d9410000001b986f3a0100000015614a3f010000000efe5bfb810000001047dc0bc10000000ae439668100000002387f7481000000001cf41c010000002b29712ae100000027a1bdec8100000021632e5b410000001b249eca0100000014fbf3dd010000000ea77fa7810000000fff79c5c10000000aaa512e8100000001fe973c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,5],⟨[0,1,2],[3]⟩⟩,[(8617,.wait 7 8 7),(44967,.nested 8 9),(46416,.late 3 10)],0x10000002d87586bc10000002d4120d04100000029990085010000002327668bc10000001cb5cc9281000000165b5294210000000fd298a00100000010c41d20c10000000b490bf28100000002c124b7c10000000052e996010000002b791c174100000027fa70970100000021b24b68c10000001b6a263a8100000015392107210000000ed9dbde010000000ff4d529c10000000aa338c681000000021b518bc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,7],⟨[0,1,2],[3,5]⟩⟩,[(7876,.wait 7 8 7),(44793,.nested 8 9),(47331,.late 3 10)],0x10000002e82a486c10000002bab1a44a10000002a78e05c8100000023ee5754c10000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,15],⟨[0,1,2],[3,5]⟩⟩,[(7840,.wait 7 8 7),(44885,.nested 8 9),(47275,.late 3 10)],0x10000002d264a9e010000002a4f9cb8e100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,31],⟨[0,1,2],[3,5]⟩⟩,[(9126,.wait 7 8 7),(43235,.nested 8 9),(47639,.late 3 10)],0x10000002d1a695b610000002a3e2319c100000027c772e66100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,63],⟨[0,1,2],[3,5]⟩⟩,[(21334,.vote 8 9),(12752,.wait 7 8 7),(23415,.nested 8 9),(2569,.late 3 8),(39931,.late 3 10)],0x100000029978d8001000000270a45828100000024d79e34010000002017aee8010000001b57bf9c010000001761833b4100000012756688210000000ec446dac10000000b1333c481000000093ab6d08100000003b10d98010000000c4e5a7341000000093ac48c210000000589a4dec100000003b118948100000003b11e4201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,3],⟨[0,1,2],[5]⟩⟩,[(8159,.gap 7 9),(23940,.nested 8 9),(33679,.nested 9 10),(34221,.late 5 11)],0x1000000253de56901000000256a22de610000002287f4dea10000001dc3feb0610000001900088221000000143c1253e100000010235798a10000000ea47911e10000000b752ca3a100000005605946a1000000027a379e810000000ab3160e0100000006ee5966010000000210e38201000000001f0374010000002483d0b10100000021dd61e0a10000001d28ed6c61000000187478f82100000013c00483e10000000fb6cb82a10000000e476eb5e10000000b27a401a10000000512d0a4a1000000023c30b6810000000a560bb20100000006b0527e0100000001d2dc9a01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,5],⟨[0,1,2],[3]⟩⟩,[(6215,.gap 7 9),(26231,.nested 8 9),(33232,.nested 9 10),(34322,.late 3 11)],0x1000000251cb872c100000024e888960100000022347438c10000001d70ccc6c100000018ad2554c100000013e97de2c10000000fe174d6010000000f763f28410000000c2006208100000004e2e9278100000002851a7c010000000ad68c6c8100000007d0ed8c8100000001e05da201000000003e5ecc0100000023724fce0100000020dd6ad6c10000001c38f2cac100000017947abec100000012f002b2c10000000f07290c010000000e9bf35e410000000b64e9bc810000000446fc298100000002085ce4010000000a1b70088100000007542ff4810000000163a00a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,7],⟨[0,1,2],[3,5]⟩⟩,[(5591,.gap 7 9),(27875,.nested 8 9),(32348,.nested 9 10),(34186,.late 3 11)],0x1000000249401ab41000000228685c18100000021a94ee2410000001cefde2f4100000018366d7c41000000137cfcc9410000000f8aecbc810000000f74ee3e410000000c22d3e68100000004894a0a0100000002611c9e010000000b8520ce81000000089c1e2681000000021243120100000000692bd4010000001f66ddd4410000001ae2030b41000000165d28424100000011d84d79410000000e1ad356810000000e04d4d8410000000ae7506a8100000003825c7801000000018ec4f6010000000a499d528100000007c9c67e81000000013feb6a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,15],⟨[0,1,2],[3,5]⟩⟩,[(6835,.gap 7 9),(27582,.nested 8 9),(31928,.nested 9 10),(33655,.late 3 11)],0x10000002313b4ee81000000210e6288e10000001f50d459810000001c7251ae8100000017cb132f810000001323d4b0810000000f41de58010000000e70501a810000000b51e6cb010000000468d10d0100000001fff392010000000beb7b3301000000087a753501000000024cbdc6010000000062d1da010000001a84386c81000000160e62da8100000011988d48810000000de7ffdd010000000d16719f810000000a29713d010000000371c46c01000000013a4fde010000000ac305a50100000007b4d1810100000001871a1201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,31],⟨[0,1,2],[3,5]⟩⟩,[(6846,.gap 7 9),(27630,.nested 8 9),(31959,.nested 9 10),(33565,.late 3 11)],0x1000000220c5a69e100000020086a2c010000001e4c0d02e10000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,63],⟨[0,1,2],[3,5]⟩⟩,[(11340,.vote 8 10),(9296,.nested 8 9),(20673,.nested 9 10),(16546,.late 3 8),(4926,.late 3 9),(37219,.late 3 11)],0x10000003bbf050e110000003838dc87f1000000352fdb55110000002ea0b19c11000000281187e31100000022163b8ed10000001bbcb55f410000001784e7da31000000127dcb806100000010a4663b41000000093edee261000000127dd93c010000000b184f2401000000093eec9e0100000003b2c50c01000000152494a6b100000010a4663b410000000c6ca37821000000093edee261000000093edee26100000003b2ba0f81000000093eec9e0100000003b2c50c0100000003b2c50c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,127],⟨[0,1,2],[3,5]⟩⟩,[(21895,.vote 8 9),(14759,.vote 9 10),(11017,.nested 9 10),(13771,.late 3 8),(13771,.late 3 9),(24788,.late 3 11)],0x1000000367b5c4ac10000003356faad0100000030a22fecc10000002ac9038ec100000024efd730c10000001f16aad2c10000001a29e408c100000016784ef1410000001277ed1f010000000f63eebde1000000093bf68f810000000dd9ec590100000007b1f5150100000007b1f515010000000313fba2010000000f63f351c1000000093bfa390100000007b1f9a8e10000000313ff4b8100000007b1f515010000000313fba2010000000313fba201000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,191],⟨[0,1,2],[3,5]⟩⟩,[(7512,.vote 7 8),(26665,.vote 8 9),(17080,.vote 9 10),(10832,.nested 8 9),(24371,.late 3 10),(13540,.late 3 11)],0x10000002b125a950100000028cb9c936100000026d5b62001000000229911ab010000001e5c6d36010000001a1fc8c10100000016309e48010000001617a43d01000000122879c4010000000a979ece0100000009143ce2010000000aed7858010000000790e99c01000000048a25c4010000000306c3d8010000000b7ff6c90100000009142e3c010000000306b532010000000306c3d801000000000000000,0x1a0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,255],⟨[0,1,2],[3,5]⟩⟩,[(9337,.vote 7 8),(27875,.vote 8 9),(17774,.vote 9 10),(10003,.nested 8 9),(22507,.late 3 10),(12504,.late 3 11)],0x10000002894da8241000000267ab02c2100000024ab2e494100000020c18210410000001cd7d5d74100000018ee299e41000000154c096f81000000146704e54100000010c4e4b68100000009c832380100000008627430010000000a5c0f9cc100000006fcb1942100000004313a180100000002cb7c1001000000086270868100000002cb7c100100000002cb786681000000000000000,0x1c0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,383],⟨[0,1,2],[3,5]⟩⟩,[(46857,.vote 7 8),(14661,.vote 9 10),(66,.both 7 8),(71,.late 3 10),(38345,.late 3 11)],0x10000002f2e58cde10000002cdfd797e10000002ae3419de100000026982a6de1000000224d133de10000001e021f958100000019b7c108b100000015a5149c81000000115c045a210000000d3b0b2aa10000000d30e88681000000156a5a38c10000000cd7adc441000000089a3a0c8100000008921e5601000000000a255e910000000004100a0100000000040ddb41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,3],⟨[0,1,2],[5]⟩⟩,[(7726,.nested 9 11),(41730,.nested 10 11),(50544,.late 5 12)],0x10000003ee28043010000003f27f495010000003ae39de90100000033dbcdf5010000002cd3fe010100000025cc2e0d010000001ec45e19010000001ec45e190100000017bc8e250100000017bc8e250100000010b4be3101000000180c4abe010000001218c86e810000001218c86e810000000c25461f0100000002a51e4901000000003e4180010000003d4dd68301000000396e14e901000000328565b5010000002b9cb6810100000024b4074d010000001dcb5819010000001dcb58190100000016e2a8e50100000016e2a8e5010000000ff9f9b1010000001751863e01000000117d24ae81000000117d24ae810000000ba8c31f0100000002289b4901000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,5],⟨[0,1,2],[3]⟩⟩,[(6809,.nested 9 11),(42593,.nested 10 11),(50598,.late 3 12)],0x10000003efded4e010000003eb6debcc10000003ab7a83f8100000033aeafaa010000002ca5b71481000000259cbe7f010000001e93c5e9810000001e93c5e981000000178acd5401000000178acd54010000001081d4be81000000189a48d7010000001284d283410000001284d283410000000c6f5c2f81000000026fe3938100000000446f88010000003cfa09c8c1000000391d0b0f8100000032364a3e010000002b4f896c810000002468c89b010000001d8207c9810000001d8207c981000000169b46f801000000169b46f8010000000fb486268100000017ccfa3f0100000011d9bbaf4100000011d9bbaf410000000be67d1f8100000001e7048381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,7],⟨[0,1,2],[3,5]⟩⟩,[(5302,.nested 9 11),(44072,.nested 10 11),(50627,.late 3 12)],0x10000003e9eb9f7810000003b9485c1610000003a576d3d01000000334dd385810000002c4439ce01000000253aa016810000001e31065f010000001e31065f0100000017276ca78100000017276ca781000000101dd2f0010000001977a45201000000132ba7dd01000000132ba7dd010000000cdfab6801000000020a9f81010000000047b27e0100000038a93e490100000031c37dd0810000002addbd580100000023f7fcdf810000001d123c67010000001d123c6701000000162c7bee81000000162c7bee810000000f46bb760100000018a08cd801000000127869a201000000127869a2010000000c50466c01000000017b3a8501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,15],⟨[0,1,2],[3,5]⟩⟩,[(5848,.nested 9 11),(43113,.nested 10 11),(51039,.late 3 12)],0x10000003e1b67cd810000003b0ade58e100000038672b008100000034112078410000002cfeb1668100000025ec4254c10000001ed9d343010000001ed9d3430100000017c764314100000017c764314100000010b4f51f81000000197c139301000000133ac88b41000000133ac88b410000000cf97d8381000000029016fc010000000076e774010000003183277a410000002aac2c228100000023d530cac10000001cfe3573010000001cfe35730100000016273a1b4100000016273a1b410000000f503ec38100000018175d3701000000121185e941000000121185e9410000000c0bae9b8100000001a2481401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,31],⟨[0,1,2],[3,5]⟩⟩,[(6367,.wait 9 10 9),(45870,.nested 10 11),(47763,.late 3 12)],0x10000003907badec100000036298caaa100000033b13835c10000002e5ab58cc10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,63],⟨[0,1,2],[3,5]⟩⟩,[(7655,.wait 9 10 9),(44973,.nested 10 11),(47372,.late 3 12)],0x100000037d509724100000034fcddd9c10000003289b68e410000002d3e63aa4100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,127],⟨[0,1,2],[3,5]⟩⟩,[(41748,.nested 10 11),(11470,.late 3 10),(46783,.late 3 12)],0x100000042507eaa810000003ed111b2a10000003bcddcf381000000354b3b3c810000002ec89985810000002845f7ce81000000235179eb8100000020fc442d810000001ba43d55810000001ba43d558100000013f700bf810000001ab46a1201000000144f564601000000144f5646010000000dea427a01000000049c87938100000001201ae2010000001f050e280100000017e7df030100000017e7df030100000010caafde010000001754196c01000000117f131101000000117f1311010000000baa0cb6010000000290519401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,191],⟨[0,1,2],[3,5]⟩⟩,[(41518,.nested 10 11),(10280,.late 3 10),(48202,.late 3 12)],0x100000041e1ee39010000003e5efc20410000003b58bf430100000034cf904d010000002e4661570100000027bd326101000000209f888dc10000002385eee0010000001bd3ca2f810000001981deba810000001421a57f0100000018c82eb7c100000015228d518100000012d0a1dc810000000e9685990100000004bd5c1e01000000017e7628010000001e17e062010000001724f6c58100000010320d2901000000116665ed810000000b99994901000000024c39f001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,255],⟨[0,1,2],[3,5]⟩⟩,[(17267,.vote 10 11),(27578,.late 3 10),(27578,.late 3 11),(27578,.late 3 12)],0x10000005d954d11d1000000589d91ee9100000054564327d10000004b17393dd100000041d82f53d100000038992569d10000002f00726581000000300935f00100000026ca2c0601000000270a29dc010000001ea222ab810000001e9889650100000018681c9a0100000018781c0f81000000124e1573810000000f69108601000000062a069c01000000148c1608010000000f69108601000000093f09ea01000000062a069c01000000062a069c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,383],⟨[0,1,2],[3,5]⟩⟩,[(16868,.vote 10 11),(305,.wait 7 8 7),(27609,.late 3 10),(27609,.late 3 11),(27609,.late 3 12)],0x10000005dac9b6b3100000058b3725211000000546ae85a310000004b2935493100000041e782383100000038a6a0b1110000002f10535821000000303a029d010000002701096f0100000026d6d857010000001e98fe95010000001e91937341000000185bbe1901000000186d76df6100000012416529010000000f6d7fc701000000062bccb60100000014a84507610000000f6d7fc7010000000954c9eac1000000062bccb601000000062bccb601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,511],⟨[0,1,2],[3,5]⟩⟩,[(14437,.vote 10 11),(28521,.late 3 10),(28521,.late 3 11),(28521,.late 3 12)],0x1000000607357e3010000005b502077e100000056e35dc2010000004d5363a10100000043c36980010000003a336f5f010000003051dbd681000000316f74c0c100000027df7a9fc100000027df7a9fc10000001f1b8001810000001f1b80018100000018bb83eb8100000018bb83eb81000000125b87d5810000000feff63701000000065ffc16010000000feff63701000000065ffc1601000000065ffc1601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,639],⟨[0,1,2],[3,5]⟩⟩,[(2987,.vote 10 11),(48507,.late 3 11),(48507,.late 3 12)],0x10000006d6c4de70100000067991220c10000006294b6250100000057bd1e63010000004ce586a101000000420deedf010000003736571d010000003a535989810000002f7bc1c7810000002f7bc1c78100000024796f4d010000002c5ebf5b0100000024cee4be0100000024cee4be010000001b9b2b8e81000000104363a3010000000ad797c20100000015af2f8401000000104363a301000000104363a3010000000ad797c201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,767],⟨[0,1,2],[3,5]⟩⟩,[(3498,.height 11),(50000,.late 3 11),(46502,.late 3 12)],0x100000073d299fa210000006e073cf3e100000068a5941a210000005d788e3a21000000524b885a21000000471e827a210000003c11ff94010000003b9aca0001000000306dc42001000000312c8040010000002540be4001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,895],⟨[0,1,2],[3,5]⟩⟩,[(50000,.late 3 11),(50000,.late 3 12)],0x10000007404249b610000006e0302bf6100000068d71ebb610000005daa18db61000000527d12fb6100000047500d1b610000003c11ff94010000003c59862001000000312c804001000000306dc420010000002540be4001000000312c804001000000271d9490010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(6291,.height 11),(50000,.late 3 11),(43709,.late 3 12)],0x10000007476dee8610000006ed67080810000006949d908610000005e1cd3286100000052efcd486100000047c2c768610000003cab4476d10000003c59862001000000312c804001000000312c8040010000002540be4001000000324a9a7001000000271d949001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,1535],⟨[0,1,2],[3,5]⟩⟩,[(56131,.vote 9 10),(167,.wait 9 10 9),(43702,.late 3 12)],0x10000003a893a3f2100000037e97850e100000035a6e73d2100000030c4943b210000002be241392100000026ffee3721000000221e0df0410000002222625a210000001d408213410000001d408213410000001862f636410000001858827601000000137af69901000000137af699010000000e9d6abc0100000009d98d848100000009c4a60401000000000a73c041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,511,2047],⟨[0,1,2],[3,5]⟩⟩,[(11297,.height 7),(4594,.height 11),(42054,.late 3 12),(42054,.late 5 12)],0x100000073d13432c100000073d13432c10000006b2aa29a010000005ffda40d0100000054d0a5800100000049a3a6f3010000003f1bef7ea10000003b7ab51c010000003190ec4201000000348314390100000027a723680100000034b8f2818100000027a72368010000002a2d8ece010000001dbd5a8e010000001dbd5a8e0100000013d391b401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,639],⟨[0,1,2],[3,5]⟩⟩,[(2456,.nested 8 9),(1228,.successor 9),(32719,.late 3 8),(29649,.late 3 9),(33947,.late 3 11)],0x10000005c8cc03d0100000056c44311e100000051c9281c0100000047058ffb010000003c41f7da01000000317e5fb9010000002839143f010000001f47733a010000001860a76c010000001860a76c010000000af84b570100000020e8e2050100000012487d910100000012487d91010000000750323a0100000012487d91010000000750323a010000000750323a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,767],⟨[0,1,2],[3,5]⟩⟩,[(1038,.nested 8 9),(519,.successor 9),(48313,.late 3 9),(50130,.late 3 11)],0x1000000634723a2810000005d5df0a9610000005846a991810000004d462f80810000004245b56f8100000037453b5e810000002c5b0735010000002fe0b5490100000024f6811f81000000162d87440100000010a225730100000024f6811f810000001bb8dfed4100000010a22573010000000b16c3a2010000000b16bc4f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,895],⟨[0,1,2],[3,5]⟩⟩,[(3976,.height 10),(50000,.late 3 8),(46024,.late 3 11)],0x10000005efeb1f001000000593aaddf0100000053d1ac100100000048a4a630010000003d77a05001000000324a9a70010000002cb41780010000001bf08eb001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127,1023],⟨[0,1,2],[3,5]⟩⟩,[(873,.height 7),(49564,.late 3 11),(49564,.late 5 11)],0x10000006c8a35a4010000006c8a35a401000000645705af810000005929f87c810000004dfceb498100000042cfde168100000037af4de90100000037645fc8010000002c504ca0010000002c8ebdbb81000000213c3978010000002c8ebdbb81000000213c397801000000216e2d8e010000001628265001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,191],⟨[0,1,2],[3,5]⟩⟩,[(57436,.vote 6 7),(12531,.late 3 9),(24199,.late 3 10),(5834,.slope 8 9)],0x100000022e441b70100000020afab03410000001ec96729010000001aae8c9b010000001693b20d010000001278d77f010000000c98a8b2010000000b1b6d7b0100000008a1daa801000000062847d501000000041ada8e01000000062847d501000000041ada8e01000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,255],⟨[0,1,2],[3,5]⟩⟩,[(70330,.vote 6 7),(428,.late 3 9),(23248,.late 3 10),(5994,.slope 8 9)],0x100000015e6674201000000147a78cf810000001341070e01000000109ba6da010000000df646a6010000000b50e672010000000606260a010000000606260a010000000360c5d60100000005c8ec360100000003db482401000000016f784401000000000000000,0x4000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,7,15,15,31,63,31,0,0,0,0] [0,0,1,7,15,31,63,63,127,255,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated7) (Vetted.join (Vetted.all validated8) (Vetted.all validated9))) (Vetted.join (Vetted.join (Vetted.all validated10) (Vetted.all validated11)) (Vetted.join (Vetted.all validated12) (Vetted.all validated13)))) (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))) (Vetted.join (Vetted.join (Vetted.all validated17) (Vetted.all validated18)) (Vetted.join (Vetted.all validated19) (Vetted.all validated20))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.join (Vetted.all validated22) (Vetted.all validated23))) (Vetted.join (Vetted.join (Vetted.all validated24) (Vetted.all validated25)) (Vetted.join (Vetted.all validated26) (Vetted.all validated27)))) (Vetted.join (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30))) (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.all validated32)) (Vetted.join (Vetted.all validated33) (Vetted.all validated34))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,15,15,31,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,63],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,63,95,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,351],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,95,511],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,15,31,63,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,63,255],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,15,31,95],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,95],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,127],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,15,31,127,127,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,511],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,767],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,255,1023],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,15,31,127,127,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,127,511],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,15,31,127,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,31,127,255,511],false⟩ [⟨[0],[1]⟩]]]],.leaf ⟨[0,0,1,7,15,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,15,63],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,7],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,15,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,31],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,31],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,191],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,63,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,319],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,447],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,511],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,767],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,255,1023],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,31,31,63,63,319],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,447],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,63,511],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,31,31,63,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,191],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,31,63,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,63,255,511],false⟩ [⟨[0],[1]⟩]]],.leaf ⟨[0,0,1,7,15,31,31,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,31,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,31],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,63],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,255],false⟩ [⟨[0],[1]⟩],.reserve,.reserve],.reserve,.reserve],.reserve]]]]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,7,15,15,31,63,31,0,0,0,0] [0,0,1,7,15,31,63,63,127,255,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,63,31],⟨[0],[1]⟩⟩,[(22654,.vote 6 7),(26035,.vote 7 8),(234,.successor 5),(6365,.both 6 7),(14179,.nested 7 8),(4761,.late 1 7),(25772,.late 1 9)],0x10000001f56ed8b210000001d819866410000001bed5f2c210000001bed5f2c210000001883d0cd210000001520f44c210000001223810df1000000126ed0cc010000000f8c23c2610000000a5d66965100000007c60bd1a1000000067a737de100000002975b56010000000911c160f100000007c611c06100000003e3023f5100000002975525a10000000297677521000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,47],⟨[0],[1]⟩⟩,[(28470,.vote 4 5),(1958,.vote 7 8),(17393,.nested 4 5),(17393,.late 1 7),(17393,.late 1 8),(17393,.late 1 9)],0x10000002b9405c5c10000002871f659a100000025bf2b5cc100000025bf2b5cc10000001fea50f3c10000001a91de138100000011d29676010000001cb797e77100000011d29676010000000a0c1dea010000000a0c1dea0100000009b816af0100000003e33c460100000012775e4c8100000009b816af0100000003e33c460100000003e33c4601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,63],⟨[0],[1]⟩⟩,[(40549,.vote 4 5),(7665,.vote 7 8),(12946,.nested 4 5),(12946,.late 1 7),(12946,.late 1 8),(12946,.late 1 9)],0x1000000217a146e010000001f25169fc10000001d22ea6c010000001d22ea6c0100000018cbc06a0100000014d12f3d810000000e4e703a8100000016439293810000000e4e703a810000000884e2e2810000000884e2e281000000073bf0ae0100000002e4c6ac01000000073bf0ae0100000002e4c6ac0100000002e4c6ac01000000000000000,0x8000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,1],⟨[0],[]⟩⟩,[(27068,.height 9),(27492,.vote 7 8),(18576,.gap 7 8),(26865,.nested 8 9)],0x10000001f92f9f1810000001e12ab60010000001bcc66b4c10000001bcc66b4c10000001805d37801000000143f403b410000001078acfe810000001078acfe810000000cb219c1c10000000ec59071c10000000afefd35010000000524f348410000000371d6bb8100000006576e2501000000043e28a401000000000b9da2010000001f4d4825810000001b8c83b9c10000001b8c83b9c100000017cbbf4e01000000140afae241000000104a367681000000104a3676810000000c89720ac10000000e9ce8bac10000000adc244f010000000507e93341000000035a9b7781000000063a6410010000000426ed6001000000000000000,0xa,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,2],⟨[0],[1]⟩⟩,[(12116,.nested 7 9),(37090,.nested 8 9),(50794,.late 1 10)],0x100000033e36fb14100000034468984c1000000304621a4010000002d863be3010000002938f46581000000222bc727010000001b1e99e88100000020314cf30100000019241fb48100000014116caa010000001212864241000000106e7d92810000000b129d9f0100000005f7122d010000000418560601000000005addb80100000032255734c10000002e525e300100000027729fcd810000002092e16b0100000019b32308810000001ee19420010000001801d5bd8100000012d364a6010000001122175b010000000f8b5346810000000a5ce22f010000000513e7e10100000003629a9601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,3],⟨[0],[1]⟩⟩,[(10985,.nested 7 9),(37641,.nested 8 9),(51374,.late 1 10)],0x100000034718598010000003209bc538100000030bd667a410000002e05ccbf4100000029a3c732c1000000228a27eb410000001b7088a3c100000020b2ae498100000019990f02010000001456e95c41000000127f6fba81000000114f8bb5410000000bbec71b810000000623aacd41000000044c312b81000000009d3de8010000002d5c91fe41000000269191aac10000001fc691574100000018fb9103c10000001e3db6a9810000001772b65601000000123090b04100000010a7b602810000000fc670f1410000000a844b4b81000000049a9009410000000311b55b81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,5],⟨[0],[1]⟩⟩,[(10964,.nested 7 9),(37670,.nested 8 9),(51366,.late 1 10)],0x1000000346ba2a2c100000030a824a8c10000002e001d0f0100000030b7d41601000000299e60c0810000002284ed6b010000001b6b7a158100000020aea93c01000000199535e681000000145206c001000000127bc2910100000011505e47810000000bbf055d01000000061f2015010000000448dbe601000000009c5388010000002d5c08aa010000002690bf18810000001fc575870100000018fa2bf5810000001e3d5b1c010000001772118a81000000122ee2640100000010a6c7f9010000000fc98d73810000000a865e4d0100000004984f4101000000031034d601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,7],⟨[0],[1]⟩⟩,[(10971,.nested 7 9),(37701,.nested 8 9),(51329,.late 1 10)],0x100000033ad67e7c100000030986948610000002df0df14c10000002df0df14c100000029907759c10000002277cd6ec10000001b5f2383c100000020a36e7a81000000198ac48f8100000014467998c100000012721aa4810000001148f723410000000bb8a7b981000000061525c2c10000000440c6ce81000000009808e60100000026984adbc10000001fcba563c100000018feffebc10000001e434ae2810000001776a56a8100000012325a73c100000010a9fff2810000000fcce0e4410000000a8895ed8100000004990f83c10000000310b50281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,15],⟨[0],[1]⟩⟩,[(13742,.gap 7 8),(41046,.nested 8 9),(45212,.late 1 10)],0x10000002dbede2d810000002b07e64f0100000028b157998100000028b157998100000023a3d105810000001fbbdfea010000001988c3dd810000001cfe83930100000016cb6786810000001355a7d10100000010a9bfdc410000000eec394b810000000a4246a90100000006ef6fb80100000004ef159c0100000000ee6164010000001b8b29a80100000015cf3e4d8100000019bc2eb5010000001400435a81000000101352f3010000000e55cc62410000000c9845d181000000086583e101000000049b7c3e01000000031252d401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,31],⟨[0],[1]⟩⟩,[(46328,.vote 7 8),(208,.gap 7 8),(25473,.nested 8 9),(27992,.late 1 10)],0x100000022fabf7761000000214c794e610000001fd9e3ef610000001fd9e3ef610000001cb908676100000019982cdf6100000017889d0681000000161c381d0100000013b18f09c100000013b78279c10000000fe0747d010000000c03731041000000083258838100000000ade49a0100000000a7f12a010000000090236a0100000015480f5e8100000011b91316c100000011bf0686c10000000e300a3f010000000a9b1a8741000000071211af810000000011da5001000000000be6e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,47],⟨[0],[1]⟩⟩,[(6420,.vote 7 8),(39874,.vote 8 9),(17902,.late 1 8),(17902,.late 1 9),(17902,.late 1 10)],0x1000000384f39da010000003515b19841000000324eaf5c01000000324eaf5c010000002c4e24de01000000264d9a6001000000206baccc01000000200fd60e010000001a0f4b90010000001ac6f90c01000000151551de0100000010017150010000000c0114fc010000000e014326010000000a00e6d20100000004005c540100000012019f7a010000000e014326010000000b146b0c0100000006008a7e0100000004005c540100000004005c5401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,63,95,63],⟨[0],[1]⟩⟩,[(20007,.vote 7 8),(26444,.vote 8 9),(17850,.late 1 8),(17850,.late 1 9),(17850,.late 1 10)],0x100000039da15d60100000036a2f372c100000033de01ec0100000033de01ec010000002de1ee020100000027e5da180100000021e9c62e01000000217d416b010000001b812d81010000001dbd952601000000174d8883810000000ff58a70010000000bf827d4010000000df6d9220100000009f976860100000003fd629c010000000df6d922010000000bf827d40100000005fc13ea0100000003fd629c0100000003fd629c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,95],⟨[0],[1]⟩⟩,[(26713,.vote 7 8),(14222,.vote 8 9),(19688,.late 1 8),(19688,.late 1 9),(19688,.late 1 10)],0x10000003fcf1158010000003c432d0b0100000039353bb00100000039353bb001000000329b6608010000002c019060010000002567bab8010000002567bab8010000001ecde5100100000020a38a8e010000001a6756a001000000119a39c0010000000d33ab50010000000eab3020010000000b0064180100000004668e7001000000119a39c0010000000d33ab500100000004668e70010000000699d5a80100000004668e7001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,127],⟨[0],[1]⟩⟩,[(28402,.vote 7 8),(16154,.vote 8 9),(18481,.late 1 8),(18481,.late 1 9),(18481,.late 1 10)],0x10000003be59fb70100000038916442e100000035b3630e0100000035b3630e010000002f81266501000000294ee9bc01000000231cad1301000000231cad13010000001cea706a010000001efb2f4d0100000018c8f2a4010000001085f718010000000c647952010000000e753835010000000a53ba6f0100000004217dc6010000000c6479520100000004217dc60100000004217dc601000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,191],⟨[0],[1]⟩⟩,[(68326,.vote 4 5),(10255,.vote 7 8),(10709,.late 1 9),(10709,.late 1 10)],0x100000018fb28a50100000017b1ef8f410000001696628701000000169662870100000014319c690100000011ccd64b010000000d2a41a5010000000d2a41a5010000000ac57b87010000000b97ca0741000000091ffa410100000007fa94640100000005fbef4b0100000004c98c3c010000000397292d010000000264c61e010000000397292d010000000264c61e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,255],⟨[0],[1]⟩⟩,[(75848,.vote 4 5),(2244,.late 1 9),(15437,.late 1 10),(6472,.slope 8 9)],0x100000011d6f7110100000010c72f4ba10000000fdd1b8e010000000fdd1b8e010000000de3400b010000000be96488010000000836319f010000000836319f01000000063c561c01000000063c561c0100000004427a990100000004427a990100000002489f16010000000401f67c01000000030178dd010000000200fb3e0100000001f2bbc801000000000000000,0x300000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,351],⟨[0],[1]⟩⟩,[(50000,.late 1 8),(50000,.late 1 10)],0x1000000649534e0010000005e9413040100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,383],⟨[0],[1]⟩⟩,[(2023,.height 9),(50000,.late 1 8),(47977,.late 1 10)],0x1000000649534e0010000005eb32ba3a100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000312c8040010000002540be4001000000165a0bc00100000010c388d001000000271d9490010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,95,511],⟨[0],[1]⟩⟩,[(3377,.height 4),(10306,.nested 0 1),(86317,.late 1 10)],0x10000005f99a37701000000602d1e012100000058749d7c010000005626e6b0010000004e6e730201000000446848880100000039e14b8a010000003aa2875001000000303bbef301000000303bbef3010000002696325c010000002696325c010000001cf0a5c5010000002696325c010000001cf0a5c501000000134b192e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,127],⟨[0],[1]⟩⟩,[(80199,.vote 4 5),(17495,.late 1 8),(2306,.late 1 9)],0x1000000127a03ca010000001149a5b1a1000000104380ef01000000104380ef010000000e0cfe14010000000bd67b3901000000076975830100000007697583010000000532f2a80100000007277bdd0100000004f0f9020100000000c5ecf2010000000083f34c0100000003e9126a01000000000000000,0x80000000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,191],⟨[0],[1]⟩⟩,[(54914,.vote 6 7),(151,.gap 6 7),(44935,.late 1 9)],0x1000000322b0bd3010000002f7855f7610000002d25720e010000002d25720e01000000281fd84901000000231a3e84010000001e14a4bf010000001e18f6b40100000019135cef0100000014097135010000000f082965010000000a1c7b5e010000000a0b338a010000000008a3ea01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,63,255],⟨[0],[1]⟩⟩,[(42055,.vote 4 5),(5585,.nested 0 1),(5585,.nested 4 5),(46776,.late 1 9)],0x100000030ffd55041000000314fc3d2410000002d55080fc10000002c157489c1000000281ac267c100000023086f308100000018ae8581010000001bb2d4af8100000014e916a00100000013a9831a010000000faed0f8010000000faed0f8010000000a748b5001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,95],⟨[0],[1]⟩⟩,[(17242,.vote 4 5),(51722,.vote 5 6),(2,.gap 5 6),(31034,.late 1 8)],0x1000000221acfe401000000203dc748410000001ea2ec16010000001ea2ec16010000001b2b08480100000017b3247a01000000115755ba010000000ddf6346010000000a678e1e0100000006f002340100000006efc79c0100000000001d4c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,1],⟨[0],[]⟩⟩,[(51512,.height 8),(48488,.nested 7 8)],0x10000003991b3900100000036dc13340100000032751e3a0100000032751e3a010000002b5888e401000000243bf38e010000001d1f5e38010000001d1f5e38010000001602c8e2010000001602c8e2010000000ee6338c0100000000ad08e00100000036308730010000002f6a764a010000002f6a764a0100000028a465640100000021de547e010000001b184398010000001b18439801000000145232b201000000145232b2010000000d8c21cc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,2],⟨[0],[1]⟩⟩,[(49143,.nested 7 8),(50857,.late 1 9)],0x100000035678f20e100000035c890a7a100000031c7c69dc10000002f08c793410000002ab93f4d8100000023aab7fd410000001c9c30ad010000001c9c30ad01000000158da95cc1000000158da95cc10000000e7f220c810000000062136c0100000033de2f8ba1000000300e6f37c10000002930f19d8100000022537403410000001b75f669010000001b75f66901000000149878cec1000000149878cec10000000dbafb3481000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,3],⟨[0],[1]⟩⟩,[(48542,.nested 7 8),(51458,.late 1 9)],0x1000000361e40d7c100000033b4e020410000003266d3c7810000002fb06daa810000002b4b671301000000242ffa5e810000001d148daa010000001d148daa0100000015f920f58100000015f920f5810000000eddb4410100000000a6dad8010000002f77fafb8100000028affbb30100000021e7fc6a810000001b1ffd22010000001b1ffd22010000001457fdd9810000001457fdd9810000000d8ffe9101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,5],⟨[0],[1]⟩⟩,[(48551,.nested 7 8),(51449,.late 1 9)],0x1000000361b8476e100000032570bdde10000002fadeaf74100000032647209c10000002b4936c581000000242dfb81410000001d12c03d010000001d12c03d0100000015f784f8c100000015f784f8c10000000edc49b48100000000a5d32c010000002f7a3bc3c100000028b1ea158100000021e99867410000001b2146b9010000001b2146b9010000001458f50ac10000001458f50ac10000000d90a35c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,7],⟨[0],[1]⟩⟩,[(48594,.nested 7 8),(51406,.late 1 9)],0x10000003560a91381000000324a7b74410000002fa1ec49810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,15],⟨[0],[1]⟩⟩,[(47312,.nested 7 8),(52688,.late 1 9)],0x100000035988cf001000000326eaa92010000002fb52280010000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,31],⟨[0],[1]⟩⟩,[(47510,.nested 7 8),(52490,.late 1 9)],0x10000003395259401000000306e4e5a410000002db76556010000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,47],⟨[0],[1]⟩⟩,[(42567,.vote 7 8),(28717,.late 1 8),(28717,.late 1 9)],0x100000039c4cc9e010000003651f67641000000335999700100000033599970010000002cee66420100000026833314010000002017ffe6010000002017ffe60100000019acccb80100000019acccb8010000001341998a01000000066b332e010000000cd6665c0100000009a0ccc501000000066b332e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,63],⟨[0],[1]⟩⟩,[(43805,.vote 7 8),(28098,.late 1 8),(28098,.late 1 9)],0x10000003886062c010000003526379e81000000323e3e6001000000323e3e60010000002bf676940100000025aeaec8010000001f66e6fc010000001f66e6fc01000000191f1f3001000000191f1f300100000012d75764010000000647c7cc01000000096babb2010000000647c7cc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,95],⟨[0],[1]⟩⟩,[(24162,.vote 7 8),(25279,.gap 5 6),(25279,.late 1 8),(25279,.late 1 9)],0x100000030070bbd010000002cfde70bc10000002a6091e3010000002a6091e30100000024ba1809010000001f139e2f010000001c4061420100000013c6aa7b0100000010f36d8e010000001c4061420100000010f36d8e0100000005a679da010000000e2030a10100000005a679da01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,1],⟨[0],[]⟩⟩,[(32280,.height 9),(35809,.nested 7 8),(31911,.nested 8 9)],0x10000002612114941000000244993b6c1000000219248b801000000219248b8010000001d128026c10000001892b795810000001412ef04410000001412ef04410000000f932673010000000f932673010000000c137e1e810000000113ac82810000000a2b7ceb8100000000151d4601000000259361a541000000211e27b701000000211e27b7010000001ca8edc8c10000001833b3da8100000013be79ec4100000013be79ec410000000f493ffe010000000f493ffe010000000bd4264c8100000000e971f6810000000a01425f81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,2],⟨[0],[1]⟩⟩,[(41803,.nested 7 9),(7380,.nested 8 9),(50817,.late 1 10)],0x100000037c8c1b7e1000000382b17c0a1000000342a8c09c1000000316afa83410000002d1ce07381000000260f34dd410000001f018947010000001f0189470100000017f3ddb0c100000017f3ddb0c100000010e6321a8100000002cadaee010000000c68fae281000000005d7f8c0100000035fa1a78a100000032284e87c10000002b4962b781000000246a76e7410000001d8b8b17010000001d8b8b170100000016ac9f46c100000016ac9f46c10000000fcdb37681000000020fdbd6010000000badfbca81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,3],⟨[0],[1]⟩⟩,[(41939,.nested 7 9),(6663,.nested 8 9),(51397,.late 1 10)],0x100000038876df961000000361f343a4100000034d2647ba1000000321b22a4a10000002db848b121000000269e2ce6a10000001f84111c210000001f84111c210000001869f551a10000001869f551a1000000114fd98721000000031ba1f2210000000cf792ca81000000009fee62010000003163935f010000002a996ec58100000023cf4a2c010000001d052592810000001d05259281000000163b00f901000000163b00f9010000000f70dc5f8100000001dc932c810000000bb7b60681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,5],⟨[0],[1]⟩⟩,[(41980,.nested 7 9),(6630,.nested 8 9),(51390,.late 1 10)],0x100000038821e6a8100000034be57f8810000003215ff07c100000034cd5e2ac10000002db366ff4100000026996fd3c10000001f7f78a8410000001f7f78a8410000001865817cc10000001865817cc1000000114b8a514100000003179bfa410000000cf8ca1201000000009f12a801000000316337d1810000002a98c9fa0100000023ce5c22810000001d03ee4b010000001d03ee4b01000000163980738100000016398073810000000f6f129c0100000001da36ed010000000bbaa4c201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,7],⟨[0],[1]⟩⟩,[(42015,.nested 7 9),(6631,.nested 8 9),(51354,.late 1 10)],0x100000037c5e80b0100000034b0870b410000003208a81d010000003208a81d010000002da759ab81000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c01000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f6810000001d0926f681000000163d6f8801000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,15],⟨[0],[1]⟩⟩,[(33597,.nested 7 8),(32302,.nested 8 9),(34101,.late 1 10)],0x1000000255b6f22c1000000234f41b3e1000000218bcbf3c1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,127,31],⟨[0],[1]⟩⟩,[(32233,.nested 7 8),(32190,.nested 8 9),(35577,.late 1 10)],0x1000000264a3c8f0100000024275efaa100000022505ed40100000022505ed4010000001e568119010000001a5ca35e010000001795c2810100000015c947340100000012b5a71f8100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f41000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,47],⟨[0],[1]⟩⟩,[(11601,.vote 8 9),(40398,.late 1 8),(24001,.late 1 9),(24001,.late 1 10)],0x10000005aae5fa381000000555f8c758100000050cd3ab38100000050cd3ab38100000046ec15c3810000003d0af0d3810000003329d5a78100000032e08bef810000002948b0b7810000002948b0b7810000001f678bc7810000000f5b3b438100000011fe2ce881000000055d59260100000020631da2810000001930a5458100000011fe2ce881000000055d5926010000000907979401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,63],⟨[0],[1]⟩⟩,[(11772,.vote 7 9),(38810,.late 1 8),(24709,.late 1 9),(24709,.late 1 10)],0x10000005ab734ef81000000556b06960100000050dafbc38100000050dafbc38100000046fec297810000003d22896b81000000334650641100000033464fffa1000000296a16d3a1000000296a17be010000001f8dde92010000000dcea69b0100000013b86eae810000000585dc3e0100000018d886ad8100000011bf3ba0810000000585dc3e0100000008acb9dc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,95],⟨[0],[1]⟩⟩,[(11772,.vote 7 9),(38810,.late 1 8),(24709,.late 1 9),(24709,.late 1 10)],0x10000005ab7353c41000000556b06e2c100000050dafc104100000050dafc104100000046fec2e4410000003d2289b8410000003346506411000000334650ea01000000296a17be01000000296a16d3a10000001f8dde92010000000dcea69b0100000013b86eae810000000585dc3e0100000018d886ad8100000011bf3ba0810000000585dc3e0100000008acb9dc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,127],⟨[0],[1]⟩⟩,[(49934,.late 1 8),(25033,.late 1 9),(25033,.late 1 10)],0x1000000649534e0010000005e9413040100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a0010000000dfcffd70100000014f20ec481000000059866560100000014f20ec48100000005986656010000000b293f1401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,1],⟨[0],[]⟩⟩,[(47644,.height 10),(5229,.wait 8 9 8),(47127,.nested 9 10)],0x10000003d64296ec10000003ac201344100000036bffa3d8100000036bffa3d81000000301bcb0c4100000029779bdb0100000022d36ca9c100000022d36ca9c10000001c2f3d78810000001c2f3d7881000000159916a9a10000000ee6df1601000000124953ccc10000000c3abef28100000001826feec1000000001d953e010000003ca3df5bc1000000360e7ac981000000360e7ac9810000002f7916374100000028e3b1a501000000224e4d12c1000000224e4d12c10000001bb8e880810000001bb8e8808100000015318c50a10000000e8e1f5c0100000011ff5eb1c10000000bff94768100000001474572c1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,2],⟨[0],[1]⟩⟩,[(6842,.nested 8 10),(42622,.nested 9 10),(50536,.late 1 11)],0x10000003e3456dc010000003ea004f6010000003aa12f130100000037dd987f0100000033998b11010000002c91e70f01000000258a430d01000000258a430d010000001e829f0b010000001e829f0b01000000177afb0901000000107357070100000012763201810000000c633e610100000002640f0301000000003d5720010000003d114ea601000000393124530100000032482be1010000002b5f336f0100000024763afd0100000024763afd010000001d8d428b010000001d8d428b0100000016a44a19010000000fbb51a70100000011dcd831810000000be890210100000001e960c301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,3],⟨[0],[1]⟩⟩,[(5641,.nested 8 10),(43415,.nested 9 10),(50943,.late 1 11)],0x10000003e918980810000003c31e9ebe10000003aee5c278100000038309bb78100000033ddfe42810000002ccda05d8100000025bd42788100000025bd4278810000001eace493810000001eace49381000000179c86ae81000000108c28c981000000133fdc97c10000000cf93b9881000000026b6cff81000000006bf99a010000003866828b81000000318c2173810000002ab1c05b8100000023d75f438100000023d75f43810000001cfcfe2b810000001cfcfe2b8100000016229d13810000000f483bfb810000001231ec96c10000000c21486481000000019379cb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,5],⟨[0],[1]⟩⟩,[(5659,.nested 8 10),(43384,.nested 9 10),(50956,.late 1 11)],0x10000003e988b05210000003ad9e3f781000000383749ec010000003af4dac08100000033e43572410000002cd390240100000025c2ead5c100000025c2ead5c10000001eb24587810000001eb245878100000017a1a039410000001090faeb010000001340414d010000000cf9fdb001000000026fb04e81000000006d767601000000386413fc81000000318a29e9410000002ab03fd60100000023d655c2c100000023d655c2c10000001cfc6baf810000001cfc6baf810000001622819c410000000f48978901000000122e9926010000000c1f10c4010000000194c36281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,7],⟨[0],[1]⟩⟩,[(5668,.nested 8 10),(43399,.nested 9 10),(50933,.late 1 11)],0x10000003ddf8636810000003ad09ddfa1000000382e51c781000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab9753010000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,15],⟨[0],[1]⟩⟩,[(7375,.nested 8 10),(41255,.nested 9 10),(51370,.late 1 11)],0x10000003dbf94b9010000003aa9f4c3410000003801df9b010000003801df9b0100000032442a7d010000002de2498f8100000026c8c0410100000026c8c041010000001faf36f2810000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df781000000240739050100000024073905010000001d3c1412810000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,31],⟨[0],[1]⟩⟩,[(43822,.nested 9 10),(9688,.late 1 9),(46490,.late 1 11)],0x1000000405a58dc810000003cfad123c10000003a1314e6810000003a1314e68100000033cbd0f0810000002d848cfa8100000028df345281000000266c535d81000000215e7fe201000000215e7fe20100000019ddcb7181000000125d17010100000013db4041810000000d6fb8d901000000035bae20010000000098aa08010000002630372e810000001efbd7c2010000001efbd7c20100000017c7785581000000109318e901000000125d972d810000000c3e64c901000000022a5a1001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,47],⟨[0],[1]⟩⟩,[(41602,.nested 9 10),(11556,.late 1 9),(46842,.late 1 11)],0x100000042eb0c18810000003f69648b410000003c64445e810000003c64445e8100000035dd7ca4810000002f56b4ea81000000283b256bc10000002b230c43810000002372b50001000000211f95ed010000001bc25dbc810000001412067901000000145cff96810000000df746ff0100000004b157f201000000012bd5d00100000026195b21810000001efeeec60100000017e4826a8100000010ca160f01000000116f690e810000000b9f9b5f0100000002953d5801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,63],⟨[0],[1]⟩⟩,[(41687,.nested 9 10),(11580,.late 1 9),(46733,.late 1 11)],0x100000042676f78010000003ee71665a10000003be3164d010000003be3164d01000000355ebd22010000002eda63f701000000282458ef2100000028b96e85c1000000235f408801000000210aea2d810000001bb0bc2fc1000000140237d781000000144a5db0c10000000de727cc8100000004a52f27010000000120bc04010000001f0f36410100000017f10feac100000010d2e99481000000117887a6c10000000ba5afc48100000002969ce801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,95],⟨[0],[1]⟩⟩,[(41754,.nested 9 10),(11598,.late 1 9),(46648,.late 1 11)],0x100000041ea53e1810000003e6b0275410000003b67e56f810000003b67e56f8100000034e576fd810000002e63088b8100000028126068c1000000277d0d7b0100000020fa9f0901000000234feac0010000001ba2d6728100000013f5c22501000000143bcf7e810000000dda8d7b01000000049b998a0100000001180974010000001f1be2e20100000017fad34e8100000010d9c3bb01000000117fb7dc810000000baa7a93010000000297a49401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,127],⟨[0],[1]⟩⟩,[(41379,.nested 9 10),(11494,.late 1 9),(47126,.late 1 11)],0x1000000421749e4010000003e9238c1810000003b8a2830010000003b8a28300100000034fd067c010000002e6fe4c80100000027e2c3140100000027e2c314010000002155a160010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,255],⟨[0],[1]⟩⟩,[(202,.vote 9 10),(33266,.late 1 9),(33266,.late 1 10),(33266,.late 1 11)],0x10000006ea32b338100000068a5243941000000637becd181000000637becd1810000005854ae6f810000004d2d700d81000000420631ab81000000420631ab8100000036def3498100000036def349810000002bb7b4e781000000217e6663010000001a0ee77701000000129f688b010000001296bd4e01000000076f7eec010000001296bd4e01000000076f7eec01000000076f7eec01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,383],⟨[0],[1]⟩⟩,[(2025,.height 10),(50000,.late 1 10),(47975,.late 1 11)],0x1000000737be760010000006d99e60261000000684ee18001000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,511],⟨[0],[1]⟩⟩,[(5268,.height 10),(50000,.late 1 10),(44732,.late 1 11)],0x1000000743aa380010000006e8a7b8781000000690d9da001000000690d9da0010000005de097c00100000052b391e00100000047868c000100000047868c00010000003c598620010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,767],⟨[0],[1]⟩⟩,[(9680,.height 10),(50000,.late 1 9),(40320,.late 1 11)],0x10000006fc23ac0010000006a55e44201000000649534e001000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,255,1023],⟨[0],[1]⟩⟩,[(8987,.height 4),(6750,.height 10),(8987,.nested 0 1),(75275,.late 1 11)],0x100000067aecd4681000000682f5382610000006005ba5d010000005e037cdb0100000055d9da91010000004badfac501000000402b474d01000000422d84cf01000000370086420100000037008642010000002dd5c5370100000024ab042c0100000024ab042c010000001b804321010000001b804321010000001255821601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,383],⟨[0],[1]⟩⟩,[(50000,.late 1 8),(50000,.late 1 10)],0x1000000684ee18001000000624dbfa4010000005d21dba0010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc42001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,127,511],⟨[0],[1]⟩⟩,[(3815,.height 7),(10259,.nested 0 1),(85926,.late 1 10)],0x100000060c99a6801000000615c5e5cc1000000599fdf97810000005754d945810000004f985ce0810000004590da29810000003b895772810000003b895772810000003181d4bb810000003181d4bb81000000277a5204810000001ccf1676010000001da96240010000001334b9a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,1],⟨[0],[]⟩⟩,[(50305,.height 9),(49695,.nested 8 9)],0x10000003f3b0f54410000003c742acdc10000003838603e010000003838603e010000003135b127c10000002a33021181000000233052fb41000000233052fb410000001c2da3e5010000001c2da3e501000000152af4cec10000000e2845b8810000000022e78c010000003e7b15d2410000003789da82010000003789da820100000030989f31c100000029a763e18100000022b628914100000022b62891410000001bc4ed41010000001bc4ed410100000014d3b1f0c10000000de276a081000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,2],⟨[0],[1]⟩⟩,[(49078,.nested 8 9),(50922,.late 1 10)],0x10000003c8b3dc9410000003cea15fcc100000038e8e6ac01000000362ad5ab0100000031d8fa4d810000002ac90def0100000023b921908100000023b92190810000001ca93532010000001ca9353201000000159948d3810000000e895c7501000000006983b8010000003aa5c188c100000036d95414010000002ffe2991810000002922ff0f010000002247d48c810000002247d48c810000001b6caa0a010000001b6caa0a0100000014917f87810000000db6550501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,3],⟨[0],[1]⟩⟩,[(48493,.nested 8 9),(51507,.late 1 10)],0x10000003d499fe2610000003adf517d210000003990455a0100000036da92ae810000003273cb7b410000002b57519c81000000243ad7bdc1000000243ad7bdc10000001d1e5ddf010000001d1e5ddf010000001601e400410000000ee56a218100000000ac7664010000003631f566010000002f6bb6b94100000028a5780c8100000021df395fc100000021df395fc10000001b18fab3010000001b18fab3010000001452bc06410000000d8c7d5981000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,7,15,15,31,127,255,5],⟨[0],[1]⟩⟩,[(48496,.nested 8 9),(51504,.late 1 10)],0x10000003d48a5f201000000398387460100000036d9abf801000000398f69a0010000003273003c010000002b5696d801000000243a2d7401000000243a2d74010000001d1dc410010000001d1dc4100100000016015aac010000000ee4f1480100000000ac1e80010000003632d120010000002f6c76fc0100000028a61cd80100000021dfc2b40100000021dfc2b4010000001b196890010000001b1968900100000014530e6c010000000d8cb44801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,7],⟨[0],[1]⟩⟩,[(48527,.nested 8 9),(51473,.late 1 10)],0x10000003c910372810000003979ce2d2100000036d05bef8100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,15],⟨[0],[1]⟩⟩,[(48594,.nested 8 9),(51406,.late 1 10)],0x10000003b1f65dd810000003809383e410000003560a913810000003560a913810000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,31],⟨[0],[1]⟩⟩,[(47323,.nested 8 9),(52677,.late 1 10)],0x10000003b075ce94100000037dda5d4610000003524430a410000003524430a410000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,47],⟨[0],[1]⟩⟩,[(47374,.nested 8 9),(52626,.late 1 10)],0x10000003a13d5c58100000036eae760c10000003432316f810000003432316f810000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,63],⟨[0],[1]⟩⟩,[(47510,.nested 8 9),(52490,.late 1 10)],0x10000003972e5d201000000364c0e9841000000339525940100000033952594010000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,95],⟨[0],[1]⟩⟩,[(45150,.nested 8 9),(54850,.late 1 10)],0x10000003c48000a8100000038fce213c10000003626baa4810000003626baa4810000003005753e8100000029e42fd88100000023f8bd224100000023574513010000001d35ffad010000001fbbdfea010000001857aa658100000010f374e101000000022b09d801000000193ac2620100000012ec11c9810000000c9d613101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,127],⟨[0],[1]⟩⟩,[(45283,.nested 8 9),(54717,.late 1 10)],0x10000003bacca27810000003863b78da1000000358f52e081000000358f52e0810000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,255],⟨[0],[1]⟩⟩,[(10764,.vote 8 9),(44618,.late 1 9),(44618,.late 1 10)],0x1000000608c08b0010000005b305bcc810000005692f8b4010000005692f8b4010000004c99e8b80100000042a0d8bc0100000038a7c8c00100000038a7c8c0010000002eaeb8c4010000002eaeb8c40100000024b5a8c8010000001abc98cc0100000009f90ffc0100000009f90ffc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,31,127,255,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,47],⟨[0],[1]⟩⟩,[(10536,.vote 4 5),(27527,.nested 4 5),(13764,.successor 5),(48173,.late 1 7)],0x100000028c349b74100000025dece236100000023610c204100000023610c20410000001dfece89410000001aeb3eef810000000b8967c701000000133a3aa32100000007b0e6160100000007b0e26c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,15,63],⟨[0],[1]⟩⟩,[(9354,.height 0),(55824,.vote 4 5),(34821,.late 1 7)],0x10000001f21e4f8010000001f21e3c7210000001b3da859010000001b3da8590100000017596bba0100000013752f1b010000000bacb5dd010000000bacb5dd0100000007c8793e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,1],⟨[0],[]⟩⟩,[(23264,.height 6),(66396,.vote 5 6),(10340,.nested 5 6)],0x10000001438caca0100000013a4e0940100000011553f0f0100000011553f0f010000000e71b354010000000b8e27990100000008aa9bde0100000002e384680100000008aab92a010000000738efa3010000000738efa30100000005c7261c0100000004555c950100000002e3930e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,2],⟨[0],[1]⟩⟩,[(49364,.nested 5 6),(50636,.late 1 7)],0x10000002710ce4c8100000027792921810000002379b76f0100000020b78f11010000001c6fee1c01000000156624c9010000000e5c5b76010000000048c8d001000000265605e181000000227af897010000001b9593ac0100000014b02ec1010000000dcac9d601000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,7,15,31,3],⟨[0],[1]⟩⟩,[(47341,.nested 5 6),(52659,.late 1 7)],0x10000002920f2762100000026a0d030e1000000253a465dc100000022950e72410000001e05145f0100000016cfe260410000000f9ab0618100000001304c640100000021113affc10000001a742f330100000013d72366410000000d3a179981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,5],⟨[0],[1]⟩⟩,[(47349,.nested 5 6),(52651,.late 1 7)],0x1000000291edbcb21000000254c35b82100000022932b0c4100000025388043c10000001e037a370100000016ce742a410000000f996e1d81000000012f6204010000002112a935c10000001a75542b0100000013d7ff20410000000d3aaa1581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,7],⟨[0],[1]⟩⟩,[(47458,.nested 5 6),(52542,.late 1 7)],0x10000002858add881000000253109ff41000000227970be81000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,1],⟨[0],[]⟩⟩,[(26035,.height 7),(21297,.vote 5 6),(13774,.vote 5 7),(14992,.vote 6 7),(8536,.nested 5 6),(15365,.nested 6 7)],0x10000001baa590e010000001ace8cbe81000000185394dd41000000185394dd4100000014fcd0ac8100000011e31a5dc10000000e4f484b010000000727a42581000000098a2b50010000000727a07c0100000002628ad4010000000fbda2ea010000000d982423410000000d982423410000000b72a55c81000000098a3477c10000000727a7cf0100000002628e7d810000000393d03e0100000002628ad401000000000000000,0x6000,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,2],⟨[0],[1]⟩⟩,[(2744,.vote 6 7),(34310,.nested 5 6),(31291,.nested 6 7),(31655,.late 1 8)],0x10000001b709db2610000001bb9903f610000001936acd9c100000017770dc94100000014cd352c81000000115924fbc10000000bfa45d201000000013c877e810000000e95225f8100000009bfb2ed010000000014d408010000001b516c176100000018d8f2b5c10000001479e50c8100000011103edfc10000000bbbc9ba010000000112df6e810000000e61104b8100000009960add01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,3],⟨[0],[1]⟩⟩,[(34574,.nested 5 6),(32179,.nested 6 7),(33246,.late 1 8)],0x10000001d1c98af610000001b90a47b410000001abea9f8c100000018f256f4410000001621537c81000000127b47e2c10000000ce6a6840100000001bd63c6810000000f1605fa810000000a23089d01000000003d0de20100000019abeb7fc1000000152d1bf48100000011a5974bc10000000c2f7cde0100000001434802810000000e7d63458100000009a8ecd901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,5],⟨[0],[1]⟩⟩,[(34565,.nested 5 6),(32186,.nested 6 7),(33249,.late 1 8)],0x10000001d1db73ec10000001aab8751a100000018f35922010000001abfc5c90100000016224c8281000000127c0da3c10000000ce759f58100000001bdf299010000000f147c4d410000000a21eea181000000003cd34a0100000019ae0efc01000000152eff5a8100000011a72a20c10000000c30e0178100000001444c05010000000e7c6c144100000009a8480d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,7],⟨[0],[1]⟩⟩,[(34601,.nested 5 6),(32212,.nested 6 7),(33187,.late 1 8)],0x10000001c96c4bc810000001a98a3f26100000018e147e38100000018e147e381000000161230f981000000126dca84410000000cda6b698100000001b3ad34010000000f0bc26a410000000a1a6faf810000000037ca3a01000000153308118100000011aa86b9410000000c330cbb81000000014418c0010000000e8048d94100000009aadb3b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,15,15],⟨[0],[1]⟩⟩,[(7335,.vote 6 7),(32409,.nested 5 6),(29128,.nested 6 7),(31128,.late 1 8)],0x10000001a19970f81000000183b1c8e81000000169f02c781000000169f02c78100000013246e7f810000001161ffd4410000000c2f45ef8100000001c9d226010000000eb335f54100000009f2f44381000000007270e0010000000fd174c4410000000ad7f34f8100000000e4f066010000000d951bc541000000090e128381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,15,31],⟨[0],[1]⟩⟩,[(36928,.vote 5 6),(14116,.vote 6 7),(10879,.nested 5 6),(24478,.late 1 7),(13599,.late 1 8)],0x10000002342660e8100000020f91ad4a10000001f0101c7810000001f0101c7810000001abf9d808100000016cc0944c1000000123cd4f281000000091e6c4e010000000aa377f261000000079955ad21000000030a241a01000000091e68a481000000030a241a01000000030a207081000000000000000,0x40,5⟩,
  ⟨⟨[0,0,1,7,15,31,15,63],⟨[0],[1]⟩⟩,[(58761,.vote 5 6),(22048,.vote 6 7),(9595,.late 1 7),(9595,.late 1 8)],0x1000000134d45d20100000012264c0bc100000011283e100100000011283e10010000000f03364e010000000cde2e8c010000000ab926ca01000000066f174601000000044a0f840100000003378ba301000000022507c201000000022507c201000000000000000,0x180000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,15,79],⟨[0],[1]⟩⟩,[(49608,.nested 5 6),(10086,.successor 6),(40306,.late 1 8)],0x1000000239b381801000000212fa99f410000001f1a0e22010000001f1a0e22010000001a98e42c01000000189b1d3e010000001196904001000000038d764401000000238ae94a0100000019c4cdbd0100000006c133c80100000014ca5c6a010000000ddc3d9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,15,95],⟨[0],[1]⟩⟩,[(49620,.nested 5 6),(11547,.successor 6),(38833,.late 1 8)],0x1000000229cd124010000002047e702a10000001e45cbc1010000001e45cbc10100000019eec65e01000000184506ab010000001140bb9801000000033825720100000022ef3a8d8100000018f405408100000006195144010000000ddd195601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,15,127],⟨[0],[1]⟩⟩,[(49681,.nested 5 6),(15129,.successor 6),(35191,.late 1 8)],0x10000002023dbc9810000001e06ed23e10000001c350934810000001c350934810000001846369f81000000176b94c641000000106891758100000002628ad4010000001dca1b5341000000149b65b581000000047bf4f401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,1],⟨[0],[]⟩⟩,[(25569,.height 7),(16727,.vote 5 6),(34231,.vote 6 7),(8383,.nested 5 6),(15090,.nested 6 7)],0x10000001aefa15f410000001a17c4244100000017a829cec100000017a829cec10000001460b23e4100000011193aadc10000000e0db8d8810000000706de410100000005db03dd2100000002579cfa010000000f39907d410000000d1de769c10000000d1de769c10000000b023e564100000008e69542c10000000706e1ea810000000257a44d010000000257995081000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,2],⟨[0],[1]⟩⟩,[(33472,.nested 5 6),(32790,.nested 6 7),(33738,.late 1 8)],0x10000001cde50c6c10000001d220c7a410000001a78dcb58100000018a3cc248100000015c913ef0100000011194b28810000000d58eb7201000000021a87c50100000009c698100100000000363eb8010000001c12d2e2410000001984c2798100000014f0190f01000000105b6fa4810000000cb62f4a0100000001ae0a5501000000095a1aa001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,3],⟨[0],[1]⟩⟩,[(33621,.nested 5 6),(32309,.nested 6 7),(34070,.late 1 8)],0x10000001d3e713c610000001ba64990010000001aca546c0100000018fc25548100000016147cbe41000000115ea510810000000d99474681000000024ca423810000000a2e4ab1810000000064c3e6010000001904e2e10100000014816d26410000000ffdf76b810000000c6afb948100000001831c57810000000964c2e581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,5],⟨[0],[1]⟩⟩,[(33647,.nested 5 6),(32311,.nested 6 7),(34042,.late 1 8)],0x10000001d35180c210000001ab6452dc100000018f39763810000001ac1cdce01000000160cbf8ac10000001157b147810000000d934c83810000000247dcfe810000000a2cb7dc8100000000630c7201000000190415cd0100000014808dc2c10000000ffd05b8810000000c6a272d810000000181c41a8100000009669ef881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,7],⟨[0],[1]⟩⟩,[(19188,.vote 5 6),(21767,.nested 5 6),(28805,.nested 6 7),(30240,.late 1 8)],0x10000001b1fd13001000000194efd040100000017bea4d00100000017bea4d001000000152b7ff7c100000010fc4c10010000000d68c8b98100000003d2ffc78100000006b91eb08100000000521c820100000013e30defc10000000fdce849010000000c72733381000000032ec6c3810000000614e5ac81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,15],⟨[0],[1]⟩⟩,[(21622,.vote 5 6),(20020,.vote 6 7),(3414,.nested 5 6),(14675,.nested 6 7),(10662,.late 1 6),(29605,.late 1 8)],0x100000025ed866d810000002382916c61000000216d7a1c81000000216d7a1c810000001ced6dcb8100000018d65834c10000001405c062010000000a02e3da810000000857b7c64100000003564d2c010000000d284a1ac10000000a02d8de010000000356498281000000035645d901000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,31],⟨[0],[1]⟩⟩,[(28159,.vote 5 6),(42911,.vote 6 7),(2412,.nested 5 6),(4342,.nested 6 7),(22176,.late 1 8)],0x100000017b48f0681000000165faf2a81000000153a192681000000153a19268100000012bfa3468100000010452d66810000000dfb06780100000008a57cd501000000055582500100000003fc783c0100000002059dc40100000000ac8c5d0100000000ac850a01000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,1],⟨[0],[]⟩⟩,[(47062,.height 8),(8469,.gap 6 7),(44468,.nested 7 8)],0x100000030910fc5010000002e14f117010000002a108c0c010000002a108c0c0100000023900853010000001d0f849a01000000168f00e101000000100e7d2801000000113f12ca010000000bb0dbe001000000030d75b60100000000946e0c010000002d60b28301000000272a65d001000000272a65d00100000020f4191d010000001abdcc6a0100000014877fb7010000000e513304010000000fcbffac010000000a87ffc80100000001e4999e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,2],⟨[0],[1]⟩⟩,[(8632,.wait 6 7 6),(44989,.nested 7 8),(46378,.late 1 9)],0x10000002cd9c811e10000002d355b3881000000298d936e81000000270a00cb01000000231ce77ec10000001cac3b8f010000001652b9e8410000000fcae3af8100000010bc9a85410000000b42e53d8100000002bb373e01000000004f7aae010000002b80387b8100000028002e088100000021b73f6fc10000001b6e50d701000000153c8c87410000000edc73a5810000000ff5e7d2410000000aa3efe181000000021c41e201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,3],⟨[0],[1]⟩⟩,[(7856,.wait 6 7 6),(44821,.nested 7 8),(47323,.late 1 9)],0x10000002ddc453fe10000002ba52552a10000002a7339cc8100000027f20e650100000023e8b817c10000001d5e36630100000016e8c9d841000000104932f981000000118c6652410000000be2a7ad81000000030a053c01000000008f2a640100000027a765d88100000021647955c10000001b218cd30100000014f3b57a410000000e9bb3cd8100000010267c58410000000ac452e58100000001ebb07401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,5],⟨[0],[1]⟩⟩,[(7826,.wait 6 7 6),(44848,.nested 7 8),(47326,.late 1 9)],0x10000002dd8f483010000002a611a5bc100000027ee8ef7010000002a701d3f0100000023e55421010000001d5a8b030100000016e4c272c10000001044f8c701000000118e702c010000000be38e64010000000305656f81000000008dcad40100000027ab271b0100000021674367010000001b235fb30100000014f47c8cc10000000e9b984b01000000102bf51a010000000ac7f8bc0100000001e9cfc781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,7],⟨[0],[1]⟩⟩,[(7840,.wait 6 7 6),(44885,.nested 7 8),(47275,.late 1 9)],0x10000002d264a9e010000002a4f9cb8e100000027ddbe2d0100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,15],⟨[0],[1]⟩⟩,[(9126,.wait 6 7 6),(43235,.nested 7 8),(47639,.late 1 9)],0x10000002d1a695b610000002a3e2319c100000027c772e66100000027c772e66100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,31],⟨[0],[1]⟩⟩,[(21335,.vote 7 8),(12750,.wait 6 7 6),(23413,.nested 7 8),(2572,.late 1 7),(39931,.late 1 9)],0x1000000299846bd81000000270af2f1e100000024d841788100000024d841788100000020183c33810000001b5836ee810000001761df8b810000001275b57e810000000ec4851c410000000b13670981000000093aea4fa100000003b12ae4010000000c4e5edf81000000093aca4481000000058999e24100000003b111418100000003b12a2881000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,1],⟨[0],[]⟩⟩,[(31662,.height 9),(8196,.vote 7 8),(6414,.gap 6 8),(23508,.nested 7 8),(30219,.nested 8 9)],0x10000002420eebee10000002270a576610000001fbeeeb0a10000001fbeeeb0a10000001b5ceea26100000016faee94210000001298ee85e10000000edf12e6a10000000e0e0b3e410000000b0bb1290100000004cac9ec2100000002666b42810000000a6727940100000007368fba010000000214267801000000005291b20100000022318492e10000001df8cd5da10000001df8cd5da100000019c016286100000015875ef321000000114ea7bde10000000dbe14f7a10000000ced0d4f410000000a13fc130100000003fc5daf2100000001c147de81000000096f727e0100000006916c5601000000016f031401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,2],⟨[0],[1]⟩⟩,[(8793,.gap 6 8),(25551,.nested 7 8),(32321,.nested 8 9),(33335,.late 1 10)],0x1000000239255ec8100000023d3e08ac10000002133615ea10000001f650655210000001c927b04e100000017f194ab210000001350ae51610000000f66893ee10000000d75630b010000000a86cfd38100000004b739fce100000001cea447810000000bbfe4c081000000079797d081000000026b2ebe01000000003a0584010000002277bf72c10000001ff44308a10000001b705f70e100000016ec7bd92100000012689841610000000e9b75f0e10000000caa4fbd0100000009d8bf478100000004262c32e1000000015a993f810000000b11d4348100000007238cc88100000001f723b601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,3],⟨[0],[1]⟩⟩,[(5572,.gap 6 8),(27898,.nested 7 8),(32356,.nested 8 9),(34174,.late 1 10)],0x1000000241a8c87810000002280f6a3c100000021a3f716010000001fd51be0010000001ceacfa1010000001831a82c01000000137880b7010000000f86e405810000000f73ec10810000000c21b9eb0100000004857f9481000000025f2a92010000000b812a6701000000089b795b01000000020ee2d001000000006806dc010000001f67d15c010000001ae2ad5501000000165d894e0100000011d86547010000000e1acc03810000000e07d40e810000000ae9a5570100000003816e6e81000000018f1cda010000000a4915d30100000007cb6ba301000000013ed51801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,5],⟨[0],[1]⟩⟩,[(6832,.gap 6 8),(27567,.nested 7 8),(31912,.nested 8 9),(33689,.late 1 10)],0x10000002392df40c1000000211ae6c1610000001f5ce556c100000021256692c10000001c7d4c59c100000017d53220c1000000132d17e7c10000000f4a2a5e010000000e78a548410000000b592ece81000000046f9c8d8100000002058f1e010000000bf2a5ea81000000087f1b648100000002524aac010000000065ae46010000001ef62811c10000001a80e4fbc1000000160ba1e5c100000011965ecfc10000000de64869010000000d14c353410000000a2823fc81000000037168de81000000013a3292010000000ac19b188100000007b3bed8810000000186ee2001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,7],⟨[0],[1]⟩⟩,[(6835,.gap 6 8),(27582,.nested 7 8),(31928,.nested 8 9),(33655,.late 1 10)],0x10000002313b4ee81000000210e6288e10000001f50d459810000001f50d459810000001c7251ae8100000017cb132f810000001323d4b0810000000f41de58010000000e70501a810000000b51e6cb010000000468d10d0100000001fff392010000000beb7b3301000000087a753501000000024cbdc6010000000062d1da010000001a84386c81000000160e62da8100000011988d48810000000de7ffdd010000000d16719f810000000a29713d010000000371c46c01000000013a4fde010000000ac305a50100000007b4d1810100000001871a1201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,15],⟨[0],[1]⟩⟩,[(6846,.gap 6 8),(27630,.nested 7 8),(31959,.nested 8 9),(33565,.late 1 10)],0x1000000220c5a69e100000020086a2c010000001e4c0d02e10000001e4c0d02e10000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,31],⟨[0],[1]⟩⟩,[(8787,.gap 6 8),(24482,.nested 7 8),(31882,.nested 8 9),(34849,.late 1 10)],0x100000023841f9e41000000216c72c2e10000001f9f15eb410000001f9f15eb410000001bba0c384100000017d502854100000014d40281c100000010e03004810000000ec33f2ec10000000ba4ad96c100000005f3d10bc100000002ab1ae0c10000000ca9ca1241000000082aa2a3010000000348b62b0100000000a9c5ea01000000124e11ca010000000e91fae0c10000000c92316c0100000009c882c901000000044b6242c10000000178b5fd010000000ac4ae730100000006d716cf0100000001f6cbd201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,63],⟨[0],[1]⟩⟩,[(21894,.vote 7 8),(14757,.vote 8 9),(11017,.nested 8 9),(13772,.late 1 7),(13772,.late 1 8),(24789,.late 1 10)],0x1000000367c1f9ac10000003357b22ee100000030a2dd43c100000030a2dd43c10000002ac99aecc100000024f05895c10000001f17163ec10000001a2a3becc10000001678982f41000000127827b7010000000f6425ac61000000093c13db810000000dda2e440100000007b219b40100000007b219b40100000003140a48010000000f6417f0c1000000093c08df0100000007b20bf8610000000313ff4b8100000007b219b40100000003140a480100000003140a4801000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,95],⟨[0],[1]⟩⟩,[(7506,.vote 6 7),(26665,.vote 7 8),(17079,.vote 8 9),(10833,.nested 7 8),(24375,.late 1 9),(13542,.late 1 10)],0x10000002b138161c100000028ccabc3e100000026d6b0fac100000026d6b0fac10000002299e093c10000001e5d102cc10000001a203fc5c10000001630eb2f8100000016189071c100000012293bdb810000000a9813fe010000000914a36c010000000aed9d93410000000791251e61000000048a51b6010000000306e124010000000b807c73c10000000914986f810000000306e124010000000306d62781000000000000000,0x340,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,127],⟨[0],[1]⟩⟩,[(9332,.vote 6 7),(27874,.vote 7 8),(17772,.vote 8 9),(10005,.nested 7 8),(22511,.late 1 9),(12506,.late 1 10)],0x100000028960a76c1000000267bc8846100000024ac324bc100000024ac324bc100000020c25a20c10000001cd881f5c100000018eea9cac1000000154c6153810000001467e448c100000010c59bd18100000009c898c2010000000862cc14010000000a5c57a24100000006fd03f9e10000000431660a0100000002cb995c010000000862cfbd8100000002cb995c0100000002cb9d0581000000000000000,0x1c0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,191],⟨[0],[1]⟩⟩,[(46857,.vote 6 7),(14661,.vote 8 9),(66,.both 6 7),(71,.late 1 9),(38345,.late 1 10)],0x10000002f2e58cde10000002cdfd797e10000002ae3419de10000002ae3419de100000026982a6de1000000224d133de10000001e021f958100000019b7c108b100000015a5149c81000000115c045a210000000d3b0b2aa10000000d30e88681000000156a5a38c10000000cd7adc441000000089a3a0c8100000008921e5601000000000a255e910000000004100a0100000000040ddb41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,1],⟨[0],[]⟩⟩,[(47613,.height 10),(5303,.wait 8 9 8),(47083,.nested 9 10)],0x10000003d6959e4810000003ac7d2cc0100000036c65e514100000036c65e5141000000302362be010000002980672ac100000022dd6b97810000001c4d69a5c10000001c30f33381000000159c32d961000000159c32d9610000000eeafc0d01000000184b60a50100000012401d66c100000012401d66c10000000c34da288100000001888e7441000000001e53ac010000003ca43a0681000000361068494100000036106849410000002f7c968c0100000028e8c4cec10000002254f311810000001bd41af5c10000001bb7a4838100000015320dff6100000015320dff610000000e9001090100000017f065a10100000011f44c38c100000011f44c38c10000000bf832d081000000014be71c41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,2],⟨[0],[1]⟩⟩,[(6628,.nested 8 10),(42841,.nested 9 10),(50531,.late 1 11)],0x10000003e22d55a610000003e8eae04a10000003a8fdfec0100000037cc37088100000033885761410000002c80ced6810000002579464bc10000001e71bdc1010000001e71bdc101000000176a353641000000176a3536410000001062acab8100000018a6c23301000000128c42cf41000000128c42cf410000000c71c36b8100000002539b9601000000003cc4a4010000003d03afdaa10000003923441401000000323a1ddb410000002b50f7a2810000002467d169c10000001d7eab31010000001d7eab3101000000169584f841000000169584f8410000000fac5ebf8100000017f074470100000011f457354100000011f45735410000000bf83a238100000001da124e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,3],⟨[0],[1]⟩⟩,[(5229,.nested 8 10),(44212,.nested 9 10),(50559,.late 1 11)],0x10000003dcb15f9610000003b72bdef210000003a37068f810000003773c43601000000332ee435c10000002c26c1dc01000000251e9f82410000001e167d28810000001e167d2881000000170e5acec1000000170e5acec1000000100638750100000019747ea80100000013275d3b0100000013275d3b010000000cda3bce0100000001f5f3c181000000003ff8f40100000038b730d78100000031cf0af7c10000002ae6e5180100000023febf38410000001d169958810000001d16995881000000162e7378c1000000162e7378c10000000f464d990100000018b493cc0100000012876ed90100000012876ed9010000000c5a49e601000000017601d981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,5],⟨[0],[1]⟩⟩,[(5839,.nested 8 10),(43099,.nested 9 10),(51061,.late 1 11)],0x10000003ed39af4410000003b13b6d9a1000000386fb8f1810000003b2bc940810000003418e32a010000002d05fd138100000025f316fd010000001ee030e6810000001ee030e68100000017cd4ad00100000017cd4ad00100000010ba64b9810000001981cc6b01000000133fb7f8c1000000133fb7f8c10000000cfda386810000000294988c8100000000797aa2010000003852e97481000000317cc0af010000002aa697e98100000023d06f24010000001cfa465e810000001cfa465e8100000016241d990100000016241d99010000000f4df4d38100000018155c850100000012100563c100000012100563c10000000c0aae428100000001a1a34881000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,7],⟨[0],[1]⟩⟩,[(5848,.nested 8 10),(43113,.nested 9 10),(51039,.late 1 11)],0x10000003e1b67cd810000003b0ade58e100000038672b008100000038672b008100000034112078410000002cfeb1668100000025ec4254c10000001ed9d343010000001ed9d3430100000017c764314100000017c764314100000010b4f51f81000000197c139301000000133ac88b41000000133ac88b410000000cf97d8381000000029016fc010000000076e774010000003183277a410000002aac2c228100000023d530cac10000001cfe3573010000001cfe35730100000016273a1b4100000016273a1b410000000f503ec38100000018175d3701000000121185e941000000121185e9410000000c0bae9b8100000001a2481401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,15],⟨[0],[1]⟩⟩,[(6367,.wait 8 9 8),(45870,.nested 9 10),(47763,.late 1 11)],0x10000003907badec100000036298caaa100000033b13835c100000033b13835c10000002e5ab58cc10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,31],⟨[0],[1]⟩⟩,[(7655,.wait 8 9 8),(44973,.nested 9 10),(47372,.late 1 11)],0x100000037d509724100000034fcddd9c10000003289b68e410000003289b68e410000002d3e63aa4100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,63],⟨[0],[1]⟩⟩,[(41748,.nested 9 10),(11470,.late 1 9),(46783,.late 1 11)],0x100000042507eaa810000003ed111b2a10000003bcddcf3810000003bcddcf381000000354b3b3c810000002ec89985810000002845f7ce81000000235179eb8100000020fc442d810000001ba43d55810000001ba43d558100000013f700bf810000001ab46a1201000000144f564601000000144f5646010000000dea427a01000000049c87938100000001201ae2010000001f050e280100000017e7df030100000017e7df030100000010caafde010000001754196c01000000117f131101000000117f1311010000000baa0cb6010000000290519401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,95],⟨[0],[1]⟩⟩,[(41518,.nested 9 10),(10280,.late 1 9),(48202,.late 1 11)],0x100000041e1ee39010000003e5efc20410000003b58bf43010000003b58bf430100000034cf904d010000002e4661570100000027bd326101000000209f888dc10000002385eee0010000001bd3ca2f810000001981deba810000001421a57f0100000018c82eb7c100000015228d518100000012d0a1dc810000000e9685990100000004bd5c1e01000000017e7628010000001e17e062010000001724f6c58100000010320d2901000000116665ed810000000b99994901000000024c39f001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,127],⟨[0],[1]⟩⟩,[(17264,.vote 9 10),(27579,.late 1 9),(27579,.late 1 10),(27579,.late 1 11)],0x10000005d962b75a1000000589e64844100000054570b92a100000054570b92a10000004b17ebafa100000041d8cbcca10000003899abe9a10000002f00e21741000000300972f90100000026ca531601000000270a86a2010000001ea243a1010000001e98a24c010000001868217c0100000018782e5f01000000124e191d010000000f69352501000000062a154201000000148c46dc010000000f69352501000000093f1fe301000000062a154201000000062a154201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,191],⟨[0],[1]⟩⟩,[(16870,.vote 9 10),(300,.wait 6 7 6),(27610,.late 1 9),(27610,.late 1 10),(27610,.late 1 11)],0x10000005dad88f1d100000058b4540a91000000546bbfe7d1000000546bbfe7d10000004b29f6ddd100000041e82dd3d100000038a732e4510000002f10b929b1000000303aef6e010000002701bba80100000026d6ddd4010000001e995679010000001e91d60101000000185c509501000000186d67888100000012419fc1010000000f6da46601000000062bdb5c0100000014a81864810000000f6da4660100000009548fc701000000062bdb5c01000000062bdb5c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,255],⟨[0],[1]⟩⟩,[(14434,.vote 9 10),(28522,.late 1 9),(28522,.late 1 10),(28522,.late 1 11)],0x100000060740efe010000005b50cbc4c100000056e3fee40100000056e3fee4010000004d53eeca0100000043c3deb0010000003a33ce96010000003052245901000000316fbfd38100000027dfafb98100000027dfafb9810000001f1ba0f7010000001f1ba0f70100000018bb963b0100000018bb963b01000000125b8b7f010000000ff01ad60100000006600abc010000000ff01ad60100000006600abc0100000006600abc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,319],⟨[0],[1]⟩⟩,[(2984,.vote 9 10),(48508,.late 1 10),(48508,.late 1 11)],0x10000006d6c9e780100000067995ad3010000006294f810010000006294f8100100000057bd51a8010000004ce5ab4001000000420e04d80100000037365e70010000003a5386b4010000002f7be04c010000002f7be04c0100000024798a28010000002c5eb8080100000024cee9a00100000024cee9a0010000001b9b2f38010000001043799c010000000ad7a6680100000015af4cd0010000001043799c010000001043799c010000000ad7a66801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,383],⟨[0],[1]⟩⟩,[(3499,.height 10),(50000,.late 1 10),(46501,.late 1 11)],0x100000073d299fa210000006e0740e34100000068a5941a2100000068a5941a210000005d788e3a21000000524b885a21000000471e827a210000003c11ff94010000003b9aca0001000000306dc42001000000312c8040010000002540be4001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,447],⟨[0],[1]⟩⟩,[(4341,.height 10),(50000,.late 1 10),(45659,.late 1 11)],0x10000007404249b610000006e45bcd64100000068d71ebb6100000068d71ebb610000005daa18db61000000527d12fb6100000047500d1b610000003c11ff94010000003c59862001000000312c804001000000306dc420010000002540be4001000000312c804001000000271d9490010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,511],⟨[0],[1]⟩⟩,[(6292,.height 10),(50000,.late 1 10),(43708,.late 1 11)],0x10000007476dee8610000006ed6746fe10000006949d908610000006949d908610000005e1cd3286100000052efcd486100000047c2c768610000003cab4476d10000003c59862001000000312c804001000000312c8040010000002540be4001000000324a9a7001000000271d949001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,767],⟨[0],[1]⟩⟩,[(56131,.vote 8 9),(167,.wait 8 9 8),(43702,.late 1 11)],0x10000003a893a3f2100000037e97850e100000035a6e73d2100000035a6e73d2100000030c4943b210000002be241392100000026ffee3721000000221e0df0410000002222625a210000001d408213410000001d408213410000001862f636410000001858827601000000137af69901000000137af699010000000e9d6abc0100000009d98d848100000009c4a60401000000000a73c041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,255,1023],⟨[0],[1]⟩⟩,[(8973,.height 6),(6896,.height 10),(8973,.nested 0 1),(75157,.late 1 11)],0x100000069bfb28f010000006a40086f21000000621538c2810000006013c8548100000057e8f26c810000004dbcac1681000000439065c08100000039e7665821000000370554ba010000002dd9c69b010000003030c9c60100000024ae387c01000000305b93248100000024ae387c0100000026afa8ea010000001b82aa5d010000001b82aa5d0100000012571c3e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,319],⟨[0],[1]⟩⟩,[(2454,.nested 7 8),(1227,.successor 8),(32720,.late 1 7),(29653,.late 1 8),(33947,.late 1 10)],0x10000005c8ddde20100000056c54d0a0100000051ca21220100000051ca21220100000047066462010000003c42a7a201000000317eeae20100000028396df7c10000001f47d753010000001860e33c810000001860d840010000000af861500100000020e92eec810000001248ab57c10000001248a23001000000075040e0010000001248ab57c10000000750483301000000075040e001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,63,383],⟨[0],[1]⟩⟩,[(1035,.nested 7 8),(518,.successor 8),(48318,.late 1 8),(50129,.late 1 10)],0x10000006347f634c10000005d5eb37e2100000058475ed7c100000058475ed7c10000004d46c77ac10000004246301dc1000000374598c0c10000002c5b3a7a010000002fe10bf48100000024f6adadc1000000162d99938100000010a234190100000024f69c96c10000001bb8f6d0a100000010a22573010000000b16c3a2010000000b16ce9e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,447],⟨[0],[1]⟩⟩,[(3978,.height 9),(50000,.late 1 7),(46022,.late 1 10)],0x10000005efeb1f001000000593ab5bdc100000053d1ac100100000053d1ac100100000048a4a630010000003d77a05001000000324a9a70010000002cb41780010000001bf08eb001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,63,511],⟨[0],[1]⟩⟩,[(3815,.height 6),(10259,.nested 0 1),(85926,.late 1 10)],0x1000000605c74830100000060ef3877c10000005932b9b28100000056e7b360810000004f2b36fb810000004523b444810000003b1c318d81000000314b41c9010000003003d01a010000002669734801000000277a5204810000001ccf167601000000277a5204810000001ccf1676010000001da96240010000001334b9a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,95],⟨[0],[1]⟩⟩,[(57435,.vote 5 6),(12534,.late 1 8),(24199,.late 1 9),(5832,.slope 7 8)],0x100000022e507780100000020b064f6210000001eca16f1010000001eca16f1010000001aaf266a01000000169435e3010000001279455c010000000c990ccb010000000b1bf8a40100000008a2363581000000062873c701000000041af7da0100000006285dce01000000041ae93401000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,127],⟨[0],[1]⟩⟩,[(70326,.vote 5 6),(428,.late 1 8),(23247,.late 1 9),(5998,.slope 7 8)],0x100000015e5cd73010000001479e2efe100000013407492010000001340749201000000109b1bb1010000000df5c2d0010000000b5069ef010000000605b82d010000000605b82d0100000003605f4c0100000005c87e590100000003dafee601000000016fb2dc01000000000000000,0x80000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,191],⟨[0],[1]⟩⟩,[(55461,.vote 6 7),(73,.gap 6 7),(44466,.late 1 9)],0x100000031ab8f1b010000002f000eca410000002cb36065010000002cb360650100000027bb31af0100000022c302f9010000001dcad4430100000018d4bc380100000013da76d7010000000ee45ecc0100000009f8b8180100000009f05d6c0100000000042d5601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,1],⟨[0],[]⟩⟩,[(50305,.height 9),(49695,.nested 8 9)],0x10000003f3b0f54410000003c742acdc10000003838603e010000003838603e010000003135b127c10000002a33021181000000233052fb410000001c2da3e5010000001c2da3e501000000152af4cec1000000152af4cec10000000e2845b8810000000022e78c010000003e7b15d2410000003789da82010000003789da820100000030989f31c100000029a763e18100000022b62891410000001bc4ed41010000001bc4ed410100000014d3b1f0c100000014d3b1f0c10000000de276a081000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,2],⟨[0],[1]⟩⟩,[(49078,.nested 8 9),(50922,.late 1 10)],0x10000003c8b3dc9410000003cea15fcc100000038e8e6ac01000000362ad5ab0100000031d8fa4d810000002ac90def0100000023b92190810000001ca93532010000001ca9353201000000159948d381000000159948d3810000000e895c7501000000006983b8010000003aa5c188c100000036d95414010000002ffe2991810000002922ff0f010000002247d48c810000001b6caa0a010000001b6caa0a0100000014917f878100000014917f87810000000db6550501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,3],⟨[0],[1]⟩⟩,[(48493,.nested 8 9),(51507,.late 1 10)],0x10000003d499fe2610000003adf517d210000003990455a0100000036da92ae810000003273cb7b410000002b57519c81000000243ad7bdc10000001d1e5ddf010000001d1e5ddf010000001601e400410000001601e400410000000ee56a218100000000ac7664010000003631f566010000002f6bb6b94100000028a5780c8100000021df395fc10000001b18fab3010000001b18fab3010000001452bc06410000001452bc06410000000d8c7d5981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,5],⟨[0],[1]⟩⟩,[(48496,.nested 8 9),(51504,.late 1 10)],0x10000003d48a5f201000000398387460100000036d9abf801000000398f69a0010000003273003c010000002b5696d801000000243a2d74010000001d1dc410010000001d1dc4100100000016015aac0100000016015aac010000000ee4f1480100000000ac1e80010000003632d120010000002f6c76fc0100000028a61cd80100000021dfc2b4010000001b196890010000001b1968900100000014530e6c0100000014530e6c010000000d8cb44801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,7],⟨[0],[1]⟩⟩,[(48527,.nested 8 9),(51473,.late 1 10)],0x10000003c910372810000003979ce2d2100000036d05bef8100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,15],⟨[0],[1]⟩⟩,[(48594,.nested 8 9),(51406,.late 1 10)],0x10000003b1f65dd810000003809383e410000003560a913810000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,31],⟨[0],[1]⟩⟩,[(47312,.nested 8 9),(52688,.late 1 10)],0x10000003b7bf76001000000385215020100000035988cf00100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,63],⟨[0],[1]⟩⟩,[(47510,.nested 8 9),(52490,.late 1 10)],0x10000003972e5d201000000364c0e9841000000339525940100000033952594010000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,7,15,31,31,63,255,95],⟨[0],[1]⟩⟩,[(22029,.vote 8 9),(38985,.late 1 9),(38985,.late 1 10)],0x100000055c4d0d3010000005116504e410000004d0e137d010000004d0e137d0100000044575627010000003ba098d10100000032e9db7b010000002ac5b67701000000297bdfbe8100000021f84ee2010000002230f87f81000000197a3b298100000008b6bd5601000000116d7aac010000000d121c010100000008b6bd5601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,127],⟨[0],[1]⟩⟩,[(86301,.late 1 9),(13699,.late 1 10)],0x100000067a511d20100000061a3eff6010000005c780bf2010000005c780bf201000000514b061201000000461e0032010000003af0fa52010000002fc3f472010000002fc3f472010000002496ee92010000002496ee92010000001969e8b201000000030fdcf2010000001cef463501000000134a2ece01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,191],⟨[0],[1]⟩⟩,[(15572,.vote 8 9),(42214,.late 1 9),(42214,.late 1 10)],0x10000005bf28095b100000056e0bb75310000005282ff71b10000005282ff71b100000049137e4db10000003fa3fd29b100000036347c05b10000002ca62724010000002d120c3c0100000023a28b180100000022eeb7f0010000001a3309f401000000096f8124010000000e2741b601000000096f812401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,255],⟨[0],[1]⟩⟩,[(10764,.vote 8 9),(44618,.late 1 9),(44618,.late 1 10)],0x1000000608c08b0010000005b305bcc810000005692f8b4010000005692f8b4010000004c99e8b80100000042a0d8bc0100000038a7c8c0010000002eaeb8c4010000002eaeb8c40100000024b5a8c80100000024b5a8c8010000001abc98cc0100000009f90ffc0100000009f90ffc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,63,255,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,95],⟨[0],[1]⟩⟩,[(28826,.nested 5 6),(14413,.successor 6),(3158,.late 1 6),(53603,.late 1 8)],0x100000034282f2e0100000030bfb151a10000002dd03d33010000002dd03d330100000027784b38010000002120593d010000001d32f134810000000d23b4660100000015e635d1c100000008c278440100000008c27f9701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,31,127],⟨[0],[1]⟩⟩,[(39100,.vote 5 6),(5869,.nested 0 1),(5869,.nested 5 6),(49161,.late 1 8)],0x10000002ea8ef71410000002efcd539e10000002ace361fc1000000297e6271c1000000254fb434c10000001fd13249c10000001a7caad4810000000f2bb21301000000121f4e5a810000000afd03d601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,1],⟨[0],[]⟩⟩,[(51464,.height 7),(48536,.nested 6 7)],0x100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c1480100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,2],⟨[0],[1]⟩⟩,[(49235,.nested 6 7),(50765,.late 1 8)],0x10000002e3f09c3210000002ea31a74e10000002aa2dfc38100000027e28fcf01000000239651d2410000001c89c3e101000000157d35efc10000000e70a7fe8100000000578c1c010000002d1923f6e10000002944af53810000002263e770410000001b831f8d0100000014a257a9c10000000dc18fc681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,3],⟨[0],[1]⟩⟩,[(48620,.nested 6 7),(51380,.late 1 8)],0x10000002eeccaa8810000002c84e449810000002b386f1e010000002880eb5c01000000241eaee1010000001d04eea40100000015eb2e67010000000ed16e2a01000000009dedb00100000028c0b85e0100000021f5eef9010000001b2b25940100000014605c2f010000000d9592ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,5],⟨[0],[1]⟩⟩,[(48639,.nested 6 7),(51361,.late 1 8)],0x10000002ee76c73a10000002b23fd92a1000000287c06eb010000002b33d04181000000241a7863410000001d0120850100000015e7c8a6c10000000ece70c881000000009bc10c0100000028c4cc118100000021f954b9410000001b2ddd610100000014626608c10000000d96eeb081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,7],⟨[0],[1]⟩⟩,[(47312,.nested 6 7),(52688,.late 1 8)],0x10000002fb52280010000002c8b40220100000029d1b8100100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,15],⟨[0],[1]⟩⟩,[(47458,.nested 6 7),(52542,.late 1 8)],0x10000002e37eaf2810000002b104719410000002858add8810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,31],⟨[0],[1]⟩⟩,[(45283,.nested 6 7),(54717,.late 1 8)],0x10000002f71db99810000002c28c8ffa1000000295464528100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,1],⟨[0],[]⟩⟩,[(24799,.height 8),(40166,.vote 6 7),(10477,.nested 6 7),(24559,.nested 7 8)],0x10000001d1fa776010000001bc055b78100000019aa7d49c100000019aa7d49c10000001635531d8100000012c028f1410000000f4afec5010000000c20c48e8100000004a0904a810000000308d6d981000000000dbba0010000001cd41f86010000001965d329c10000001965d329c100000015f786cd8100000012893a71410000000f1aee15010000000bf791ae810000000485190a8100000002ed5f9981000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,2],⟨[0],[1]⟩⟩,[(33445,.nested 6 7),(32738,.nested 7 8),(33817,.late 1 9)],0x100000021a8df308100000021ea75fbe10000001f4099afc10000001d6c478cc10000001a8eed834100000015dd4156c1000000112b952a410000000d69209d81000000022759050100000009d3a79181000000003dbdaa010000002096e2d4e10000001e0be55dc1000000197918064100000014e64aaec100000010537d57410000000cafe79f8100000001abddb10100000009582c3d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,3],⟨[0],[1]⟩⟩,[(33552,.nested 6 7),(32286,.nested 7 8),(34161,.late 1 9)],0x10000002214a00741000000207afd35210000001f9da98a010000001dcfcead010000001ae5617881000000162d1967010000001174d155810000000dac84d001000000025bfd95010000000a36671c01000000006b49d2010000001d853870010000001902954781000000147ff21f010000000ffd4ef6810000000c6aa75a01000000018569f101000000095fd37801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,5],⟨[0],[1]⟩⟩,[(33577,.nested 6 7),(32282,.nested 7 8),(34141,.late 1 9)],0x1000000220d1f40810000001f8ce15ce10000001dc8e40bc10000001f96b042c10000001adf020041000000162753bdc1000000116fa57b410000000da8208b8100000002587161010000000a365c1f81000000006a5f72010000001d82d308c10000001900547f41000000147dd5f5c10000000ffb576c410000000c690235810000000183b27d0100000009619d3b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,7],⟨[0],[1]⟩⟩,[(33597,.nested 6 7),(32302,.nested 7 8),(34101,.late 1 9)],0x1000000218bcbf3c10000001f7f9e84e10000001dbc28c4c10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,15],⟨[0],[1]⟩⟩,[(32273,.nested 6 7),(32187,.nested 7 8),(35540,.late 1 9)],0x100000022905e30a1000000206e1235210000001e978f74a10000001e978f74a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,31],⟨[0],[1]⟩⟩,[(32258,.nested 6 7),(32258,.nested 7 8),(35484,.late 1 9)],0x1000000219e2dc3410000001f7cbe24c10000001da6f92f410000001da6f92f4100000019afc49b4100000015b890074100000012a8159cc10000000eb0e108c100000003278f3ac10000000a7475570100000000b897dc01000000103916eb010000000c9e2e450100000001cd7453010000000903459f01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,63],⟨[0],[1]⟩⟩,[(26527,.vote 6 7),(17685,.vote 7 8),(10718,.nested 7 8),(15916,.late 1 7),(2519,.late 1 8),(26634,.late 1 9)],0x10000002e3ae4aa810000002b861f82a1000000293175738100000029317573810000002428063c810000001f1e9705810000001a1527ce81000000155861d6010000000aac30eb0100000008e4cd5401000000038eb888010000000aac383e01000000038ebfdb01000000038eb88801000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,1],⟨[0],[]⟩⟩,[(33293,.height 9),(34543,.vote 8 9),(12024,.wait 7 8 7),(20141,.nested 8 9)],0x100000027e8e1808100000026c8c2f50100000023a04d03c100000023a04d03c10000001f57b887010000001b0f240a4100000016c68f8d81000000129e3fb1c10000000eb2d31a610000000bc2467e4100000008d1b46981000000075965e68100000002f090400100000017bdc8208100000014ed7bc3c100000014ed7bc3c1000000121d2f67010000000f4ce30a410000000c7c96ad8100000009cc8ef1c100000007596a7a610000000468ddde4100000002f093e98100000002f08e1201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,2],⟨[0],[1]⟩⟩,[(6469,.nested 7 9),(43152,.nested 8 9),(50378,.late 1 10)],0x100000036cffbce210000003740e655c100000033430875c1000000307d32ee410000002c3eca3401000000253a8bf2410000001e364db08100000017320f6ec1000000102dd12d010000001281ff3f010000000c651a7401000000022554a981000000002b50de01000000363d0121c10000003254cbb0c10000002b6635de010000002477a00b410000001d890a3881000000169a7465c10000000fabde93010000001215b514010000000c0e78b80100000001ceb2ed81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,3],⟨[0],[1]⟩⟩,[(5683,.nested 7 9),(43385,.nested 8 9),(50932,.late 1 10)],0x1000000377f7f2401000000352015d50100000033dcc35181000000311ed6ef810000002ccca0048100000025bc7cb7810000001eac596a81000000179c361d81000000108c12d08100000013395a55410000000cf4747381000000026bcc3681000000006aa8b00100000031922389810000002ab754948100000023dc859f810000001d01b6aa810000001626e7b5810000000f4c18c081000000122eb49d410000000c1f23138100000001967ad681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,5],⟨[0],[1]⟩⟩,[(5701,.nested 7 9),(43359,.nested 8 9),(50939,.late 1 10)],0x10000003783c9c60100000033c5560d610000003122f59f8100000033e0c4b5810000002cd07cc98100000025c034dd810000001eafecf181000000179fa50581000000108f5d19810000001338b589c10000000cf44fd481000000026ecd4181000000006b846a0100000031916c6e810000002ab6e6b78100000023dc6100810000001d01db498100000016275592810000000f4ccfdb81000000122bea80c10000000c1d4700810000000197c46d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,7],⟨[0],[1]⟩⟩,[(7876,.wait 7 8 7),(44793,.nested 8 9),(47331,.late 1 10)],0x100000033cccb1fc100000030f540dda10000002e82a486c10000002e82a486c10000002a78e05c8100000023ee5754c10000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,15],⟨[0],[1]⟩⟩,[(7840,.wait 7 8 7),(44885,.nested 8 9),(47275,.late 1 10)],0x1000000326ed70f010000002f982929e10000002d264a9e010000002d264a9e0100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,31],⟨[0],[1]⟩⟩,[(9126,.wait 7 8 7),(43235,.nested 8 9),(47639,.late 1 10)],0x1000000326d5fd0610000002f91198ec10000002d1a695b610000002d1a695b6100000027c772e66100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,63],⟨[0],[1]⟩⟩,[(9163,.wait 7 8 7),(43414,.nested 8 9),(47423,.late 1 10)],0x100000030f018a4d10000002e17245c310000002ba35037d10000002ba35037d1000000265687cad10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,127],⟨[0],[1]⟩⟩,[(28638,.vote 7 8),(36113,.vote 8 9),(3860,.both 7 8),(6176,.nested 8 9),(25214,.late 1 10)],0x10000001f603f84810000001ddcacf3410000001c8edeaa810000001c8edeaa8100000019bd7dd08100000016ec1cf681000000141abc1c8100000011517936c10000000f8b677d810000000b9e7b9a41000000096fd4c881000000061b92b50100000004415cf40100000002c750a18100000000ed1ae08100000000ed1ae081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,191],⟨[0],[1]⟩⟩,[(31222,.vote 6 7),(34389,.late 1 9),(34389,.late 1 10)],0x10000004905aa9d0100000044e47527410000004155e97f010000004155e97f0100000039a628610100000031f66743010000002a46a625010000002296e50701000000199f2e6401000000199f2e6401000000133762cb010000000b87a1ad0100000007afc11e010000000b87a1ad0100000007afc11e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,255],⟨[0],[1]⟩⟩,[(44842,.vote 6 7),(26785,.late 1 9),(27844,.late 1 10),(529,.slope 8 9)],0x10000003a000d130100000036b854c22100000033e51a540100000033e51a54010000002dca27950100000027af34d60100000021944217010000001b794f580100000014409cbe0100000015387b55010000000f1d8896010000000928771b01000000061afa1201000000061aeb6c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,7,15,15,31,63,31,0,0,0,0] [0,0,1,7,15,31,63,63,127,255,0,0,0] 10 .many := by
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H4_R1.H2 := by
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
