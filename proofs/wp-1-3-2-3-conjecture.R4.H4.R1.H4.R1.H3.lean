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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,15,31,63,63,127,255],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,383],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,15,31,63,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,255],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255],true⟩ [⟨[],[0]⟩]]]]]]],.leaf ⟨[0,0,2],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,3,7],true⟩ [⟨[],[0]⟩]]],.split [.reserve,.split [.leaf ⟨[0,0,2,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,2,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,2,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,2,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,2,7],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,3,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,3,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,3,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,3,7],false⟩ [⟨[0],[]⟩]]],.split [.split [.leaf ⟨[0,1,0,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,0,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,1],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,0,3,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,4],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,3,31],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,0,3,4],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,3,15],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,0,4],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,0,7],true⟩ [⟨[],[0]⟩]],.split [.split [.leaf ⟨[0,1,0,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,1,15],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,1,0,3,1],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,1,0,3,3,1],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,1,0,3,3,3,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,35],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,51],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,59],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,3,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,0,3,3,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,7],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,1,0,3,3,11,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,59],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,11,63],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,1,0,3,3,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,15,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,0,3,3,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,3,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,0,3,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,3,15],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,0,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,0,7],false⟩ [⟨[0],[]⟩]],.split [.split [.leaf ⟨[0,1,1,0,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,8],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,0,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,0,15],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,1,1,1,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,1,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,1,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,0],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,16],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,0,31],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,1,1,3,1,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,1,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,17],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,1,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,3,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,37],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,5,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,3,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,11],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,3,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,15,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,3,7,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,7,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,3,11,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,11,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,59],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,11,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,3,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,3,15,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,15,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,69],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,71],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,87],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,5,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,3,15,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,15,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,71],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,87],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,7,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,3,15,11],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,3,15,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,15,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,47],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,3,15,15,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,63,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,3,15,15,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,15,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,3,15,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,15,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,3,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,3,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,5,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,7],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,7,11,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,7,11,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,7],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,7,11,11,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,7,11,11,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,75],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,107],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,11,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,7,11,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,7,11,23,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,7,11,23,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,87],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,23,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,7,11,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,7,11,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,31,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,7,11,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,11,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,15,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,7,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,11,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,11,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,11,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,11],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,15,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,15],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve]],.reserve,.reserve],.reserve]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,7,15,31,63,63,127,255,0,0,0] [0,1,1,3,15,15,31,31,15,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,255],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000743aa38001000000690d9da001000000690d9da0010000005de097c0010000005de097c00100000052b391e00100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,383],⟨[],[0]⟩⟩,[(50000,.height 8),(50000,.height 10)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511],⟨[],[0]⟩⟩,[(100000,.height 10)],0x10000007aef40a0010000006fc23ac0010000006fc23ac001000000649534e001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000684ee180010000005d21dba0010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000399923dc01000000327bffb381000000327bffb3810000002b5edb8b010000002441b762810000001d24933a0100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e401000000362916e4010000002f63f407810000002f63f40781000000289ed12b0100000021d9ae4e810000001b148b7201000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa0100000038169daa01000000311676c541000000311676c5410000002a164fe081000000231628fbc10000001c160217010000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000037ab9d160100000030b629734100000030b629734100000029c0b5d08100000022cb422dc10000001bd5ce8b0100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,1],⟨[],[0]⟩⟩,[(51512,.height 9),(48488,.nested 8 9)],0x10000003d850dd0010000003991b3900100000036dc13340100000032751e3a0100000032751e3a010000002b5888e401000000243bf38e010000001d1f5e38010000001602c8e2010000000ee6338c0100000000ad08e00100000036308730010000002f6a764a010000002f6a764a0100000028a465640100000021de547e010000001b18439801000000145232b2010000000d8c21cc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,2],⟨[],[0]⟩⟩,[(51501,.height 9),(48499,.nested 8 9)],0x10000003c9a39d881000000362b531861000000398e8de601000000327234fcc10000002fbc6c58410000002b55dc13810000002439832a410000001d1d2a41010000001600d157c10000000ee4786e8100000000abc69c010000003633acda010000002f6d373ec100000028a6c1a38100000021e04c08410000001b19d66d01000000145360d1c10000000d8ceb3681000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,3],⟨[],[0]⟩⟩,[(51464,.height 9),(48536,.nested 8 9)],0x10000003c1a555e01000000362013c30100000036cda7cc0100000032686a46010000002fb21a22010000002b4cdc9c0100000024314ef2010000001d15c1480100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000021e6e9c2010000001b1f2168010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,5],⟨[],[0]⟩⟩,[(51442,.height 9),(48558,.nested 8 9)],0x10000003b9f457601000000361963b9c1000000356bbb8c810000002fabf71681000000326297cb810000002b4782fb01000000242c6e2a810000001d11595a0100000015f64489810000000edb2fb90100000000a50618010000002f7bfc5f8100000028b36a9b0100000021ead8d6810000001b224712010000001459b54d810000000d91238901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,7],⟨[],[0]⟩⟩,[(51406,.height 9),(48594,.nested 8 9)],0x10000003b1f65dd810000003560a913810000003560a913810000002fa1ec49810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,15],⟨[],[0]⟩⟩,[(52688,.height 9),(47312,.nested 8 9)],0x10000003b7bf7600100000035988cf00100000035988cf0010000002fb52280010000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,31],⟨[],[0]⟩⟩,[(52542,.height 9),(47458,.nested 8 9)],0x100000039f66526810000003417280c810000003417280c810000002e37eaf2810000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,63],⟨[],[0]⟩⟩,[(54717,.height 9),(45283,.nested 8 9)],0x10000003bacca2781000000358f52e081000000358f52e0810000002f71db99810000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de010000005c0961de0100000050dc5bfe0100000050dc5bfe0100000045af561e010000003a82503e010000002f554a5e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,2],⟨[],[0]⟩⟩,[(27279,.height 3),(72700,.vote 1 2),(21,.nested 1 2)],0x10000000f3d641a8100000009242c7901000000061bebc5010000000618eaba010000000001808581000000000000000,0x18,5⟩,
  ⟨⟨[0,0,3,0],⟨[],[0]⟩⟩,[(30391,.height 4),(22333,.vote 1 2),(33768,.vote 3 4),(13507,.nested 3 4)],0x1000000169cf36f810000000f186b61c10000000f186b61c10000000b5250fe8100000003c61c3801000000096f3d644100000005a924d5c100000005a924d5c100000003c6188e81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,3,0],⟨[0],[]⟩⟩,[(22949,.height 3),(41352,.vote 0 1),(25499,.vote 2 3),(10200,.nested 2 3)],0x10000000b6619b1010000000b6619b101000000088c91700100000002d980ee01000000071fe6f2010000000446575e010000000446575e0100000002d98f9401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,3,1],⟨[],[0]⟩⟩,[(17451,.height 4),(52198,.vote 1 2),(22596,.vote 3 4),(7756,.nested 3 4)],0x10000000c91904a0100000008ab026801000000083c0f1601000000068041ce01000000022ac09a01000000034020e701000000022ac09a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,3,2],⟨[],[0]⟩⟩,[(19781,.height 3),(19781,.height 4),(40656,.vote 1 2),(19781,.nested 1 2)],0x100000015006b86810000000b0db1db01000000152f94e3c10000000b0db1db01000000046be0be010000000c28aa0a81000000046be0be01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,3,3],⟨[],[0]⟩⟩,[(14623,.height 3),(14623,.height 4),(46381,.vote 1 2),(9749,.vote 3 4),(14623,.nested 1 2)],0x10000001128db888100000009ce344e010000001128db888100000009ce344e010000000344bc1a010000000344bc1a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,3,7],⟨[],[0]⟩⟩,[(29335,.height 4),(70665,.vote 1 2)],0x100000013abafbe010000000d1d1fd4010000000d1d1fd40100000009d5d7df01000000068e8fea01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,2,1],⟨[0],[]⟩⟩,[(9450,.height 2),(9450,.height 3),(60951,.vote 0 1),(20150,.vote 2 3)],0x10000000872eef00100000007649112010000000656333401000000032b199a01000000021cbbbc01000000032b199a01000000021cbbbc01000000000000000,0x706,6⟩,
  ⟨⟨[0,0,2,2],⟨[0],[]⟩⟩,[(20037,.height 2),(20037,.height 3),(39890,.vote 0 1),(20037,.nested 0 1)],0x10000000b3250db0100000015d550de410000000b3250db010000000c989af661000000047a86be010000000c989af661000000047a86be010000000599286d81000000000000000,0x2,4⟩,
  ⟨⟨[0,0,2,3],⟨[0],[]⟩⟩,[(15390,.height 2),(15390,.height 3),(53831,.vote 0 1),(15390,.nested 0 1)],0x100000008998ea201000000107ba6b68100000008998ea2010000000975b67f0100000003709f740100000003709f7401000000000000000,0x2,4⟩,
  ⟨⟨[0,0,2,6],⟨[0],[]⟩⟩,[(33605,.height 3),(32913,.vote 0 1),(33481,.nested 0 1)],0x10000000789fd26010000001bcd6d28410000000b44571d0100000015150d33e10000000782e4be01000000095abf6b81000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,2,7],⟨[0],[]⟩⟩,[(36523,.height 3),(63477,.vote 0 1)],0x10000001053b9c4010000001053b9c4010000000c3ecb53010000000c3ecb53010000000829dce201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,3,1],⟨[0],[]⟩⟩,[(9199,.height 3),(52809,.vote 0 1),(37551,.vote 2 3),(442,.nested 2 3)],0x100000005141ecf81000000050dcc28810000000409c5ff0100000001f5145e01000000002f6be481000000001f9d4301000000000000000,0x6,6⟩,
  ⟨⟨[0,0,3,2],⟨[0],[]⟩⟩,[(15500,.height 2),(15500,.height 3),(51593,.vote 0 1),(1907,.vote 2 3),(15500,.nested 0 1)],0x100000008fb21e1810000001106ee3b0100000008fb21e1810000000376eac801000000098705a6010000000376eac801000000000000000,0x2,4⟩,
  ⟨⟨[0,0,3,3],⟨[0],[]⟩⟩,[(10935,.height 2),(10935,.height 3),(60942,.vote 0 1),(6255,.vote 2 3),(10935,.nested 0 1)],0x10000000728b324810000000ca889a3010000000728b324810000000271b4aa010000000271b4aa01000000000000000,0x2,4⟩,
  ⟨⟨[0,0,3,7],⟨[0],[]⟩⟩,[(16438,.height 3),(83562,.vote 0 1)],0x100000007592e080100000007592e08010000000582e2860100000003ac970401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,0],⟨[],[0]⟩⟩,[(21888,.height 4),(35493,.vote 2 3),(22526,.vote 3 4),(7176,.nested 2 3),(12917,.nested 3 4)],0x10000000f09be0ec10000000c07ce2d010000000603ee698100000006aefa410100000005033d8581000000020153220100000008051b17c10000000603d4c70100000002014825810000000301e6ba010000000201447c01000000000000000,0x60,5⟩,
  ⟨⟨[0,1,0,0],⟨[0],[]⟩⟩,[(10374,.height 3),(40740,.vote 1 2),(48877,.vote 2 3),(3,.nested 1 2),(6,.nested 2 3)],0x100000006f483c48100000004a2c7eb010000000251cc54410000000251b0dd0100000002514300010000000000f731410000000000bac481000000000041eb0100000000005265c1000000000036ee81000000000000000,0x38,6⟩,
  ⟨⟨[0,1,0,1],⟨[],[0]⟩⟩,[(11354,.height 4),(45996,.vote 2 3),(42641,.vote 3 4),(3,.nested 2 3),(7,.both 3 4)],0x100000008e185efa1000000079ca943610000000512e0d82100000003ce78d3f10000000289bd386100000002894f5b610000000000bb31410000000000422161000000000036ee81000000000000000,0x180,5⟩,
  ⟨⟨[0,1,0,3,0],⟨[],[0]⟩⟩,[(22348,.height 5),(1962,.vote 3 4),(1759,.vote 4 5),(26333,.nested 2 3),(26413,.wait 3 4 3),(21185,.nested 4 5)],0x10000000db037146100000009961357810000000161cbddc10000000bd8ad5b410000000807b598c10000000089000581000000010a1d1c7100000000428c22010000000c84c07b61000000088be2cf81000000009a2777c10000000b1108f54100000007615743c10000000003e7c181000000009257f4c1000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,0],⟨[0],[]⟩⟩,[(9846,.height 4),(45605,.vote 1 2),(34577,.vote 2 3),(747,.vote 3 4),(26,.both 2 3),(9200,.nested 3 4)],0x10000000848e9c5010000000591cddac100000005900b03210000000435497b2100000002da95f24100000000282898810000000024f6e40100000008fe20b82100000007b50e35010000000522e92ec1000000052126572100000003d8e041210000000290a82a41000000000198da41000000000000000,0x40,6⟩,
  ⟨⟨[0,1,0,3,1],⟨[],[0]⟩⟩,[(15725,.height 5),(35640,.vote 2 3),(19347,.vote 3 4),(14095,.vote 4 5),(5679,.wait 3 4 3),(9513,.nested 4 5)],0x10000000e0c2ecf610000000c7f16c1010000000854bb59410000000669362581000000058dd5de41000000042a5ff18100000003789c8fd1000000016374180100000006f1466101000000042a5f1141000000021533a241000000016377c18100000001636f8e41000000000000000,0x200,4⟩,
  ⟨⟨[0,1,0,3,3,0],⟨[],[0]⟩⟩,[(34258,.height 6),(1980,.vote 4 5),(21046,.vote 4 6),(10573,.gap 3 5),(8459,.nested 4 5),(23684,.nested 5 6)],0x100000019ff82ab4100000015f4ed7171000000120ea5d3c10000001287b1ae610000000f38a8dc610000000c2620eea10000000aa28ca80100000005e88d22810000000bd12800a1000000071722128100000005e88d2281000000025d0c9401000000108b505b410000000daf416b710000000af78017c10000000a4205a8610000000821832061000000063d817ca100000005e87ad301000000025cfdee0100000005e8888ea1000000025d08ea81000000025cfdee01000000000000000,0x40,3⟩,
  ⟨⟨[0,1,0,3,3,0],⟨[0],[]⟩⟩,[(11342,.height 5),(27411,.vote 1 2),(14727,.vote 2 3),(11655,.vote 3 4),(18133,.vote 4 5),(3531,.both 2 3),(5649,.nested 3 4),(7552,.nested 4 5)],0x10000000b7cb57e810000000878d4faa10000000710723eb100000005faf4a5b100000005154b8561000000043c6fe0d1000000028aa76201000000043c5574c1000000021e25e3b1000000021e339f5100000000d8dd94010000000855e312710000000740619a8100000005155eaaa100000003acfbeeb10000000303ed1fb1000000028ab2c961000000021e45eed100000000d8ec3a01000000028a99fca100000000d8da556100000000d8e551e1000000000000000,0x34c000,5⟩,
  ⟨⟨[0,1,0,3,3,1],⟨[],[0]⟩⟩,[(23506,.height 6),(6835,.vote 2 3),(15172,.vote 4 5),(19810,.vote 5 6),(7318,.both 3 4),(11708,.nested 4 5),(15651,.nested 5 6)],0x100000014187f47510000001200ece2a10000000eeca0ad210000000dc40863e10000000c64d5c6210000000a88e0f8c100000008c77319d10000000544716a8100000007e6aa09410000000463a85db10000000463baad3100000001c1777a010000000afb0efaa100000008c77e8221000000063fb39b2100000005447a8ac10000000463c868d100000001c18276810000000463b859e100000001c1759dc100000001c18443c1000000000000000,0x500,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,1,0,3,3,3],⟨[],[0]⟩⟩,[(9418,.height 6),(36802,.vote 2 3),(19129,.vote 3 4),(12700,.vote 4 5),(8058,.vote 5 6),(2932,.both 3 4),(4691,.nested 4 5),(6271,.nested 5 6)],0x10000000a43c3a6c1000000093025c6810000000708ea0601000000055718d241000000049d87f041000000043889760100000003847416c1000000021c42e28100000003846f95a100000001c233324100000001c237c62100000000b412a20100000004389f7e01000000021c51900100000001c24581c100000000b41d9e81000000021c46a28100000000b416530100000000b419fc81000000000000000,0x400000,5⟩,
  ⟨⟨[0,1,0,3,3,4],⟨[],[0]⟩⟩,[(7006,.height 5),(19040,.height 6),(55335,.vote 2 3),(1440,.vote 4 5),(7442,.nested 4 5),(9738,.slope 5 6)],0x10000000eb9fbf7810000000bd0cd5d8100000007ba054a81000000095ab29a41000000073dd4140100000004f453c5c100000002e006da0100000000cbc3160100000006ee4234810000000532b291c1000000031e65a601000000021443c40100000008f95d9c41000000071a50e44100000005707ee1c1000000021443c40100000002144b1701000000000000000,0x1c2300000,6⟩,
  ⟨⟨[0,1,0,3,3,5],⟨[],[0]⟩⟩,[(6389,.height 5),(18488,.height 6),(57368,.vote 2 3),(1044,.vote 4 5),(7108,.nested 4 5),(9604,.slope 5 6)],0x10000000de57402010000000b1db76b010000000735ec270100000009870cf90100000006bf5062010000000490158a810000000293aa830100000000974a7801000000069e93090100000004f6f01b8100000002fa85140100000001fc58b80100000006ba893d010000000523d0250100000001fc675e0100000001fc675e01000000000000000,0xe18c00000,6⟩,
  ⟨⟨[0,1,0,3,3,7],⟨[],[0]⟩⟩,[(4883,.height 5),(17972,.height 6),(60597,.vote 2 3),(2906,.nested 2 3),(5700,.nested 4 5),(7941,.slope 5 6)],0x10000000c8d57f78100000009eaabe7010000000614c999010000000a81010281000000078b30c4010000000456384f010000000241cfec0100000000fd494f0100000005bdd74c0100000004cb17be0100000002b6af5b01000000023dfa7a0100000003fb2afb810000000197a378010000000197b21e01000000000000000,0x1c460000000,6⟩,
  ⟨⟨[0,1,0,3,3,11],⟨[],[0]⟩⟩,[(4121,.height 5),(5899,.height 6),(41383,.vote 2 3),(33041,.vote 3 4),(9939,.vote 4 5),(3839,.both 3 4),(1778,.successor 4)],0x100000009e6cb75b100000008c00c238100000006728d7f2100000004d5e98431000000042512853100000003af2ca2610000000425239b91000000024d83870100000003393bc2210000000161a91b61000000024d86937100000000ebce3601000000024d86937100000000ebce360100000000ebd0a661000000000000000,0x20000000,5⟩,
  ⟨⟨[0,1,0,3,3,15],⟨[],[0]⟩⟩,[(28166,.height 6),(52,.vote 4 5),(49905,.nested 2 3),(21831,.successor 3),(46,.slope 5 6)],0x100000015ab50ea410000000eaff12a8100000000bbd37f01000000187081a64100000010c284cd81000000021bca090100000000b68fd70100000001668b1c0100000000b931ab01000000021bca090100000000b68fd7010000000167dc06010000000002a1d401000000000000000,0x0,5⟩,
  ⟨⟨[0,1,0,3,3,19],⟨[],[0]⟩⟩,[(4315,.height 3),(38839,.height 6),(5060,.vote 4 5),(17262,.gap 3 5),(17262,.nested 4 5),(17262,.successor 5)],0x10000001cefe3ad810000001a869102810000001a869680c1000000134a99018100000010e146568100000010e14a000100000010137c7401000000073bf8010100000015b3f2ff810000000c0ea67ec10000000c0e9d570100000004d2a556010000000c0ea67ec100000004d2aca90100000004d2a55601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,3,3,23],⟨[],[0]⟩⟩,[(52202,.height 6),(3053,.vote 4 5),(29830,.nested 4 5),(14915,.successor 5)],0x10000002a8149218100000024abc643810000002156587b0100000025a19b9d010000001fcc18bf010000001c76aaf68100000010ab2894010000000c805e6f010000001bc7f9488100000014d5fbe0c10000000c805e6f010000000855944a0100000008559b9d01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,3,3,27],⟨[],[0]⟩⟩,[(42233,.height 6),(36650,.vote 4 5),(21117,.gap 3 5)],0x10000001c51b0690100000019f58e3501000000166b5e908100000012e118f3010000001084f6bf010000000e28d48b0100000012e127990100000009709023010000001862e798010000000e28e3310100000011b3252501000000097097760100000004b8530e01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,3,31],⟨[],[0]⟩⟩,[(42836,.height 6),(57164,.vote 4 5)],0x1000000264c61e0010000002182d5a4010000001cb94968010000002182d5a4010000001cb949680100000017efbd2c01000000132630f0010000000e5ca4b401000000132630f0010000000e5ca4b4010000000e5ca4b4010000000993187801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,3,4],⟨[],[0]⟩⟩,[(35625,.height 5),(49738,.nested 2 3),(14462,.successor 3),(174,.slope 4 5)],0x10000001758c6ee81000000105c05ca0100000002628381010000002088a22081000000173c2c8b4100000004ac05a401000000026283810100000004b1000e0100000014ec38a0810000000df47939010000000009f4d401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,5],⟨[],[0]⟩⟩,[(34403,.height 5),(49751,.nested 2 3),(15680,.successor 3),(166,.slope 4 5)],0x100000017129e1dc10000001015e27781000000021c6b2b010000001f41cd4dc10000001636e5f2810000000421173c01000000021c6b2b010000000425d70e010000000df4b77a8100000000097fa401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,7],⟨[],[0]⟩⟩,[(30030,.height 5),(49794,.nested 2 3),(20038,.successor 3),(138,.slope 4 5)],0x100000016178a9a810000000f1aee15010000000121b50a010000001949f73481000000113751ed01000000022fe6f6010000000121b50a010000000233d9b4010000000007e57c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,11],⟨[],[0]⟩⟩,[(15092,.height 5),(33219,.vote 2 3),(27668,.vote 3 4),(5057,.nested 2 3),(12642,.wait 3 4 3),(6321,.successor 4)],0x10000000cbe3848010000000ac856538100000006dc926a8100000004e6b91b4100000003ebc68d8100000002f0d22b0100000004e6b04f6100000001f5e1720100000001f5decd81000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,1,0,3,15],⟨[],[0]⟩⟩,[(29060,.height 5),(49934,.nested 2 3),(21006,.successor 3)],0x100000015ea6c4f810000000eecde170100000000f5887201000000196d788f81000000118d43e10100000002b347c60100000000edfada0100000001ccda8401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,4],⟨[],[0]⟩⟩,[(52071,.height 4),(3296,.vote 2 3),(29755,.nested 2 3),(14878,.successor 3)],0x100000024f21eafc10000001c72bb45c10000000c785ba7010000001bb614984100000014c88e12a100000008503356010000000c785d7bc100000008503e5281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,0,5],⟨[],[0]⟩⟩,[(8,.height 2),(53846,.height 4),(30765,.nested 2 3),(15382,.successor 3)],0x100000025d4082ec10000001ca86167410000000ce5559a010000001e1745a8a1000000157e5653e10000000898ed80010000000898f12981000000000000000,0x0,2⟩,
  ⟨⟨[0,1,0,7],⟨[],[0]⟩⟩,[(31507,.height 4),(49886,.nested 2 3),(18607,.successor 3)],0x10000001679dff1810000000f7b4a0d01000000017e1e44010000001aac799981000000124357350100000002e224d801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,0,1,1],⟨[0],[]⟩⟩,[(11777,.height 4),(35937,.vote 1 2),(20465,.vote 2 3),(14329,.vote 3 4),(3096,.nested 1 2),(6490,.both 2 3),(7906,.nested 3 4)],0x100000008a6b18c410000000530d552c100000005131ccbf1000000045353019100000002986a8d4100000004536ebf210000000229c087510000000229adf18100000000dd801a010000000530b1244100000002985504c1000000022992c09100000000dd6a5941000000029872188100000000dd80524100000000dd717401000000000000000,0x27194c0,6⟩,
  ⟨⟨[0,1,0,1,3],⟨[0],[]⟩⟩,[(6501,.height 4),(35680,.vote 1 2),(31559,.vote 2 3),(25543,.vote 3 4),(49,.both 2 3),(668,.both 3 4)],0x100000005b8d2132100000004419bdc61000000042157ab51000000036a41cae100000002c796702100000001fd946ed10000000156989ac100000001f60e1bc10000000150938b81000000004fe139e100000000266f592100000000030287a1000000000000000,0xfffcfebd26f00,12⟩,
  ⟨⟨[0,1,0,1,4],⟨[0],[]⟩⟩,[(14412,.height 3),(20177,.height 4),(48117,.vote 1 2),(11529,.nested 1 2),(5765,.successor 2)],0x100000011b7b9ef610000000abcf0070100000012eccbde310000000e7ee94941000000080da734010000000b4662cb8100000004d50c9201000000080d9978610000000338a948010000000b463d4221000000080d9978610000000338a9480100000003389e4b81000000000000000,0x1e20,7⟩,
  ⟨⟨[0,1,0,1,5],⟨[0],[]⟩⟩,[(8164,.height 3),(25772,.height 4),(43119,.vote 1 2),(11312,.nested 1 2),(5656,.successor 2),(5976,.slope 3 4)],0x1000000116208fc01000000094d83f8010000001134423c010000000c769ce00100000006246b10010000000b0fd72c0100000004bda55c0100000007e6be4401000000032918e80100000007e6be4401000000032918e801000000032918e801000000000000000,0x1c50,6⟩,
  ⟨⟨[0,1,0,1,7],⟨[0],[]⟩⟩,[(3064,.height 3),(22758,.height 4),(64331,.vote 1 2),(9847,.slope 3 4)],0x10000000bd003f301000000060a77ff0100000008ed3df901000000060a77ff010000000327b205010000000736eef101000000045428f701000000045428f70100000002e2c5fa0100000002e2c5fa01000000000000000,0x1c480,6⟩,
  ⟨⟨[0,1,0,1,9],⟨[0],[]⟩⟩,[(29361,.height 4),(10227,.vote 1 2),(6647,.vote 1 3),(13220,.nested 1 2),(27708,.both 2 3),(12836,.successor 3)],0x100000016079048a10000000c4fe3cf010000000d4c1eb1410000000ced8cc401000000058a6206810000001255e975c1000000093be31d61000000093beb930100000003b1916e010000000af2c84ae100000003b18aa98100000003b1916e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,1,11],⟨[0],[]⟩⟩,[(23963,.height 4),(15498,.vote 1 2),(19582,.vote 2 3),(9292,.nested 1 2),(21640,.both 2 3),(10025,.successor 3)],0x1000000131586f2410000000ae77a750100000009bc54f0410000000979e2bbc100000004ac56cb010000000f0ed9108100000007c9e2b1410000000744ec7c01000000031d89ec01000000031d91d501000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,1,13],⟨[0],[]⟩⟩,[(45260,.height 4),(15945,.vote 1 2),(25863,.nested 1 2),(12932,.successor 2)],0x10000001ce776b2010000000e73b7af810000001f4ffc49010000001816241ac10000000ad6bc0801000000194a89b0810000000ad6caae0100000012109c73a10000000739d2b0010000000739ddac81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,1,15],⟨[0],[]⟩⟩,[(33486,.height 4),(66514,.vote 1 2)],0x1000000167440bc010000000ef82b280100000012b635f2010000000ef82b28010000000b3a205e0100000012b635f2010000000b3a205e010000000b3a205e01000000077c159401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,1],⟨[0],[]⟩⟩,[(6829,.height 4),(38045,.vote 1 2),(24313,.vote 2 3),(28875,.vote 3 4),(729,.both 2 3),(1209,.nested 3 4)],0x100000005ec4a0f0100000004512b80e1000000040e7f16d100000003689f199100000002b2fc1021000000019b236941000000014194380100000000e5f92f01000000008c6ed8e10000000044ac8d91000000002fd3a021000000002cc798a1000000000000000,0x8f1c630c0,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,1,0,3,3,1],⟨[0],[]⟩⟩,[(6913,.height 5),(38254,.vote 1 2),(21997,.vote 2 3),(12047,.vote 3 4),(10589,.vote 4 5),(2152,.both 2 3),(3443,.nested 3 4),(4603,.nested 4 5)],0x100000007006269010000000529ec1981000000040c6e93c100000003a52451010000000319282c810000000294f655e1000000018c94a8810000000294e5bf01000000014a714c61000000014a75e04100000000842de401000000046b7cf501000000031934898100000001d683b301000000018c9e8081000000014a839be1000000008438e081000000018c89e80100000000842cbf810000000084306901000000000000000,0x10a6a4071000800000,8⟩,
  ⟨⟨[0,1,0,3,3,3,1],⟨[0],[]⟩⟩,[(11734,.height 6),(6877,.vote 1 2),(2095,.vote 2 3),(15784,.vote 3 4),(19376,.vote 4 5),(20595,.vote 5 6),(3221,.both 2 3),(5153,.nested 3 4),(6888,.nested 4 5),(8277,.nested 5 6)],0x10000000c01624af10000000a65c15e7100000009448bc751000000088c30581100000007ba5352210000000691a066e100000004a30283010000000625a9616100000003dd2502e100000003dd32be81000000025181418100000006258dea2100000003dd0e1f81000000037a36c13100000001ee871f0100000003d41ef82100000001ee87008100000001ee94bc2100000000c5cfa6010000000824540cf100000006eb9af371000000051209ed1100000004a314ba2100000003dd49a1e1000000025193910100000003d43a6f6100000001ee9de3e100000001eeab9f8100000000c5e1f581000000043704183100000002516ed9a100000001ee94bc2100000000c5cfa60100000002487cf93100000000c5cf8da100000000c5da8a21000000000000000,0x41ea195a4200000000,6⟩,
  ⟨⟨[0,1,0,3,3,3,3],⟨[0],[]⟩⟩,[(5310,.height 6),(28794,.vote 1 2),(16405,.vote 2 3),(18449,.vote 3 4),(12126,.vote 4 5),(8263,.vote 5 6),(1457,.both 2 3),(2332,.nested 3 4),(3117,.nested 4 5),(3745,.nested 5 6)],0x10000000674e05901000000053ee873610000000416efcad100000003a8b393d1000000037f4a6d2100000002f8f2f82100000002192bde8100000002cc4ba35100000001bfb3ede100000001bfa19e61000000010c9b6d8100000002f8f8fe5100000001bfa632410000000192d522b100000000dfd2476100000001bfb2a11100000000dfe1a68100000000dfcf570100000000598cce01000000037f286d61000000021917352100000001bf862721000000010c85748100000001bfa4e57100000000dfd3eae100000000dfc19b61000000005981d1810000000219212761000000010c91c0a100000000dfc19b61000000005981d181000000010c9bb2e100000000598e1da100000000597f77a1000000000000000,0x1000400401998d4ca4000000c00000000000000,7⟩,
  ⟨⟨[0,1,0,3,3,3,4],⟨[0],[]⟩⟩,[(5731,.height 5),(2349,.height 6),(43038,.vote 1 2),(25087,.vote 2 3),(10909,.vote 3 4),(7626,.vote 4 5),(1879,.nested 3 4),(3382,.nested 4 5)],0x1000000081b22bdc1000000064ccb5dc100000005d9e4d8910000000514ff6b8100000004766723a1000000035339d18100000002a004be41000000035339d181000000025cd3d0c100000001c0094401000000015006f30100000003eff20ec1000000029ff702a100000001bffe4781000000014ffdcb4100000002199b90410000000150025f2100000000c99dc5010000000086692e010000000448b1c8c100000003a4baafc1000000032664c48100000001933437010000000150025f210000000086692e010000000193293a81000000008661db010000000086658481000000000000000,0x8a003ec53ca61b59900040000000000,7⟩,
  ⟨⟨[0,1,0,3,3,3,5],⟨[0],[]⟩⟩,[(5276,.height 5),(2162,.height 6),(43393,.vote 1 2),(25739,.vote 2 3),(11395,.vote 3 4),(7190,.vote 4 5),(1730,.nested 3 4),(3114,.nested 4 5)],0x100000007764e160100000005ccb30201000000058270ff8100000004ada37581000000041ba5cd41000000030f877f01000000026a96c3c1000000030f962501000000022cbda281000000019c5e6801000000013546ce0100000003a0005c01000000026aa91341000000019c69648100000001354ff5c100000001eee9ff8100000001354ff5c100000000b990e201000000007bb5ec01000000035aa6740100000002e6598101000000017329170100000001354ff5c1000000007bb5ec01000000017337bd01000000007bbd3f01000000007bbd3f01000000000000000,0x140a0f8a715606e900060280000000000,8⟩,
  ⟨⟨[0,1,0,3,3,3,7],⟨[0],[]⟩⟩,[(4203,.height 5),(1723,.height 6),(38459,.vote 1 2),(25046,.vote 2 3),(13170,.vote 3 4),(10251,.vote 4 5),(3290,.vote 5 6),(1378,.nested 3 4),(2480,.nested 4 5)],0x100000006b721a80100000005640b040100000005114263810000000467b7118100000003d9c3f5010000000280c88701000000024f7ce601000000029968d94100000001eceb224100000001591167010000000127c5c60100000002e328da8100000001ecc6834100000001488ce30100000000f667d581000000018a4ab88100000000f670fd410000000093e2e3010000000062974201000000024f66ed010000000127b7200100000000f670fd4100000000629742010000000127a127010000000062889c0100000000628fef01000000000000000,0xe000c918da732334d42000c8142000000000000,8⟩,
  ⟨⟨[0,1,0,3,3,3,11],⟨[0],[]⟩⟩,[(3039,.height 5),(1486,.height 6),(37727,.vote 1 2),(24241,.vote 2 3),(14587,.vote 3 4),(11050,.vote 4 5),(4123,.vote 5 6),(1242,.both 2 3),(799,.nested 3 4),(1706,.nested 4 5)],0x10000000502345b0100000003fa0ef6c100000003702e32e1000000031240c9e100000002c8dac6c100000002a708c51100000001e3f1290100000001a80edb31000000010f7545810000000193481e5100000000f6558601000000021a89654100000001359b934100000001646fc2e100000000c9aa9641000000010f7979c10000000076d958c100000000c9a6afd10000000055079401000000017d6e3f1100000000e4da6d0100000000beb52c51000000004c465e0100000000bebe5411000000004c4db101000000004c4a9241000000000000000,0xc0782d8cbc73f1866000400766fe3fbd0640690200498008aa60220010000000000000,13⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,1,0,3,3,3,15],⟨[0],[]⟩⟩,[(2928,.height 5),(1627,.height 6),(34606,.vote 1 2),(22548,.vote 2 3),(17738,.vote 3 4),(13933,.vote 4 5),(5319,.vote 5 6),(1301,.nested 4 5)],0x10000000561aec481000000045d0b2281000000044120874100000003beceb6410000000345cb1901000000025d179081000000022e8b0f81000000018baa48810000000145d787010000000145d7870100000001174b0601000000022e6f984100000001744890c1000000013642e14100000000e8b0c96100000000e8be8501000000008ba58301000000008ba58301000000005d1902010000000117400981000000005d190201000000005d0e0581000000000000000,0x478f00c9a60800408180000000000080000000000,9⟩,
  ⟨⟨[0,1,0,3,3,3,19],⟨[0],[]⟩⟩,[(2798,.height 5),(4883,.height 6),(34049,.vote 1 2),(18595,.vote 2 3),(23628,.vote 3 4),(7187,.vote 4 5),(2606,.both 2 3),(4170,.nested 3 4),(2085,.successor 4)],0x100000008a394830100000006e11c164100000005242855e10000000492f5ece10000000460b8e5c100000003f5f1fe21000000028069500100000004b0bd2d6100000002d07760a100000002d06c6421000000019041d2010000000410a59c4100000002305cbfc10000000215a3022100000000f0277e0100000003207cbcd100000001904292310000000190396a7100000000a01a540100000003207cbcd100000001904292310000000190396a7100000000a01a540100000001e049764100000000a01aedc100000000a0139ac1000000000000000,0xe00c8ec468000000000,6⟩,
  ⟨⟨[0,1,0,3,3,3,23],⟨[0],[]⟩⟩,[(3119,.height 5),(4367,.height 6),(31575,.vote 1 2),(23446,.vote 2 3),(25610,.vote 3 4),(8140,.vote 4 5),(2495,.nested 3 4),(1248,.successor 4)],0x100000008a533970100000006f8d963010000000658321141000000058204f74100000004e164f881000000037c6cb18100000002c9f08e01000000046a455d81000000032318a6c10000000252e6ec0100000001be2d310100000003d5bb3e010000000270bf4d810000000165034381000000010bc35d0100000002c9d8c04100000001be289d21000000010bb4b70100000000b2787a0100000001be289d2100000000b2787a0100000000b274d081000000000000000,0x30064e92618000000000,6⟩,
  ⟨⟨[0,1,0,3,3,3,27],⟨[0],[]⟩⟩,[(2527,.height 5),(3399,.height 6),(39423,.vote 1 2),(20865,.vote 2 3),(22786,.vote 3 4),(6030,.vote 4 5),(2354,.both 2 3),(1744,.nested 3 4),(872,.successor 4)],0x100000006723e0d01000000051540f3c100000004058a26a1000000039f580aa10000000363853d410000000393c6e4e10000000242626801000000031b23bb3100000001e1ebe821000000028aaf1fe100000001697d8101000000028a923ec100000001696f224100000001e1fd16e100000000d8e4e70100000001f9f9a4c100000000d8d6884100000001697dda110000000090989a0100000001697dda110000000090989a01000000009098e141000000000000000,0x1c00cd1400000000000000,6⟩,
  ⟨⟨[0,1,0,3,3,3,31],⟨[0],[]⟩⟩,[(2947,.height 5),(2947,.height 6),(36339,.vote 1 2),(24430,.vote 2 3),(24340,.vote 3 4),(8996,.vote 4 5)],0x1000000069649740100000005450790010000000545079001000000049c669e0100000003f3c5ac01000000034b24ba0100000002a283c80100000002ccac04810000000232187c010000000232187c0100000001a5925d01000000024e334f0100000001a5925d01000000015141e40100000000fcf16b0100000001a5925d0100000000fcf16b0100000000fcf16b0100000000a8a0f20100000000a8a0f201000000000000000,0x8400000000000000,6⟩,
  ⟨⟨[0,1,0,3,3,3,35],⟨[0],[]⟩⟩,[(31987,.height 6),(3752,.vote 3 5),(14408,.gap 2 5),(11527,.nested 3 4),(20748,.nested 4 5),(17578,.successor 5)],0x100000017f618106100000019c3b93fc100000012c6b8ef6100000010cfc87e6100000011b69a75a100000011b68cba010000000abc367b0100000011b69a75a10000000b45b303810000000abc367b0100000004d4bc0101000000168b33ac610000000e7e188bc10000000e7e081101000000080d2707810000000e7e188bc1000000080d34c321000000080d27078100000003387d56010000000e7e0292c1000000080d2273a1000000080d14b80100000003386eb001000000080d2273a1000000033879ac8100000003386eb001000000000000000,0x20,4⟩,
  ⟨⟨[0,1,0,3,3,3,39],⟨[0],[]⟩⟩,[(31809,.height 6),(13451,.vote 3 5),(14795,.nested 3 4),(26631,.nested 4 5),(13315,.successor 5)],0x100000019b6089c4100000018cd37c7c10000001b32fe3ec100000017a4ee2bc100000016bc1d57410000001088cc31010000000dc75cc2c10000001088cc31010000000e77b1c081000000084466188100000006334ba80100000016bc41f641000000129a03ed810000000dc76dd9c10000000a5591ee210000000dc76dd9c10000000a5591ee2100000006335a4e0100000004223c34010000000a558d5a410000000422388a810000000422388a81000000000000000,0x80,4⟩,
  ⟨⟨[0,1,0,3,3,3,43],⟨[0],[]⟩⟩,[(28994,.height 6),(10124,.vote 3 4),(13766,.vote 4 5),(14497,.gap 2 5),(3624,.nested 3 4),(14497,.nested 4 5),(14497,.successor 5)],0x100000016b56c63a1000000184738cd4100000011d922caa1000000103a5f97a100000010bbfc226100000011d267c4e10000000b575a0e810000000ed267300100000007bf0f93010000000acd15540100000004dc49990100000014d7ed9ea10000000d1d2a34410000000e94e249410000000819d492e10000000bfb7e520100000005df7f05010000000819cfff01000000033d8666010000000819d492e1000000033d8a0f81000000033d866601000000000000000,0x2400,4⟩,
  ⟨⟨[0,1,0,3,3,3,47],⟨[0],[]⟩⟩,[(26217,.height 6),(19048,.vote 3 4),(32263,.vote 4 5),(14981,.nested 4 5),(7491,.successor 5)],0x100000018bfe745a100000017134cfb61000000199635552100000016a8224a2100000014fb87ffe100000010be2f2f010000000ea66a33810000000a76dc9301000000085f179781000000085f1797810000000647529c0100000013a917fc210000001014b0ae410000000df3b8f6410000000a76cb2de1000000085f054801000000064743f601000000064743f601000000042f82a401000000042f864d81000000000000000,0x208000,4⟩,
  ⟨⟨[0,1,0,3,3,3,51],⟨[0],[]⟩⟩,[(630,.height 2),(32227,.height 6),(15798,.gap 2 5),(19748,.nested 3 4),(15798,.nested 4 5),(15798,.successor 5)],0x100000016f48c5cc10000001856d0804100000011727e3dc10000000f9c74a6c10000001088a5bd410000000eb02d974100000007581d34410000001680db0d810000000eb2aca1010000000c3d7f4b0100000005821cc5010000001680c8be010000000eb29dfb010000000c3d76bf810000000582157201000000134ade96010000000b7cb3d301000000092e1da38100000003ac132e010000000b7ca1838100000005847cae0100000003ac048801000000000000000,0x20,4⟩,
  ⟨⟨[0,1,0,3,3,3,55],⟨[0],[]⟩⟩,[(31292,.height 6),(7926,.vote 3 4),(19058,.vote 4 5),(18965,.nested 3 4),(15172,.nested 4 5),(7586,.successor 5)],0x10000001c306c2cc10000001a7e5af5810000001d0975b2c1000000198a303ec100000017d81f07810000000fe56794010000000d3f2ba6010000001531e3198100000011a99506410000000a98efb80100000007f2b3ca010000001531e31981000000128ba72b810000000a98efb80100000007f2b3ca0100000011a99506410000000d3f3039e100000007f2b3ca01000000054c77dc01000000054c7b8581000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,1,0,3,3,3,59],⟨[0],[]⟩⟩,[(30256,.height 6),(7363,.vote 4 5),(15128,.gap 2 5),(18174,.nested 3 4),(14539,.nested 4 5),(14539,.successor 5)],0x100000016782967e100000017bdda7b210000001165b70fe10000000fb4e647e1000000108e079ba10000000e6fc40721000000081881d42100000014c8aa74410000000d356bebc10000000b5be7d40100000005234c4f01000000151ce31f810000000d5f8841610000000b833579410000000544fc9381000000116fc845810000000a58e81e01000000089e34d1810000000383557e010000000361a19001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,3,3,63],⟨[0],[]⟩⟩,[(22341,.height 6),(44683,.vote 3 4),(32976,.vote 4 5)],0x10000001678a1570100000013f972f8010000001678a1570100000013f972f801000000117a4499010000000efb163a010000000c7be7db010000000c7be7db0100000009fcb97c0100000009fcb97c01000000077d8b1d010000000efb163a010000000c7be7db0100000009fcb97c01000000077d8b1d0100000009fcb97c01000000077d8b1d01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,3,3,4],⟨[0],[]⟩⟩,[(5347,.height 4),(5330,.height 5),(53047,.vote 1 2),(25366,.vote 2 3),(6343,.vote 3 4),(3051,.nested 3 4),(1516,.slope 4 5)],0x100000007ee6ea641000000058b7d4841000000055a647711000000045a066e01000000036a064e21000000028f00aa0100000001b50571010000000368eb6841000000022194462100000001475bb60100000000da3d240100000004015ad841000000033d00bb41000000028e792a8100000000da1fd80100000000da397a81000000000000000,0x1d90f32c8ea0400,7⟩,
  ⟨⟨[0,1,0,3,3,5],⟨[0],[]⟩⟩,[(6294,.height 4),(3497,.height 5),(52844,.vote 1 2),(26677,.vote 2 3),(7891,.vote 3 4),(2797,.nested 3 4)],0x1000000080ce347c100000005dca46dc100000005dca9ec0100000004c48a7f0100000003e8723261000000029afff40100000001f43ff70100000003204ae0c100000001f4323b61000000012c26610100000000c819960100000002f852f1c1000000025841c58100000000c819960100000000c80e9981000000000000000,0xed27b968ea8c0c00,7⟩,
  ⟨⟨[0,1,0,3,3,7],⟨[0],[]⟩⟩,[(2519,.height 4),(3406,.height 5),(47502,.vote 1 2),(25021,.vote 2 3),(14259,.vote 3 4),(6174,.vote 4 5),(1120,.nested 3 4)],0x100000005eef96c01000000049bf16e010000000483e9160100000003da6517010000000338e3e0010000000237489c0100000001d5d6520100000001ec9c66010000000157c07d01000000012456de0100000000c2e4940100000000f036240100000000500d2a0100000000501bd001000000000000000,0x178c9d3660d300c801c000,8⟩,
  ⟨⟨[0,1,0,3,3,11,1],⟨[0],[]⟩⟩,[(11313,.height 6),(21744,.vote 1 2),(26086,.vote 2 3),(3245,.vote 3 4),(21048,.vote 5 6),(3681,.both 2 3),(1840,.successor 3),(3681,.both 4 5),(7361,.nested 5 6)],0x10000000c09745bc1000000097a64a771000000076561cee100000006bfadc3a100000005f4ccae81000000069fd5c691000000046a8f0a71000000062ea2b8710000000388618fb1000000046a8f0a7100000002a656592100000003f98830e100000002354e630100000002354e630100000000e222a001000000079ec73bc100000005f1da277100000003a83493a1000000034e64ce8100000003f96de6910000000235387a71000000031729887100000001530affb10000000235387a7100000000e2111921000000023546361100000000e21c15a100000000e21c15a1000000000000000,0x3102040800000,5⟩,
  ⟨⟨[0,1,0,3,3,11,3],⟨[0],[]⟩⟩,[(6867,.height 6),(35901,.vote 1 2),(30938,.vote 2 3),(5800,.vote 3 4),(10439,.vote 5 6),(2234,.both 2 3),(1117,.successor 3),(2234,.both 4 5),(4469,.nested 5 6)],0x10000000777f3795100000005e59f651100000004807157d100000003fbe43cd100000003c0a886d1000000040544bb6100000002ae30f10100000003c0b8a6a10000000224fba6a100000002ae30f101000000019bba15c100000002698008c100000001570d06d100000001570d06d1000000008936f40100000003c0c2da81000000022502f04100000002699fdf610000000157278f0100000001e07850a100000000cdf244a10000000157278f0100000000894c2dc1000000015710aba1000000008939de41000000008939de41000000000000000,0x61003080000000000000,5⟩,
  ⟨⟨[0,1,0,3,3,11,4],⟨[0],[]⟩⟩,[(3014,.height 4),(3014,.height 5),(3014,.height 6),(53510,.vote 1 2),(31881,.vote 2 3),(5567,.vote 3 4)],0x100000007bf517e0100000005b9ee520100000005feea7a01000000052306ba81000000044443240100000003b48b2601000000030814c201000000030814c201000000023edff801000000023edff80100000001af27fa01000000023edff80100000001af27fa010000000102b1960100000000ac766401000000040ac65801000000035e4ff40100000002b1d9900100000001af27fa010000000102b1960100000000ac76640100000000ac766401000000000000000,0x1840062102000000,7⟩,
  ⟨⟨[0,1,0,3,3,11,5],⟨[0],[]⟩⟩,[(2772,.height 4),(2772,.height 5),(2772,.height 6),(54036,.vote 1 2),(31566,.vote 2 3),(5695,.vote 3 4),(387,.vote 5 6)],0x100000007414a4f01000000056571e70100000005c046774100000004d25a43410000000402b4ea01000000036862140100000002da60518100000002eafc07010000000226dc8201000000021bca0901000000019d2561810000000210b79001000000018c89ac0100000000edec3401000000009e9d78010000000319135801000000027a75e001000000018c89ac0100000000edec3401000000009e9d7801000000009e9d7801000000000000000,0x30804620808000000,7⟩,
  ⟨⟨[0,1,0,3,3,11,7],⟨[0],[]⟩⟩,[(2080,.height 4),(2080,.height 5),(2080,.height 6),(50174,.vote 1 2),(33623,.vote 2 3),(4222,.vote 3 4),(5741,.vote 5 6)],0x1000000060b3dc00100000004a62f800100000004a62f800100000003f3a860010000000341214001000000028e9a2001000000025317c00100000002ca1c800100000001dc13000100000001a090a00100000001650e4001000000018cba800100000001298be00100000000b2872001000000007704c00100000001dc13000100000001298be00100000000b2872001000000007704c001000000007704c001000000000000000,0x38000a00000000020000,7⟩,
  ⟨⟨[0,1,0,3,3,11,11],⟨[0],[]⟩⟩,[(793,.height 4),(5878,.height 6),(44101,.vote 1 2),(34497,.vote 2 3),(4203,.vote 3 4),(2525,.vote 5 6),(2290,.wait 2 3 2),(628,.successor 3),(3373,.nested 5 6),(1712,.slope 4 5)],0x1000000058d06a6c10000000403046941000000033dca25c100000002c072bec1000000025512f3c10000000358cefe4100000001fb79548100000002ba926141000000019bf741c1000000029fb34c41000000018a08cd810000000285002941000000016657d70100000001665436e1000000008f56560100000001d7b7024100000000b910b5810000000166467b41000000008f4b598100000001665436e1000000008f565601000000008f536f81000000000000000,0x221202200000,6⟩,
  ⟨⟨[0,1,0,3,3,11,15],⟨[0],[]⟩⟩,[(2054,.height 4),(2054,.height 5),(2054,.height 6),(49376,.vote 1 2),(37239,.vote 2 3),(5000,.vote 3 4),(2223,.vote 5 6)],0x100000005f7e6940100000004974ee80100000004974ee80100000003e70312010000000336b73c0100000002866b6601000000024ba7740100000002c12f580100000001d61f9001000000019b5b9e01000000016097ac010000000187c4f8010000000125d3ba0100000000b04bd601000000007587e4010000000125d3ba01000000007587e401000000007587e401000000000000000,0x7840002000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,1,0,3,3,11,19],⟨[0],[]⟩⟩,[(3145,.height 5),(4231,.height 6),(39901,.vote 1 2),(32913,.vote 2 3),(13622,.vote 3 4),(2930,.both 2 3),(2172,.nested 3 4),(1086,.successor 4)],0x100000006f8211c010000000545bf9ec100000003f377b4a10000000374443aa10000000329d5364100000003ddcbd9110000000257dc740100000003ddd8d9310000000257e285210000000329d7cfe100000001c1e557010000000257e440e1000000010df0010100000001c1ebd71100000000b3f556010000000275ea46c1000000010df5344100000001c1ebd71100000000b3f5560100000000b3fa8941000000000000000,0x300a8400000000,5⟩,
  ⟨⟨[0,1,0,3,3,11,23],⟨[0],[]⟩⟩,[(3261,.height 5),(3261,.height 6),(36838,.vote 1 2),(39594,.vote 2 3),(17046,.vote 3 4)],0x1000000063210b70100000004bcdf9b0100000004bcdf9b010000000402470d010000000347ae7f0100000002ea623801000000026dfc84010000000347ae7f01000000026dfc8401000000026dfc840100000001d27d63010000000175311c010000000117e4d5010000000117e4d50100000000ba988e010000000117e4d50100000000ba988e01000000000000000,0x4260000000,6⟩,
  ⟨⟨[0,1,0,3,3,11,27],⟨[0],[]⟩⟩,[(3921,.height 5),(3921,.height 6),(44095,.vote 1 2),(32639,.vote 2 3),(11839,.vote 3 4),(3585,.wait 2 3 2)],0x100000006cc6b8c8100000004f874a0c10000000418141b01000000039e48e80100000003247db50100000004d201e0b100000002ebdf14010000000418181ac10000000244212f0100000003f1a65aa10000000230e74f0100000002ebe513a100000001508ac9010000000230ec4eb100000000e05c86010000000230ec4eb100000000e05c860100000000e06085c1000000000000000,0x402000000,5⟩,
  ⟨⟨[0,1,0,3,3,11,31],⟨[0],[]⟩⟩,[(3349,.height 5),(3349,.height 6),(35366,.vote 1 2),(35260,.vote 2 3),(15662,.vote 3 4),(3663,.nested 1 2),(3349,.wait 2 3 2)],0x10000000523fc6b01000000035e5945c100000004e75693c10000000404860081000000029eb5a90100000002fe8af531000000027ec56401000000029eb7a7c100000001df140b01000000027ec7b7e100000001df140b01000000017f45ba71000000011f726d01000000011f746bc100000000bfa19e0100000000bfa19e01000000000000000,0x80000000,6⟩,
  ⟨⟨[0,1,0,3,3,11,43],⟨[0],[]⟩⟩,[(7714,.height 6),(37707,.vote 1 2),(31329,.vote 2 3),(7729,.vote 3 4),(187,.successor 0),(373,.successor 1),(3810,.both 2 3),(3717,.successor 3),(3810,.both 4 5),(3624,.successor 5)],0x100000008d2df0ea100000006fece536100000004d5b47a610000000460a1c6610000000455fdada1000000050753c941000000030c2d7d0100000003a846da6100000001d426f5e1000000030c2d7d01000000015f1b5341000000041d2607c1000000024914ea11000000024914ea1100000000ea081c010000000249158e2100000000ea089f4100000000ea089f41000000000000000,0x2040000,5⟩,
  ⟨⟨[0,1,0,3,3,11,47],⟨[0],[]⟩⟩,[(7181,.height 6),(35223,.vote 1 2),(41394,.vote 2 3),(7831,.vote 3 4),(1498,.successor 3),(4186,.both 4 5),(2688,.successor 5)],0x1000000083f6a864100000006ced07e110000000633d51ab1000000056661e3b100000004cc97cdd100000004045cb451000000035901e301000000030343e12100000002022c7321000000020228d5d100000001819e534100000003590782610000000282c6dc510000000181a325010000000101176e010000000101214241000000000000000,0x8100000,5⟩,
  ⟨⟨[0,1,0,3,3,11,59],⟨[0],[]⟩⟩,[(8500,.height 6),(38507,.vote 1 2),(28901,.vote 2 3),(5072,.nested 1 2),(9510,.wait 2 3 2),(6340,.successor 3),(3170,.successor 5)],0x100000007be683b01000000055c6f5481000000042b729a010000000392f4840100000002fa766e0100000004c3f13e810000000261f8580100000004c3f13e810000000261f8580100000003f89ebdc100000001c97a420100000003f89ebdc100000001c97a420100000002fa7720210000000130fc2c010000000130fcba81000000000000000,0x4200000,5⟩,
  ⟨⟨[0,1,0,3,3,11,63],⟨[0],[]⟩⟩,[(9062,.height 6),(43688,.vote 1 2),(47250,.vote 2 3)],0x1000000091d64a2010000000716dc7e010000000716dc7e010000000613986c010000000510545a010000000510545a01000000040d1048010000000613986c01000000040d104801000000040d1048010000000309cc3601000000040d1048010000000309cc36010000000309cc36010000000206882401000000000000000,0x0,5⟩,
  ⟨⟨[0,1,0,3,3,15,1],⟨[0],[]⟩⟩,[(16431,.height 6),(44277,.vote 1 2),(23031,.vote 5 6),(1816,.wait 4 5 4),(10059,.nested 5 6),(4386,.slope 4 5)],0x10000000d7e03f5c100000009a7c974810000000b2c2fe341000000099e0a3a810000000784df06410000000784df06410000000561f49801000000071f03e50100000005b269e1c100000005b269e1c10000000445cfde81000000038f8bd981000000016c9bd801000000071546a9c100000004aba6c10100000004a1e78701000000033f0a3ec1000000033f0a3ec100000001d26dbc8100000002d9305d010000000222e445c10000000222e445c1000000016c982e81000000016ca0d601000000000000000,0x6000000000,5⟩,
  ⟨⟨[0,1,0,3,3,15,3],⟨[0],[]⟩⟩,[(10883,.height 6),(58693,.vote 1 2),(610,.vote 3 4),(18954,.vote 5 6),(237,.wait 4 5 4),(6690,.nested 5 6),(3933,.slope 4 5)],0x10000000833468af100000005c48b98f1000000069aefea310000000563927131000000045cb18c11000000045cb18c1100000002f4d77f3100000004af91d80100000003bfa89b8100000003bfa89b8100000002cfbf5f010000000257c2287100000000efece601000000027cd14541000000018cedab61000000018cedab61000000009d0a118100000001dfcb26010000000167d85c810000000167d85c8100000000efe5930100000000efe1a0c1000000000000000,0x6000100180000000000000,5⟩,
  ⟨⟨[0,1,0,3,3,15,4],⟨[0],[]⟩⟩,[(1519,.height 4),(20260,.height 6),(37599,.vote 1 2),(101,.vote 3 4),(13520,.nested 1 2),(8260,.successor 2),(12000,.nested 5 6),(6741,.slope 4 5)],0x10000000df700af01000000074f6814010000000f93f4fe010000000b8f4e65c10000000576cad2010000000576cc0a81000000039e2f4581000000049d788b0100000003b12d550100000003b12e8d8100000002c4e3d481000000049d9a3c0100000001d8a418010000000cf9ef0a01000000093dcef901000000039e2b9c0100000001c58ed70100000002c4e02b0100000001d895720100000001d8a41801000000000000000,0x1010400000,5⟩,
  ⟨⟨[0,1,0,3,3,15,5],⟨[0],[]⟩⟩,[(1162,.height 4),(18904,.height 6),(40506,.vote 1 2),(1620,.vote 5 6),(12438,.nested 1 2),(7628,.successor 2),(11275,.nested 5 6),(6466,.slope 4 5)],0x10000000d2db9b4c100000006f15c45c10000000dbf1d18d10000000aef16509100000005462d2441000000052ef98161000000037a84b7a10000000496a847c100000003c5b64a4100000003ae82a76100000002d44b01a1000000044344038100000001b488ee01000000086306ac010000000334eba3c10000000180733081000000028eb1edc100000001b4769e8100000001b47a4801000000000000000,0x1020800000,5⟩,
  ⟨⟨[0,1,0,3,3,15,7],⟨[0],[]⟩⟩,[(1068,.height 4),(15332,.height 6),(48486,.vote 1 2),(2627,.vote 3 4),(1821,.vote 5 6),(10175,.nested 1 2),(6226,.successor 2),(9107,.nested 5 6),(5158,.slope 4 5)],0x10000000b65e7566100000005d54ff6c10000000ac42ee2c10000000835376081000000047b806041000000046173fae100000002fd384d2100000003d84776c1000000033098764100000003168c10e1000000026470f921000000037a909e81000000016432860100000002af2397c1000000014ae4408100000002165c43c100000001643d82810000000164412c01000000000000000,0x21080600000000,6⟩,
  ⟨⟨[0,1,0,3,3,15,11],⟨[0],[]⟩⟩,[(121,.height 4),(5625,.height 6),(51282,.vote 1 2),(32244,.vote 2 3),(1419,.vote 3 4),(3805,.vote 5 6),(3424,.nested 5 6),(2080,.slope 4 5)],0x100000004a88f6901000000035fc57d01000000035fc57d0100000002bb6087010000000216fb91010000000247f6a101000000018b14230100000002918c850100000001c6b3cf0100000001f7aedf010000000179c4fc01000000013adb0701000000007df1360100000000ce22ff010000000050391c0100000000bcd3d801000000007de29001000000007df13601000000000000000,0x4028020004000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,1,0,3,3,15,15],⟨[0],[]⟩⟩,[(2733,.height 4),(3077,.height 5),(4761,.height 6),(73950,.vote 1 2),(7428,.vote 3 4),(7879,.vote 5 6),(172,.slope 4 5)],0x100000008de7aad0100000006c577170100000007f3e7680100000006c5771701000000059706c601000000055329ba01000000043c53e401000000047dbb0e0100000003a267980100000003a267980100000002c7142201000000022450a70100000001106d3601000000019342dd0100000000a639b60100000000a639b601000000000000000,0x38081c44300881080180000,7⟩,
  ⟨⟨[0,1,0,3,3,15,19],⟨[0],[]⟩⟩,[(4151,.height 5),(4151,.height 6),(50648,.vote 1 2),(20740,.vote 2 3),(20310,.vote 3 4)],0x100000007e2f025010000000607e4d1010000000607e4d101000000051a5f2701000000042cd97d0100000004054336010000000317bd8c0100000003f17812810000000317bd8c010000000317bd8c010000000251ce29010000000164487f0100000000ed85aa010000000251ce29010000000164487f010000000164487f0100000000ed85aa01000000000000000,0x100020000000,5⟩,
  ⟨⟨[0,1,0,3,3,15,23],⟨[0],[]⟩⟩,[(8035,.height 5),(8035,.height 6),(49564,.vote 1 2),(3682,.vote 3 4),(6577,.vote 5 6),(16070,.nested 1 2),(8035,.successor 2)],0x10000000c8e48ef0100000006492eaf010000000deb3083810000000ac6992c0100000005634c9601000000055f3827010000000453b3c70100000005634c9601000000047d6a7d01000000047d6a7d01000000039788640100000002b1a64b0100000001cbc4320100000002b1a64b0100000001cbc43201000000000000000,0x1000000,5⟩,
  ⟨⟨[0,1,0,3,3,15,27],⟨[0],[]⟩⟩,[(3785,.height 5),(3785,.height 6),(50248,.vote 1 2),(20887,.vote 2 3),(18224,.vote 3 4),(1604,.nested 1 2),(1467,.wait 2 3 2)],0x100000006a7e4e98100000004d7ea86410000000583f8d801000000049c001401000000037aaa410100000003aa8e990100000002d1ee740100000003ff56304100000002a215eb0100000002d1f8c921000000021d72d7010000000144de810100000000d89456010000000144e75c4100000000d8945601000000000000000,0x800000,5⟩,
  ⟨⟨[0,1,0,3,3,15,31],⟨[0],[]⟩⟩,[(5846,.height 5),(5846,.height 6),(45975,.vote 1 2),(9424,.vote 2 3),(12118,.vote 3 4),(3254,.vote 5 6),(11691,.nested 1 2),(5846,.successor 2)],0x100000009ccdfba81000000053a19b6010000000a2059f7c100000007d6fe488100000003eb884c0100000003b4101a0100000002fa1e8a0100000004773c75010000000328ab0b010000000328b9b101000000028169a90100000001f5c42601000000014e82c401000000014e82c401000000000000000,0x800000800,6⟩,
  ⟨⟨[0,1,0,3,3,15,47],⟨[0],[]⟩⟩,[(8961,.height 6),(74775,.vote 1 2),(8178,.vote 3 4),(8067,.vote 4 5),(19,.wait 4 5 4)],0x10000000901e898e100000007b665478100000008b88a1c2100000007b829c92100000006b7d683c10000000600ba92410000000500e5684100000004ffb4fb0100000003ffdfd10100000003ffdfd10100000003000aa70100000002032180810000000200c0a6010000000001306d41000000000000000,0x0,5⟩,
  ⟨⟨[0,1,0,3,3,15,63],⟨[0],[]⟩⟩,[(14118,.height 6),(85882,.vote 1 2)],0x10000000c9f5a9001000000097783ec010000000b0b6f3e01000000097783ec0100000007e3989a0100000007e3989a01000000064fad480100000007e3989a01000000064fad4801000000064fad480100000004bbc1f60100000004bbc1f6010000000327d6a401000000000000000,0x0,5⟩,
  ⟨⟨[0,1,0,3,3,19],⟨[0],[]⟩⟩,[(17202,.height 5),(19966,.vote 1 2),(4891,.vote 2 3),(30418,.vote 3 4),(8216,.wait 2 3 2),(13761,.nested 3 4),(5546,.successor 4)],0x10000000e756406010000000c2a6e826100000008552f94c100000007541826c1000000075419fb810000000717eb5c01000000034fb89a010000000ac0e207c100000005c460936100000005c47a6881000000029af6300100000005d759a561000000020223df810000000202388a01000000000000000,0xd4000,5⟩,
  ⟨⟨[0,1,0,3,3,23],⟨[0],[]⟩⟩,[(16532,.height 5),(11367,.vote 1 2),(17080,.vote 2 3),(40850,.vote 3 4),(9447,.nested 3 4),(4723,.successor 4)],0x10000000f688a3f010000000e14a0baa10000000c2426a5410000000a4b2aa941000000093ce0ef8100000005475c7c8100000003f58473010000000a8ed47041000000069945eb2100000003f593190100000002a3b7660100000002a3b3bc81000000000000000,0xe98000,6⟩,
  ⟨⟨[0,1,0,3,3,27],⟨[0],[]⟩⟩,[(11937,.height 5),(23774,.vote 1 2),(6934,.vote 2 3),(25799,.vote 3 4),(5652,.nested 1 2),(11774,.wait 2 3 2),(9420,.nested 3 4),(4710,.successor 4)],0x10000000a801014010000000744f9af8100000005a77a330100000004d8aebf010000000409e34b01000000056263b3c1000000026c4c630100000005a7716d81000000026c5b09010000000409c9ae21000000019d884201000000019d7f7c81000000000000000,0x2a000,5⟩,
  ⟨⟨[0,1,0,3,3,31],⟨[0],[]⟩⟩,[(12235,.height 5),(21214,.vote 1 2),(19206,.vote 2 3),(47344,.vote 3 4)],0x10000000c4e6a5901000000099252b701000000099252b701000000083446e60100000006d63b150100000005782f4401000000041a23730100000006d63b1501000000041a237301000000041a23730100000002bc17a201000000000000000,0x640000,5⟩,
  ⟨⟨[0,1,0,3,4],⟨[0],[]⟩⟩,[(22130,.height 4),(66804,.vote 1 2),(11065,.slope 3 4)],0x100000008a8015d0100000003b5b7710100000003b5b77101000000027924f601000000013c927b0100000003b5b77101000000027924f60100000004f249ec0100000003b5b77101000000027924f601000000000000000,0x1e00,7⟩,
  ⟨⟨[0,1,0,3,5],⟨[0],[]⟩⟩,[(21396,.height 4),(65010,.vote 1 2),(2896,.vote 2 3),(10698,.slope 3 4)],0x1000000085e8172010000000396377a0100000004c849f801000000026424fc010000000132127e010000000396377a01000000026424fc010000000396377a01000000026424fc01000000000000000,0x700,6⟩,
  ⟨⟨[0,1,0,3,7],⟨[0],[]⟩⟩,[(18411,.height 4),(66791,.vote 1 2),(5593,.vote 2 3),(9205,.slope 3 4)],0x10000000733a4a80100000003162846010000000524e67701000000031628460100000001076a15010000000316284601000000020ec58401000000020eb6de01000000000000000,0xe20,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,1,0,3,11],⟨[0],[]⟩⟩,[(9401,.height 4),(46173,.vote 1 2),(29463,.vote 2 3),(3150,.nested 1 2),(7875,.wait 2 3 2),(3938,.successor 3)],0x100000006b77eac8100000004463ca241000000030d8f588100000002713f7a0100000001d4f34501000000030d8965110000000138986a010000000138a24d41000000000000000,0x90,5⟩,
  ⟨⟨[0,1,0,3,15],⟨[0],[]⟩⟩,[(29087,.height 4),(49980,.nested 1 2),(20933,.successor 2)],0x10000000ee5dba80100000000eddd8e010000001980b61901000000119bffda0100000002bbdd0a0100000000eb939e0100000001d2935c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,0,4],⟨[0],[]⟩⟩,[(31879,.height 3),(49898,.nested 1 2),(18223,.successor 2)],0x10000000f8f07c30100000001925fd0010000001c8afb2881000000140bc9cb01000000030d67100100000014e97980810000000df0fbab01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,5],⟨[0],[]⟩⟩,[(31045,.height 3),(49904,.nested 1 2),(19052,.successor 2)],0x10000000f5e9f2f0100000001622a81010000001b9dbb1301000000134de6f40100000002ae3eb6010000000df1698801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,0,7],⟨[0],[]⟩⟩,[(31528,.height 3),(49919,.nested 1 2),(18552,.successor 2)],0x10000000f78280c81000000017c7576010000001ab8b688c1000000124c39608100000002e67e2001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,0,0],⟨[],[0]⟩⟩,[(26741,.height 5),(10646,.vote 2 3),(12320,.vote 3 4),(12320,.vote 3 5),(7247,.nested 2 3),(13044,.nested 3 4),(17682,.nested 4 5)],0x100000015a0973fa100000011fb96fb610000000b22dbf241000000091c8e6641000000050fdd55410000000e8a6c5e610000000be89689a1000000061305f001000000050fe1e92100000002065c32010000000e8a5665610000000be8843a210000000612f74a01000000050fd8c161000000020654df0100000007b19b5c410000000612f3a08100000002064d8c010000000206588881000000000000000,0x4,3⟩,
  ⟨⟨[0,1,1,0,0],⟨[0],[]⟩⟩,[(17536,.height 4),(17004,.vote 1 2),(25339,.vote 2 3),(15219,.vote 3 4),(4752,.nested 1 2),(8554,.nested 2 3),(11596,.nested 3 4)],0x10000000d471fc80100000007f77aef0100000006a384e78100000003fbb9ce01000000081969750100000006a384e7810000000351c273c10000000351b94c010000000153e3b80100000009b177208100000007f790e80100000003fbcfc7010000000351cb9b810000000153f25e01000000050ba6d78100000003fbb9ce010000000153eb0b010000000153e3b801000000000000000,0x18d0,6⟩,
  ⟨⟨[0,1,1,0,1],⟨[],[0]⟩⟩,[(23260,.height 5),(17235,.vote 2 3),(18858,.vote 3 4),(6848,.vote 4 5),(5991,.nested 2 3),(10784,.nested 3 4),(17022,.both 4 5)],0x10000001341fe25f100000010863c93310000000a0b2d75c1000000085ea0977100000005059796410000000a4419f2f1000000085e9c4e91000000042f518371000000042f4cef9100000001ac87dcc10000000a0b265ec1000000050595df81000000042f4cef9100000001ac87dcc100000005058ec88100000001ac86260100000001ac827c81000000000000000,0x22,4⟩,
  ⟨⟨[0,1,1,0,3],⟨[],[0]⟩⟩,[(15592,.height 5),(19877,.vote 2 3),(32998,.vote 3 4),(15260,.vote 4 5),(613,.nested 2 3),(5242,.nested 3 4),(10417,.both 4 5)],0x10000000de8592bd10000000bf33e374100000007f77e8f2100000004a5cfe87100000003fbc7b2e1000000069ab7f891000000054f93a1d10000000351bc08c100000001fdeca5510000000153ed3ba100000003fbb6dc410000000153ed3ba10000000153dc6501000000000000000,0x400,4⟩,
  ⟨⟨[0,1,1,0,5],⟨[],[0]⟩⟩,[(9983,.height 4),(16456,.height 5),(33398,.vote 2 3),(25917,.vote 3 4),(8844,.nested 2 3),(4422,.successor 3),(980,.wait 4 5 4)],0x10000001385219101000000114bd8d18100000009e23126810000000b1e7b8081000000062d5a7d4100000009a2dc1d0100000008a5dc0c0100000003b4c5be01000000062d5be181000000027883d401000000062d6cccc10000000278915d010000000278927a01000000000000000,0x60,5⟩,
  ⟨⟨[0,1,1,0,7],⟨[],[0]⟩⟩,[(17047,.height 5),(45267,.vote 2 3),(27752,.vote 3 4),(1792,.vote 4 5),(8142,.wait 4 5 4)],0x10000000e88cf84010000000c8b3de8c100000008901ab24100000006d5d343c10000000546d3842100000005f8a5020100000004f9ded70100000002fc52810100000002fc52810100000001fd8c560100000001fd96e081000000000000000,0x40,4⟩,
  ⟨⟨[0,1,1,0,8],⟨[],[0]⟩⟩,[(27571,.height 2),(38918,.height 5),(142,.nested 2 4),(22199,.nested 3 4),(11170,.successor 4)],0x10000002b6a3a0121000000221c96e86100000014ac8233c100000014ac7cb581000000094d929e01000000247032b8f10000001be8ff43410000000f816fd7a10000000f816b43c10000000633c0d80100000015b542ff210000000f8178ff610000000633cbd4810000000633c82b01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,0,9],⟨[],[0]⟩⟩,[(27858,.height 2),(484,.height 3),(38808,.height 5),(21900,.nested 3 4),(10950,.successor 4)],0x10000002b966ed681000000223f55418100000014c193e10100000014c17de8010000000957124201000000255c6654010000001c054cbf010000000f9130bd810000000f911e6e01000000063a0c2c010000000f9130bd81000000063a1ad201000000063a0c2c01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,0,11],⟨[],[0]⟩⟩,[(30340,.height 5),(13832,.nested 2 3),(42927,.nested 3 4),(12902,.successor 4)],0x100000017ba8ab3e10000001215464ca10000000afddbe68100000005f44bba010000000204edfc010000002091118d010000001901e88cc10000000fffe4e3a100000009b60eaa0100000003e5cf740100000008e6e7a881000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,1,1,0,13],⟨[],[0]⟩⟩,[(25587,.height 5),(28754,.nested 2 3),(35464,.nested 3 4),(10195,.successor 4)],0x1000000147a795d41000000104abfcac1000000055806d80100000009e5683f0100000001ca9094010000001c4a75d301000000166b76fa8100000008a45f30010000000e57bac4c10000000370bcc0010000000808a57701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,0,15],⟨[],[0]⟩⟩,[(21484,.height 5),(30298,.nested 2 3),(34705,.nested 3 4),(13514,.successor 4)],0x10000001353661e610000000f4a93a72100000003f22f2d81000000097ca2f50100000000f4ca040100000016b1323c6100000011ccbbbe210000000598b33d810000000b2327050100000001c80c0c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,0,1],⟨[0],[]⟩⟩,[(11537,.height 4),(16397,.vote 1 2),(35819,.vote 2 3),(20995,.vote 3 4),(2704,.nested 1 2),(4866,.nested 2 3),(7681,.both 3 4)],0x1000000087bf78d61000000053aeab521000000045bd8a01100000002bb4594e1000000050a166db100000004113cc401000000022dd4ef41000000022df0668100000000fcf233a100000004882ebee10000000244141a4100000001e37b1f0100000000c1612da100000002440b360100000000c151bf0100000000c167b801000000000000000,0x3c1e00,8⟩,
  ⟨⟨[0,1,1,0,3],⟨[0],[]⟩⟩,[(7876,.height 4),(20121,.vote 1 2),(42844,.vote 2 3),(26441,.vote 3 4),(878,.nested 2 3),(1840,.both 3 4)],0x100000006b6b2ea0100000004dfbb6f0100000003a21c4d01000000030106e601000000037308720100000002a6f1218100000001deb858010000000209f17b0100000001611f060100000000bc5e5d01000000003ec8da01000000003ecca901000000000000000,0xb81e4800,8⟩,
  ⟨⟨[0,1,1,0,5],⟨[0],[]⟩⟩,[(3802,.height 3),(6843,.height 4),(21233,.vote 1 2),(46315,.vote 2 3),(18767,.vote 3 4),(3041,.nested 1 2)],0x1000000082863af81000000059bc6980100000005f2b9cf6100000003e8abe00100000003fe6c1cc1000000035064b881000000019d54fd0100000002f95609e100000001878f4201000000021fd3aa6100000000d98d5c0100000000d9825f81000000000000000,0x33660,7⟩,
  ⟨⟨[0,1,1,0,7],⟨[0],[]⟩⟩,[(7256,.height 4),(29907,.vote 1 2),(38124,.vote 2 3),(24709,.vote 3 4),(4,.both 3 4)],0x1000000067c9f308100000004dd69d201000000040da939c1000000033e34738100000004dce58f41000000040d6a5341000000026e73db41000000026e73db41000000019efac68100000000003ee681000000000000000,0x3660,7⟩,
  ⟨⟨[0,1,1,0,8],⟨[0],[]⟩⟩,[(21610,.height 4),(33246,.nested 1 2),(33246,.nested 2 3),(11898,.successor 3)],0x10000000e43f3e701000000030f6f15010000000a7dc909010000000124dab40100000017276e7c41000000125a64b24100000005092424410000000da163b101000000022bb9a00100000010b84a65010000000d011d6b0100000001db967d010000000949f07101000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,0,9],⟨[0],[]⟩⟩,[(21328,.height 4),(33247,.nested 1 2),(33247,.nested 2 3),(12177,.successor 3)],0x10000000e3350de8100000002fef0ab810000000a6d594581000000011493390100000016cf497ba100000012124541a100000004e10880a10000000d61427481000000020b9fda010000000d01370d8100000001db9a2681000000094a02c081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,0,11],⟨[0],[]⟩⟩,[(18994,.height 4),(33376,.nested 1 2),(33198,.nested 2 3),(14431,.successor 3)],0x10000000d9e2f6101000000026d3e160100000009efc39d01000000008f899b01000000139bc027010000000f64ac4181000000038b4421c10000000adae20b01000000010518d20100000001d0b74901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,0,13],⟨[0],[]⟩⟩,[(20768,.height 4),(31752,.nested 1 2),(34002,.nested 2 3),(13477,.successor 3)],0x10000000ea7b0210100000003538e0c0100000009cb7c810100000000de807301000000166ddbc58100000011c05cef0100000004d8f0aa010000000c2178000100000001a131c20100000008df147c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,0,15],⟨[0],[]⟩⟩,[(19315,.height 4),(32432,.nested 1 2),(33670,.nested 2 3),(14582,.successor 3)],0x10000000e0f14bf0100000002c9e1e80100000009b11b9301000000009466b90100000014595616810000001005c3450100000003beba92010000000aa5f43d01000000010ed30e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,1,0],⟨[],[0]⟩⟩,[(25603,.height 5),(15332,.vote 2 3),(10604,.vote 3 4),(12104,.vote 4 5),(6938,.nested 2 3),(12489,.nested 3 4),(16930,.nested 4 5)],0x100000015adc4f78100000012e31f23410000000b787e3fa100000009b15d7e0100000005d0d9050100000009b15d7e0100000004d8b352e100000004d8a5974100000001f045e6010000000d743c3e410000000ba1b95d0100000005d0e4018100000004d8aebf0100000001f04d390100000005d0d1b20100000001f0498f8100000001f03e9301000000000000000,0x8,3⟩,
  ⟨⟨[0,1,1,1,0],⟨[0],[]⟩⟩,[(13031,.height 4),(18552,.vote 1 2),(25024,.vote 2 3),(26282,.vote 3 4),(3265,.nested 1 2),(5878,.nested 2 3),(7967,.nested 3 4)],0x10000000a004d03010000000621e68801000000051c33e701000000032d07fc8100000004d62024e1000000028e356ac1000000028e1e87610000000121c3b0010000000654c4fe0100000005793e430100000002bc9b78010000000247caaf0100000000e9809c8100000002bcbc6d8100000000e99a3f0100000000e987ef81000000000000000,0x1990,6⟩,
  ⟨⟨[0,1,1,1,1],⟨[],[0]⟩⟩,[(20150,.height 5),(20133,.vote 2 3),(18016,.vote 3 4),(13087,.vote 4 5),(5461,.nested 2 3),(9829,.nested 3 4),(13324,.nested 4 5)],0x100000010b5a13e010000000f41cc088100000009277a6b8100000007a0f3bfe10000000493c2b40100000007a0d848a100000003d069da6100000003d07c29e10000000186963c0100000009277318810000000493b7b78100000003d07c29e10000000186963c010000000493b0648100000001868b3f81000000018699e581000000000000000,0x2a8,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,1,1,1,3],⟨[],[0]⟩⟩,[(8290,.height 5),(24606,.vote 2 3),(37461,.vote 3 4),(29239,.vote 4 5),(1,.nested 3 4),(402,.both 4 5)],0x10000000848dea121000000075c8b188100000005807b11c10000000481de6fe100000003a2ba39c100000002a60e7f6100000001c530504100000002a5e0b8a100000001c50bb141000000003157fe010000000018a2d7410000000000124f81000000000000000,0x1f4700800,8⟩,
  ⟨⟨[0,1,1,1,5],⟨[],[0]⟩⟩,[(26908,.height 5),(70661,.vote 2 3),(35,.nested 2 3),(2396,.both 4 5)],0x100000012b5ae63810000000fb9203c8100000009aadc3a8100000006b287740100000006ab04d8810000000db6019141000000083aeae4c10000000589abea810000000584aa2d8100000000982f128100000000932d5581000000000280de81000000000000000,0x200,4⟩,
  ⟨⟨[0,1,1,1,7],⟨[],[0]⟩⟩,[(22500,.height 5),(70000,.vote 2 3),(7499,.vote 4 5)],0x1000000119a067b010000000f164b8f010000000a0ed5b7010000000a0ed5b701000000078b1acb010000000c92a69c01000000078b30c401000000078b30c401000000050775d8010000000000000001000000000000000,0x800,4⟩,
  ⟨⟨[0,1,1,1,9],⟨[],[0]⟩⟩,[(529,.height 2),(42782,.height 5),(18685,.nested 2 4),(19108,.nested 3 4),(18896,.successor 4)],0x10000001f092844210000001d5cf483e100000011cbbd880100000011cbc30641000000080218380100000018064e26410000000d58d922810000000d58ddb6610000000556c494010000000d58cb66e10000000556b5ee010000000556b99781000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,1,11],⟨[],[0]⟩⟩,[(46253,.height 5),(14102,.vote 3 4),(26430,.nested 3 4),(13215,.successor 4)],0x1000000207df3c0810000001d89c4fd0100000019d88b73010000000ec4e628010000000b13ac9e01000000189d749b810000001276168a410000000b13ac9e01000000076273140100000007626bc101000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,1,13],⟨[],[0]⟩⟩,[(51238,.height 5),(9905,.nested 2 3),(22603,.gap 2 4),(4952,.successor 3),(11302,.successor 4)],0x100000022e94548c10000001f473769810000000fa399e0010000001a10c1b5410000000bbac20e010000001a109f87410000000bbaa4c201000000138c84ebe100000007d1ccf00100000007d1d09981000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,1,15],⟨[],[0]⟩⟩,[(34823,.height 5),(65177,.vote 2 3)],0x10000001b3e0ee3010000001759c39e010000000f912d14010000000f912d14010000000bace1cf0100000013757859010000000bace1cf010000000bace1cf0100000007c8968a01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,0],⟨[],[0]⟩⟩,[(23699,.height 5),(416,.vote 3 4),(57946,.vote 4 5),(6706,.wait 3 4 3),(11233,.nested 4 5)],0x100000010c34873010000000ddee6a7010000000b226d95c1000000096cdd7b41000000073658cb810000000588478e6100000002c94f6c010000000702b279010000000582f86301000000042b2707c1000000027596ed4100000001a3b9f38100000001a3b69f81000000000000000,0xe0000,5⟩,
  ⟨⟨[0,1,1,3,0,1],⟨[0],[]⟩⟩,[(16628,.height 5),(42,.vote 2 3),(38311,.vote 3 4),(19938,.vote 4 5),(4773,.wait 2 3 2),(7996,.nested 3 4),(12312,.both 4 5)],0x10000000c1051282100000009ed3015f100000008c0ac30010000000700869f0100000005d5b45e3100000003803b7d0100000007de006ad1000000066b428cb100000005423930a100000003e3ed008100000002eaefcbc100000002ead820b1000000012abe7f010000000765572c2100000005d795597100000004ab11738100000003804b220100000002ead820b1000000012abe7f0100000003e51baf2100000002ecb91bf100000001c0353601000000012ace2401000000012abb34c1000000000000000,0x1eed80000,7⟩,
  ⟨⟨[0,1,1,3,0,3],⟨[0],[]⟩⟩,[(12775,.height 5),(1693,.vote 2 3),(44557,.vote 3 4),(24635,.vote 4 5),(3210,.both 2 3),(5136,.nested 3 4),(7994,.both 4 5)],0x100000009a6f53c010000000855a967a10000000718b5166100000005e910ad8100000004ece586c1000000032b8a0ec100000006a4846fe1000000056acde7010000000463681d41000000034386966100000002767634a100000002767634a1000000013331004100000004227de6c1000000024f7dacc100000001eceb062100000000c5280e41000000023599c32100000000c52d904100000000c52d9041000000000000000,0x3eed800000,8⟩,
  ⟨⟨[0,1,1,3,0,5],⟨[0],[]⟩⟩,[(10663,.height 5),(8219,.vote 2 3),(50862,.vote 3 4),(21179,.vote 4 5),(2932,.nested 3 4),(6144,.both 4 5)],0x1000000092b6f0c0100000008361c0001000000072a1dc00100000005ca3bf4010000000365000101000000030a785c0100000004f012e9010000000405ed8101000000039d123e010000000328b399010000000269aa44010000000190c9ef01000000011c6b4a010000000346a63d010000000274fa160100000000d1a1c801000000013a91c90100000000d1b68601000000000000000,0x3ef74f2081004000,8⟩,
  ⟨⟨[0,1,1,3,0,7],⟨[0],[]⟩⟩,[(10988,.height 5),(7655,.vote 2 3),(50645,.vote 3 4),(23242,.vote 4 5),(2413,.nested 3 4),(5057,.both 4 5)],0x1000000099c3ae1c100000008a3517991000000078b442361000000063fa349a10000000407a12e71000000037dd83ee100000005b723c41100000004b728265100000003b72c8891000000038fe428d1000000029a8ae0e10000000207b228d10000000168a48da10000000205b5a0c100000000ac8f23a100000000ac975981000000000000000,0x7bb4f00000000,7⟩,
  ⟨⟨[0,1,1,3,0,11],⟨[0],[]⟩⟩,[(9676,.height 5),(10195,.vote 2 3),(50606,.vote 3 4),(23033,.vote 4 5),(117,.successor 1),(3186,.both 2 3),(3186,.both 4 5)],0x1000000085b91efc10000000797db76010000000610694f41000000054cb0544100000005ab28e64100000003c5395bc1000000041d1999e1000000036d777981000000030b9b146100000001e60302410000000184241be100000002d59473210000000180c2994100000001e942672100000000c3b4294100000000c3b42941000000000000000,0x383970200000,7⟩,
  ⟨⟨[0,1,1,3,0,15],⟨[0],[]⟩⟩,[(6934,.height 5),(7311,.vote 2 3),(51505,.vote 3 4),(34132,.vote 4 5),(118,.both 4 5)],0x100000006f56d6ea1000000062ecbc6c100000005682a1ee100000004a188770100000003d68875a1000000031445274100000005554ca5e100000004924ac5e100000003cf48e5e1000000030c4705e100000002494525e100000002494525e1000000018682cbc100000000073f8fc1000000000000000,0xf68e0000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,1,1,3,0,16],⟨[0],[]⟩⟩,[(32403,.height 5),(9049,.nested 2 4),(40719,.nested 3 4),(17829,.successor 4)],0x10000001960a74f81000000125f89398100000012f40416c10000000d36841281000000045d4d0d8100000001bb840a01000000298eb0556100000020f9e18561000000186512b5610000001935808ec100000011e44fd081000000073b7515610000000341ee54010000001e569abb810000001762c31581000000106eeb6f810000001110acbcc10000000b6073288100000002873c2381000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,0,17],⟨[0],[]⟩⟩,[(32175,.height 5),(9049,.nested 2 4),(40721,.nested 3 4),(18055,.successor 4)],0x1000000195313f801000000125200de8100000012e6ab57410000000d29364f81000000044fdaab8100000001ae4c4001000000293a8bce6100000020b2a7e0e1000000182ac3f36100000018f4c5834100000011b07fa781000000071afc18610000000327f3f0010000001762fa0401000000106f100e810000001110e3ab410000000b6097c78100000002873c2381000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,0,19],⟨[0],[]⟩⟩,[(31163,.height 5),(8793,.nested 2 4),(40983,.nested 3 4),(19061,.successor 4)],0x1000000190545c1810000001204539d8100000012c753a8c10000000d00d7d68100000004026f55810000000173e0320100000027ad3c61610000001f5eddcb6100000017107f356100000017f03430c100000010dc4bec810000000673c2096100000002b47b6401000000105d2e6b810000000b735524810000000274eca381000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,0,21],⟨[0],[]⟩⟩,[(30630,.height 5),(11384,.nested 2 4),(38402,.nested 3 4),(19585,.successor 4)],0x1000000199d9f3881000000129cdcb001000000119174e0810000000c27d1fa01000000049b579f0100000001548c2d0100000027a43103010000001f73b49281000000174338220100000016441669810000000faab99b0100000006e23f41010000000277fffe010000001018166e810000000abab99f01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,0,23],⟨[0],[]⟩⟩,[(34016,.height 5),(10424,.nested 2 4),(39363,.nested 3 4),(16197,.successor 4)],0x10000001a1a4502c100000013198f4b8100000012b9efecc10000000d2e04c781000000051823dd0100000002162e7d010000002cac4f500100000023b9fb75c10000001ac7a79b810000001a37607ce100000012b9d734a100000008e2ffe70100000003fb9c82010000000aff760e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,0,27],⟨[0],[]⟩⟩,[(27794,.height 5),(7599,.nested 2 4),(42195,.nested 3 4),(22412,.successor 4)],0x100000017ea54e50100000010e9c5a1810000001283f31fc10000000c9326c88100000002e8a71a8100000000b18e1a010000002204463cc10000001a75859b4100000012e6c4f9c10000001416f411c10000000d97f65c8100000004285aaba10000000133f5e401000000021f85d881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,0,31],⟨[0],[]⟩⟩,[(28815,.height 5),(10078,.nested 2 4),(39720,.nested 3 4),(21387,.successor 4)],0x100000018d501cc8100000011d488820100000011b3cd9a010000000c1bbf280100000003d395ed0100000000eba2440100000024741cff010000001caaae648100000014b65af44100000013f78f92010000000d968bd001000000054e62950100000001a9089801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,1,0],⟨[],[0]⟩⟩,[(31024,.height 6),(6833,.wait 3 4 3),(32370,.nested 4 5),(29773,.nested 5 6)],0x1000000174a1fb7d100000013f76ec1710000000eb1029c510000000ef63e9a410000000a85a7320100000004242a521100000001a4786181000000106e2350e10000000bb25e2a810000000bf9666e810000000813760501000000023ad3ddc1000000004795320100000016080056d100000012d919f9710000000db6786d510000000dfbb46b4100000009aee79c01000000037135551100000001154dfd810000000f739921e10000000adb9e94810000000b4671718100000007844ba10100000001aba979c1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,1,0],⟨[0],[]⟩⟩,[(19619,.height 5),(30478,.vote 3 4),(20909,.vote 4 5),(5929,.wait 2 3 2),(9932,.nested 3 4),(13134,.nested 4 5)],0x10000000efaa41ea10000000c5249af310000000adf37a98100000008b2900001000000073f6b4ef1000000045940ad0100000007f917a8310000000685ef14a100000004d5053f01000000039fc21a81000000039fb25c310000000173131e010000000aad19af41000000092e57a6a1000000073f86c63100000005cc74c081000000045956a601000000039fbb83f100000001731a710100000004d50853a1000000039fc4abb1000000022cb2a601000000017321c4010000000173152bc1000000000000000,0x39a000,6⟩,
  ⟨⟨[0,1,1,3,1,1],⟨[],[0]⟩⟩,[(30128,.height 6),(12864,.vote 4 5),(12482,.vote 4 6),(9105,.wait 3 4 3),(15252,.nested 4 5),(20169,.nested 5 6)],0x1000000182bf2cae100000015e3c3c28100000011cefb97510000000f952291210000000c3e4fba610000000a04639ee10000000590aa0ce10000000e193698a10000000b215e273100000008e785210100000006ada204010000000590a65eb10000000239dbca010000000e194195210000000b21674ef100000008e78e48c100000006ada957010000000590aaf2910000000239df7381000000076ba33aa10000000590b8ae310000000356dfa8010000000239ea70010000000239dc81c1000000000000000,0x6,3⟩,
  ⟨⟨[0,1,1,3,1,3],⟨[],[0]⟩⟩,[(24164,.height 6),(29134,.vote 4 5),(10319,.vote 5 6),(7147,.both 3 4),(11436,.nested 4 5),(17800,.both 5 6)],0x1000000136b3e4b21000000113e2988910000000e93adbc310000000c73c2aef10000000a4a21f4e10000000893101e110000000525099f01000000099d486f1100000007b7a49a210000000597b988a100000004499a6911000000044988199100000001b703350100000008932282b100000005251855e1000000044988199100000001b703350100000004499a7e3100000001b711ebe100000001b70345e1000000000000000,0x11b00,5⟩,
  ⟨⟨[0,1,1,3,1,5],⟨[],[0]⟩⟩,[(21737,.height 6),(5314,.vote 3 4),(40026,.vote 4 5),(11824,.vote 5 6),(512,.successor 3),(6650,.nested 4 5),(13937,.both 5 6)],0x100000012b7611f1100000010a4ffcc610000000ddb9409110000000def266f410000000b25b7f7210000000680a1d0710000000592db06e100000008591a043100000006c97ade41000000063178ebf100000004a51a73c100000002c96f6cd100000001dba339a1000000076e6b25910000000592ce4a4100000001db9493a100000002c977b48100000001dba52301000000000000000,0x1a6000,5⟩,
  ⟨⟨[0,1,1,3,1,7],⟨[],[0]⟩⟩,[(19856,.height 6),(8892,.vote 3 4),(38312,.vote 4 5),(13667,.vote 5 6),(468,.successor 3),(6074,.nested 4 5),(12731,.both 5 6)],0x100000011d7ae7b110000000ff333d5810000000dcb6fe1a10000000c84e215e10000000a2ebe4e6100000005f0a395d1000000051760d3a100000008058c65d100000006a69944c100000005bb0ad021000000043e21d691000000028bb463f100000001b2759be100000005175d7ac100000001b2759be100000001b2724301000000000000000,0x34c000,5⟩,
  ⟨⟨[0,1,1,3,1,11],⟨[],[0]⟩⟩,[(16285,.height 6),(11877,.vote 3 4),(39291,.vote 4 5),(13229,.vote 5 6),(214,.successor 2),(5834,.both 3 4),(3941,.nested 4 5),(9329,.wait 5 6 5)],0x10000000e72df52810000000ce891bd410000000b82492f0100000008b5814bc1000000074f2d09410000000762fba90100000004826d1bc100000005ad37c82100000004fa1f3fc100000002e0876261000000022d6325c100000003b17b7051000000018e068801000000037feb55010000000166600bc100000001665c3841000000000000000,0xc942000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,1,1,3,1,15],⟨[],[0]⟩⟩,[(10239,.height 6),(9080,.vote 3 4),(47476,.vote 4 5),(33192,.vote 5 6),(14,.both 5 6)],0x10000000b4fb4bd610000000a2acb99c1000000092703b1c100000008020b7b6100000006dd13450100000005b7965f21000000049322d84100000006ba82206100000005b6ba38610000000492301561000000036da5f261000000036da5f26100000002492358c10000000000dc26c1000000000000000,0x2800000000000,5⟩,
  ⟨⟨[0,1,1,3,1,17],⟨[],[0]⟩⟩,[(35055,.height 6),(10828,.gap 3 5),(38980,.nested 4 5),(15137,.successor 5)],0x10000001a0cdf720100000018e9d22b01000000123702780100000012c6e3f7010000000d49dee80100000004d1631201000000024fd4ca0100000021e7c7ed01000000193ab012810000001aa5081501000000132dbade8100000008972013010000000473b7940100000016630ee1010000000fbb3bae01000000105619ad010000000ae4111e01000000026b954801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,1,19],⟨[],[0]⟩⟩,[(33781,.height 6),(10623,.gap 3 5),(39191,.nested 4 5),(16406,.successor 5)],0x10000001970f61d8100000018982cadc100000011e3ff3f81000000129332eec10000000d0ef2ad81000000047ba463010000000206722b010000002114f23b61000000187a566f2100000019f5632d61000000128ab48e2100000007d292b10100000003e2349a010000000fb2dd58810000000af328a481000000025fda5a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,1,21],⟨[],[0]⟩⟩,[(18994,.height 4),(52385,.height 6),(19081,.nested 4 5),(9540,.successor 5)],0x10000003642aabe010000002fe1eabbc1000000264e53ec01000000297f99b9410000001febfd6b410000001327264c810000000e5d5bcf01000000297fad41410000001fec0e82410000001fec0fbac100000017f10b56e10000000e5d6a750100000009939c4e010000000e5d6ff34100000009939ff781000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,1,23],⟨[],[0]⟩⟩,[(20117,.height 4),(52299,.height 6),(18389,.nested 4 5),(9195,.successor 5)],0x100000036b97c3901000000302c3f0dc10000002689cef9010000002a6448efc1000000201d701c410000001344eecf810000000e73b406010000002a64346dc1000000201d5f054100000021b86ea621000000181605e4610000000e73a5600100000009a26e400100000009a2634381000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,1,27],⟨[],[0]⟩⟩,[(29863,.height 6),(12180,.gap 3 5),(37658,.nested 4 5),(20298,.successor 5)],0x100000017ed474a0100000017e8f8fe810000001140810001000000110820a0810000000bbc219e0100000003ef91030100000001242399010000001c39ba60810000001447412e81000000140ee478810000000dba7b0801000000061352d7810000000223504e0100000002b8f1f801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,1,31],⟨[],[0]⟩⟩,[(59980,.height 6),(40020,.vote 4 5)],0x100000035a05520010000002eec4a7c0100000028383fd80100000028383fd80100000021843534010000001ad02a9001000000141c1fec0100000021843534010000001ad02a90010000001ad02a9001000000141c1fec01000000141c1fec010000000d68154801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,0],⟨[],[0]⟩⟩,[(36976,.height 6),(16917,.vote 4 6),(11412,.gap 3 5),(9130,.nested 4 5),(25564,.nested 5 6)],0x10000001c2fdbfab100000017571e95b10000001321a0b98100000010120b30c10000000cc11b4f410000000b7a95d5010000000660923b810000000cc108ffc100000007a7073b0100000006607fec01000000028cfff80100000011fbdc1ab10000000e699eb1b10000000b7aa0d181000000086b0b48c100000006609b63410000000660923b81000000028d0e9e0100000006608913c1000000028d074b01000000028cfff801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,0],⟨[0],[]⟩⟩,[(10065,.height 5),(16698,.vote 2 3),(21755,.vote 3 4),(43877,.vote 4 5),(1605,.both 2 3),(2568,.nested 3 4),(3433,.nested 4 5)],0x10000000906e54071000000083d86dae1000000068f1caad1000000059a41ef2100000004815823e1000000035993cb81000000034c10fa710000000240aa00410000000240aa0041000000017b7c700100000002d29b5121000000025b354871000000024f951ae1000000015ee922d10000000127cc9f2100000000f67e208100000000629aeb810000000127c45861000000006296c821000000006296c821000000000000000,0x23084000000,5⟩,
  ⟨⟨[0,1,1,3,3,1],⟨[],[0]⟩⟩,[(27434,.height 6),(14363,.vote 4 5),(17734,.vote 5 6),(8540,.both 3 4),(13664,.nested 4 5),(18266,.nested 5 6)],0x1000000169b346a01000000141eeb2e41000000116b1a65410000000e772452410000000c4b9f5b810000000a3effdaa10000000625d1f3010000000938a25081000000051f7882e1000000051f7882e1000000020c98e0010000000bec87ae410000000a3f035541000000074b0d42410000000625d4bb81000000051f81aaa1000000020ca03301000000051f72d5c1000000020c945581000000020c945581000000000000000,0x50,4⟩,
  ⟨⟨[0,1,1,3,3,3],⟨[],[0]⟩⟩,[(13432,.height 6),(19119,.vote 3 4),(27424,.vote 4 5),(29989,.vote 5 6),(2118,.both 3 4),(3389,.nested 4 5),(4530,.nested 5 6)],0x10000000d0a5bd8010000000b8e851ee10000000b021bd341000000088506f121000000077e6d09410000000603254641000000047cd801010000000464a23b5100000003019b3a81000000030193e78100000001fd606401000000030c9a434100000001864bdd4100000001453d39710000000082173901000000018654984100000000821d6b41000000008219c1c1000000000000000,0x192000000,5⟩,
  ⟨⟨[0,1,1,3,3,5,0],⟨[],[0]⟩⟩,[(34528,.height 7),(28895,.gap 4 6),(3429,.both 5 6),(33147,.nested 6 7)],0x100000019193eae4100000014504e16010000000f8e936cd100000012974711010000000dcce16f1100000005ee465e31000000046a72c4f10000000ca854c4510000000b75e4524100000003daa911d100000002b5ba74a10000000cbe32e0b100000009011a04c1000000016a1090a100000007136d9601000000004f057e01000000178e23384100000012ecb55f010000000e527d74d10000001161cce0810000000cbee9fd91000000050135e43100000003a4e509f10000000b93c18b510000000aa4c18b4100000003151b56d10000000217af78a10000000bb03b6f31000000081aa5524100000000d2a15c210000000675629a01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,5,0],⟨[0],[]⟩⟩,[(18773,.height 6),(14834,.vote 3 4),(11908,.vote 4 5),(26373,.vote 5 6),(374,.successor 2),(4857,.nested 3 4),(10180,.both 4 5),(12701,.nested 5 6)],0x10000001133e443c10000000eed64db010000000fd889e0810000000d9208c881000000097fcf8181000000082470108100000008983b150100000006c90cff61000000056da07b8100000004123dac0100000008153fdb4100000006c90ca1a100000003648d2ea100000003648d8c61000000015b7150010000000c263392810000000a6aadb3c100000008d1e6f30100000009bd0bf881000000082443888100000004bfc2e98100000004121c20810000000485e72501000000036471b7610000000209053381000000015b5b0c0100000004fd4d4e810000000412326481000000015b660881000000015b665381000000000000000,0x60000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,1,1,3,3,5,1],⟨[],[0]⟩⟩,[(618,.height 4),(33850,.height 7),(15637,.vote 6 7),(665,.successor 3),(8355,.nested 4 5),(18087,.both 5 6),(22788,.nested 6 7)],0x10000001e0091cfb10000001adc7351b100000016aa4264910000001652058081000000128b417ce10000000fa8db67510000000c5cd936f10000000fa8e337010000000c5cdfb95100000009e3f599b1000000076af0d3610000000daa93d5a10000000b204dc5d1000000062e6373b1000000062e69f6210000000278f90401000000108b5189910000000d99716e810000000daa9df2810000000b205670e1000000083df05b51000000062e6aacf1000000083df82b01000000062e712f5100000003b5870fb10000000278fecb6100000007e3bb25e1000000062e5edfd10000000278f025610000000278f55a81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,5,3],⟨[],[0]⟩⟩,[(1891,.height 5),(20493,.height 7),(17026,.vote 4 5),(13420,.vote 5 6),(16702,.vote 6 7),(893,.successor 3),(5276,.nested 4 5),(9297,.both 5 6),(15000,.both 6 7)],0x100000014df69b4c100000012788cebc100000010376b881100000010ff1bff210000000ebdfbdb210000000a51d6f37100000008d869c5e100000009562ffbc1000000075ef9b9c100000005e5a0d0d1000000046c3622a100000008e3584a81000000075eed72d100000003af7b4d4100000003af7544c1000000017965c501000000099521919100000008d864c7210000000528f2c1f1000000046c3876e100000004e9feacc100000003af7b4d41000000023622645100000001796a98a1000000046c24fd4100000001796345a100000001795e7201000000000000000,0x8000,4⟩,
  ⟨⟨[0,1,1,3,3,5,5],⟨[],[0]⟩⟩,[(25650,.height 7),(20678,.vote 2 3),(8793,.vote 4 5),(6781,.vote 6 7),(6744,.nested 4 5),(14134,.both 5 6),(17220,.nested 6 7)],0x100000015d10ca03100000012f3326a3100000010634d981100000011837140510000000f12c17e810000000a8a253021000000096bbfcce10000000a8a3e7a81000000096bd4e0310000000657aef4e100000005a718c5c10000000b38e640e1000000096bad7d6100000004b5d6beb100000004b5ebd20100000001e25e54010000000b38e2ef81000000096baab99100000004b5d3fae100000004b5e90e3100000001e25c1dc100000006ed6461a100000005a6f9438100000001e24d77c100000001e25e5401000000000000000,0x12000,4⟩,
  ⟨⟨[0,1,1,3,3,5,7],⟨[],[0]⟩⟩,[(20116,.height 7),(18812,.vote 4 5),(16998,.vote 5 6),(15412,.vote 6 7),(4722,.nested 4 5),(9898,.both 5 6),(14041,.both 6 7)],0x10000001222b66b410000000fe3306f410000000dda4114e10000001062fed7210000000e453f18a100000008ee07d9a100000008b94a4fe1000000086f759191000000074506ea6100000005538d0561000000047f13ee210000000863e4773100000006ef040b2100000003a295ac1100000003a2834e810000000196aaa4a100000007ea94862100000003f54a6201000000034c5c4ed10000000151bea4e100000003f55897810000000151cd18410000000151be6701000000000000000,0x4909000,5⟩,
  ⟨⟨[0,1,1,3,3,5,11],⟨[],[0]⟩⟩,[(10779,.height 7),(5940,.vote 3 4),(30551,.vote 4 5),(25438,.vote 5 6),(18804,.vote 6 7),(544,.both 3 4),(2775,.both 5 6),(5170,.both 6 7)],0x10000000ccad6a1610000000b9797ba610000000ac48d8de100000009ab078001000000087c79ce6100000007040792110000000603738c6100000004854ecdf1000000039e05dc4100000004586b8b710000000357d7e9210000000452ecc5610000000379999d1100000002817034c100000001cf74bfa10000000156b16b4100000002549a9ab100000001ff5f4aa100000000ffafff5100000000aa7512a100000000aa752561000000000000000,0x60104080000000000000,6⟩,
  ⟨⟨[0,1,1,3,3,5,15],⟨[],[0]⟩⟩,[(12143,.height 7),(3798,.vote 3 4),(28231,.vote 4 5),(29414,.vote 5 6),(20802,.vote 6 7),(1960,.both 5 6),(3652,.both 6 7)],0x10000000e914a73c10000000d35e076c10000000c106372e10000000b82a7e4410000000a1f8fec010000000831c8b9810000000748e379810000000656487901000000053ebf0fc10000000572b67e810000000462db10810000000534571141000000040d74c8c100000002e6023a8100000002e077ce4100000001f537d88100000001693bf00100000000786b5f810000000078653101000000000000000,0x29024000000000000,5⟩,
  ⟨⟨[0,1,1,3,3,5,19],⟨[],[0]⟩⟩,[(19943,.height 6),(27921,.height 7),(28203,.vote 4 5),(15955,.nested 4 5),(7977,.successor 5)],0x100000026c82bf041000000216ec588410000001e75ef5cc10000001b57263a01000000188464e5a10000001351054b010000000edbdd100100000018846fe221000000140f5080c10000000edbe945010000000b24f0c88100000011629250410000000f9a16928100000006afc002010000000b24fe842100000004753470010000000edbe3c6c10000000b24ec34a100000006afb8af01000000047525ca01000000047530c681000000000000000,0x8000,4⟩,
  ⟨⟨[0,1,1,3,3,5,23],⟨[],[0]⟩⟩,[(19807,.height 6),(27729,.height 7),(28696,.vote 4 5),(15845,.nested 4 5),(7923,.successor 5)],0x1000000268417f5c1000000213413e5c10000001e409279410000001b2732d60100000018596dc061000000137ac1dd010000000ec1d8e8010000001a0254788100000013ebfec1410000000f7eadf8810000000b1157b181000000114407b5c10000000f7eb54b8100000006a40514010000000b1149f5e1000000046d4ef4010000000b115c4561000000046d5d9a01000000046d529d81000000000000000,0x8000,4⟩,
  ⟨⟨[0,1,1,3,3,5,27],⟨[],[0]⟩⟩,[(10283,.height 6),(23397,.height 7),(59763,.vote 4 5),(6557,.slope 6 7)],0x10000001a5925d00100000016958e2001000000141329000100000012d1f670010000000fff44ac010000000d462e15010000000b53501f010000000d462e15010000000b53501f0100000009829665010000000793fcf6810000000b4ac710010000000968fb380100000005a563880100000005a563880100000003c397b00100000005a563880100000003c397b001000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,1,1,3,3,5,31],⟨[],[0]⟩⟩,[(10271,.height 6),(24638,.height 7),(57907,.vote 4 5),(7184,.slope 6 7)],0x10000001b4f321801000000176870f10100000014cea49b010000001381afca010000001094a814810000000f7e1f26010000000b975dff010000000f7e1f26010000000b975dff010000000b975dff0100000007b09cd8010000000bb42d7c0100000009c0d0920100000005da16be0100000005da16be0100000003e6b9d40100000003e6c87a01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,5,37],⟨[],[0]⟩⟩,[(23122,.height 4),(43869,.height 7),(10679,.vote 4 6),(792,.successor 3),(21539,.both 5 6)],0x1000000301fd4a51100000028b9dcb0110000002153de4281000000262435bf410000001ebe3dca4100000016fdc37d5100000014518eca0100000016fdc1c871000000146827c8c10000000ca7a770710000000a121a61e10000002585d513a10000001e3678885100000012b793fa9100000012b791d88100000009ce344e0100000011bc1ae7a10000000ceba31011000000052b0ee0e1000000052b0d2c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,5,39],⟨[],[0]⟩⟩,[(13393,.height 4),(54164,.height 7),(798,.successor 3),(9924,.gap 4 6),(21721,.both 5 6)],0x100000031a3cff4410000002a2dd26f4100000022b7d887910000002792c9b2d1000000201ccc2dd1000000184b6b7cf100000015b05b85e1000000184b64425100000015b0544b410000000ddef906510000000b43e1d4a10000002cb41ebaa100000021cb9aa5f100000015a5e884c100000015a5df7b810000000c1b49f8010000000d078f144100000005363cd8a10000000536359e01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,1,1,3,3,5,47],⟨[],[0]⟩⟩,[(63944,.height 7),(3507,.vote 5 6),(1154,.successor 3),(31395,.both 5 6)],0x10000003470b2f7b10000002d6c4345b10000002667d027210000002a382824d10000002333b872d100000021832a95510000001dbee02aa10000001756d66c410000001422c59111000000127230da710000000eaded48e10000002fe65b12e10000002580b441510000001b4839691100000015705b88010000000e4ae7b00100000007887970e1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,5,55],⟨[],[0]⟩⟩,[(19945,.height 4),(52312,.height 7),(18496,.nested 4 5),(9248,.successor 5)],0x100000039ea64a40100000031d71a91010000002b50b20e010000002d0708690100000026809fe60100000018105ac801000000134048a00100000026809fe6010000002015e45901000000134048a0010000000e70367801000000269c4cdc010000002015e459010000000e7036780100000018106d178100000009a024500100000009a032f601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,5,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 4 5)],0x100000037f6dbc80100000031befc40010000002b871cb8010000002b871cb801000000254f3d30010000001f175da80100000018df7e20010000001f175da80100000018df7e200100000018df7e200100000012a79e9801000000254f3d30010000001f175da80100000012a79e980100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,7,0],⟨[],[0]⟩⟩,[(34837,.height 7),(27840,.gap 4 6),(4109,.both 5 6),(33215,.nested 6 7)],0x100000019da2b8c410000001507e74201000000103e46f75100000012ffac4c310000000e3eb0011100000006887663b100000004e59ccc710000000cdf7663d10000000b7162640100000004260c3d5100000002ee7d69a10000000941be6e8100000001af83bd6100000006f2a40801000000005ccfc401000000180a1cb84100000013664050010000000ecb07e7510000001192ef73f10000000d005b0ad100000005720717b100000003fd9562710000000b9a9f35d10000000a895afa01000000033e04d3510000000234dde1a10000000831d15a4100000000fc666d210000000639048001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,7,0],⟨[0],[]⟩⟩,[(20965,.height 6),(13564,.vote 3 4),(9062,.vote 4 5),(25014,.vote 5 6),(418,.successor 2),(5424,.nested 3 4),(11368,.both 4 5),(14185,.nested 5 6)],0x1000000133637e80100000010abb000c100000011825702410000000f27a1e3810000000a9bd2b0410000000917cb32010000000999290fc10000000793d4a4a1000000060fe9c7c1000000048be8e8810000000793b57a8100000003c9dabd4100000003c9e304010000000183f468010000000d91c7e7c10000000ba271e00100000009d9e42cc10000000ab08b2e410000000917d04381000000054dfb4441000000048bedfa01000000050d4bd7c100000003c9f1a0a1000000024606c3c10000000184001881000000048bcffa010000000183edc9010000000183f46801000000000000000,0x180000,4⟩,
  ⟨⟨[0,1,1,3,3,7,1],⟨[],[0]⟩⟩,[(26085,.height 7),(2980,.vote 6 7),(22072,.nested 4 5),(24385,.both 5 6),(24478,.nested 6 7)],0x1000000131ccf3a8100000010e1978a010000000e195cf4510000001009c141110000000d74cdd93100000005444ee9b10000000448108f510000000b188840510000000ad2a60f41000000032e6267510000000281f1daa1000000090a25ea210000000198934a8100000006e29e7801000000005bf40a010000000f43cd5d010000000ca98ccc510000000ea42e14310000000c3d34b151000000043072cbb100000003622e765100000009d6b21d5100000009bec9f1410000000248804e5100000001ca09c6a1000000080086c74100000000eae831a1000000062ab66401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,7,3],⟨[],[0]⟩⟩,[(26573,.height 7),(14687,.vote 4 5),(7317,.vote 5 6),(11630,.vote 6 7),(530,.successor 3),(6875,.nested 4 5),(14410,.both 5 6),(17979,.nested 6 7)],0x100000019cb29efc100000016e2114ec100000014aab7606100000013ccb0ab0100000011d1f7bec10000000cfbba09210000000ad4b460c10000000c2a5a4481000000099aaa5d9100000007aef6dbe100000005c331aec1000000099ac3b9c100000004cd6426d100000004cd5d1a2100000001ebc0ac010000000c7c5181e10000000b8653534100000006b914d6a100000005c32353c1000000066718408100000004cd48af9100000002e1952de100000001ebb056c100000005c3424f0100000001ebc2a64100000001ebbd0281000000000000000,0x20,3⟩,
  ⟨⟨[0,1,1,3,3,7,5],⟨[],[0]⟩⟩,[(25025,.height 7),(16712,.vote 4 5),(9970,.vote 5 6),(11122,.vote 6 7),(6579,.nested 4 5),(13790,.both 5 6),(16801,.nested 6 7)],0x100000016057b4381000000133982b08100000010b998322100000014e798f5c1000000120c827d010000000a898ae2e10000000adcdeb5c10000000a4859dc410000000930f2187100000006300eaa210000000583ca30410000000930f7dd0100000004987e387100000004986f4c2100000001d694c0010000000cf7794d810000000b07ad34c10000000583de674100000004987e387100000001d6a0b0410000000583cb240100000001d69d06c100000001d6911681000000000000000,0x9000,4⟩,
  ⟨⟨[0,1,1,3,3,7,7],⟨[],[0]⟩⟩,[(21906,.height 7),(19510,.vote 4 5),(14708,.vote 5 6),(11338,.vote 6 7),(5759,.nested 4 5),(12072,.both 5 6),(14707,.nested 6 7)],0x10000001346cc1d8100000010d40fc7810000000ea3e7354100000011c50594810000001017710d0100000009394701c100000009a7a8c401000000090030d8c1000000080ba2b301000000056a913ec100000004d3caeb81000000080bd13ea10000000405eae9410000000405cead21000000019bee1a0100000009a7b8a50100000004d3de76010000000405cf7201000000019beeb78100000004d3ec7e81000000019c010701000000019bea7081000000000000000,0x48400,4⟩,
  ⟨⟨[0,1,1,3,3,7,11],⟨[],[0]⟩⟩,[(9218,.height 7),(6633,.vote 3 4),(30225,.vote 4 5),(26950,.vote 5 6),(22675,.vote 6 7),(275,.both 3 4),(1405,.both 5 6),(2618,.both 6 7)],0x10000000b7e747c310000000a774de0a100000009c0582ae1000000089c88645100000007a8aa0001000000067e65ff710000000590f4d4a100000004cf7cbfe100000003eed00c41000000044d20e531000000035fa8b9e100000003052b0bd1000000023145e881000000022d68a4010000000184aa6241000000012e11a7910000000102f5ade1000000008176ef91000000005653f56100000000564dc321000000000000000,0xfc22420400000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,1,1,3,3,7,15,0],⟨[],[0]⟩⟩,[(44042,.height 8),(8138,.gap 5 7),(6053,.wait 6 7 6),(41767,.nested 7 8)],0x10000002a08e6631100000023f21b7bd10000001dd89b80010000001de0babdb100000017da2e51d100000017b9b15b1100000011b324ef31000000174c7dce810000001236e51e5100000012166827910000000cf8b039b10000001312db98c10000000da93e30810000000e0487f0c10000000983bf068100000005651229f1000000027c46707100000002d603600100000000822d3201000000273cedd01100000021673981d10000001b8ed01f010000001b96ef5cb100000015d17989d100000015b0fc93110000000feb86c0310000001546b4eed1000000107232d7a10000001051b5e0e10000000b75148c01000000114b3d69c10000000c22b69a810000000cbf16f3c1000000087f64a281000000041fa12cf1000000017ad7f4c100000001d1a8fc01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,7,15,0],⟨[0],[]⟩⟩,[(26040,.height 7),(40341,.vote 6 7),(269,.successor 3),(7848,.gap 4 6),(7311,.both 5 6),(18191,.nested 6 7)],0x100000016b2c35431000000133f6ca7710000001368ca73c10000001014bd06b1000000102d1160910000000d28353ce10000000db0e277c10000000b1c57a3110000000b29a715f100000008c581dc110000000b1c4fc28100000008c57b4b9100000007047426f1000000054351b2e100000007e4ea11910000000462c337f10000000462bca78100000001c11f960100000011033fec810000000e78b058410000000bd8ea6a310000000c197d9d3100000009a5fffb210000000a0922d39100000007e4d67ae1000000078cf3eac100000005d8f8e11100000005e64853f10000000462b2e51100000005d8f100810000000462ac549100000002a1a52ff100000001c11286e10000000462b0e87100000001c116306100000001c110f001000000000000000,0x50000000000000000000,4⟩,
  ⟨⟨[0,1,1,3,3,7,15,1],⟨[],[0]⟩⟩,[(43927,.height 8),(8161,.gap 5 7),(6143,.both 6 7),(41768,.nested 7 8)],0x1000000279640aef100000023d83d37f10000001dc2939be10000001dc909170100000017c2719a3100000017a89badd100000011aeef27310000001738cca1d10000001222279321000000120851a6c10000000cf822132100000013023e22310000000dab6752610000000df74369310000000989e98c6100000005543e687100000002706b3a6100000002ca0dda01000000007b89fa01000000216e8b55f10000001b96a6b6e10000001b9d1c320100000015d449b23100000015ba73c5d10000000ffe8c3c31000000154aa4b9d10000001071c4a8210000001057eebbc10000000b858425210000001151db37310000000c38c964610000000cc26a78310000000892d59861000000041f657771000000017957466100000001d2f9e601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,7,15,3],⟨[],[0]⟩⟩,[(12677,.height 5),(32267,.height 8),(23656,.vote 7 8),(11809,.both 6 7),(19590,.nested 7 8)],0x100000028b88e121100000023b2b262110000001f4ca477410000001e83d3ed310000001a22ebbd810000001a87553f91000000158b0059610000001649e4538100000012135c7db1000000125eb978310000000e691ad25100000012135d56410000000e691b86c10000000b6e7f115100000008b1e6faa10000000cc0393e71000000071574e6810000000715759b0100000002d5623e01000000133bf9ac110000000faeb2af51000000109c7d66910000000d0ad99f610000000c5f0c7a81000000099335c3b100000009de92be310000000753a537510000000993369c410000000753a5ebc100000004590976510000000307227ea1000000071574e68100000002d561ada100000002d5623e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,7,15,5],⟨[],[0]⟩⟩,[(30487,.height 8),(4469,.vote 5 6),(17738,.vote 7 8),(620,.successor 4),(9052,.both 5 6),(16864,.both 6 7),(20770,.nested 7 8)],0x10000001cf71eb681000000198ee14181000000164b69c741000000184a43514100000014a8bc324100000012d3e8e9310000001109f8b7810000000f331ea7410000000dc1871bc10000000c411e61610000000adc1d88a10000000dc19201c10000000adc269da100000008b028cb810000000684174f010000000a85da0e01000000056e03fb61000000056e0d1061000000022c02de010000000f3da05a410000000cb21aaa410000000a85f01d81000000073d7e81c1000000056e165da1000000073d8967c1000000056e1f72a1000000034221a081000000022c119301000000062dd3c741000000022c005181000000022c079581000000000000000,0x80,3⟩,
  ⟨⟨[0,1,1,3,3,7,15,7],⟨[],[0]⟩⟩,[(27308,.height 8),(9576,.vote 5 6),(3528,.vote 6 7),(17216,.vote 7 8),(555,.successor 4),(8108,.both 5 6),(15106,.both 6 7),(18604,.nested 7 8)],0x10000001a6c988181000000175f4ebd810000001472f2b241000000160bd5103100000013d55ac15100000011ae62ce0100000010bf3cf3010000000e1683b8c10000000cb743b7a10000000b917798810000000a51ad49810000000c524d7ac100000009ba40317100000007c83221a100000005d628434100000009ba43404100000004dd22317100000004dd1cdd6100000001f20c00010000000c4e3c44710000000ae9181c5100000006cf2f7c6100000005748f4981000000067c297ac100000004dd22317100000002eb1421a100000001f210434100000005d629cd0100000001f20f5ac100000001f20b1781000000000000000,0x80,3⟩,
  ⟨⟨[0,1,1,3,3,7,15,11],⟨[],[0]⟩⟩,[(19068,.height 8),(6603,.vote 4 5),(19586,.vote 5 6),(11396,.vote 6 7),(13979,.vote 7 8),(5755,.both 5 6),(10722,.both 6 7),(12890,.nested 7 8)],0x10000001402e87ea100000011e15e4aa10000000fcbee2d9100000010a9c718c10000000eb6fd0c410000000efcae84d10000000dcf2f04e10000000939e824b100000007dfaae24100000009e90157f100000008491dc3a100000008701f365100000006e7947aa100000004a0981b2100000004248e724100000006e78c46a10000000373c634e10000000373c4fad10000000161820c0100000008c5e54ed1000000084926d4e10000000513ba2df10000000424979fa10000000373cf5ca100000001618a5a41000000042487c621000000016182eb21000000016181efe1000000000000000,0x800000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,1,1,3,3,7,15,15],⟨[],[0]⟩⟩,[(16894,.height 8),(11662,.vote 4 5),(22179,.vote 5 6),(13573,.vote 6 7),(9673,.vote 7 8),(5099,.both 5 6),(9500,.both 6 7),(11420,.nested 7 8)],0x10000001350b0a251000000116d5948510000000f94bae04100000010b63bd3c10000000efc5080610000000c007d96d10000000c3c1c0321000000082c96b57100000006f9d4a12100000008245cfef1000000075743b26100000007c527c8e1000000061e0de8b100000004198425c100000003aba1a781000000061e1c9cc1000000030f105a31000000030f0bc6510000000139398c01000000075735d32100000003ab970e61000000030efe0ab100000001392e8f8100000003abaa24a1000000013939ef6100000001393645e1000000000000000,0x3800000,4⟩,
  ⟨⟨[0,1,1,3,3,7,15,19],⟨[],[0]⟩⟩,[(9814,.height 6),(19628,.height 8),(59322,.vote 4 5),(1422,.vote 5 6),(9814,.slope 7 8)],0x1000000171222b40100000013c7cb0e0100000010902b660100000010615f6b010000000d1707c5010000000bc7564501000000089156240100000009816efc010000000694af4c010000000868a71a01000000057be76a0100000007ad772e01000000034a57a60100000002318fc4010000000118c7e20100000007788e4201000000057be76a01000000034a57a60100000002318fc40100000009a6def801000000074fdf380100000007ad772e01000000057be76a01000000034a57a60100000002318fc40100000002318fc401000000000000000,0x60000000000000000,5⟩,
  ⟨⟨[0,1,1,3,3,7,15,23],⟨[],[0]⟩⟩,[(7496,.height 6),(20792,.height 8),(57191,.vote 4 5),(1362,.vote 5 6),(109,.nested 4 5),(1851,.both 6 7),(11199,.slope 7 8)],0x10000001544650f51000000121b118f510000000f03e1dbd10000000ed7b3bd310000000bb30c45e10000000a8756ab010000000755fcea710000000897cd14d1000000056e781b010000000780a41521000000045f197b0100000006792ed631000000023bcf9cb1000000012f9cf6f100000000203fd0c1000000073bf911d100000005546ce15100000003312303010000000224ea76010000000710ddc6d1000000054ca1eb31000000032e08b071000000021eae7de1000000021e9fd7e1000000000000000,0x1080000000000000000,5⟩,
  ⟨⟨[0,1,1,3,3,7,15,27],⟨[],[0]⟩⟩,[(5971,.height 6),(4285,.height 7),(7656,.height 8),(52123,.vote 4 5),(15954,.vote 5 6),(12324,.vote 6 7),(1686,.slope 7 8)],0x10000001268bbf6010000001068448e010000000e67cd26010000000f129abc010000000d122354010000000a66de5601000000091134840100000009830e06010000000782942d010000000782990f0100000005bb0fa0810000000601503f01000000042260d301000000043321278100000002dd7ea8810000000556914f010000000356163d81000000020068c20100000001559b2c010000000556a748010000000400fd76010000000155a9d2010000000155a9d201000000000000000,0x1080044000000000000,5⟩,
  ⟨⟨[0,1,1,3,3,7,15,31],⟨[],[0]⟩⟩,[(8737,.height 7),(8542,.height 8),(50758,.vote 4 5),(13351,.vote 5 6),(10483,.vote 6 7),(5622,.both 6 7),(2507,.slope 7 8)],0x100000011a75fe1010000000fb904b4010000000dcaa987010000000e795a94c10000000c96d1e5a100000009edf32d0100000008a2768fe100000008ff4e98810000000708e71a81000000072ec1a1d100000005580b709100000005fa56b9e100000003feb4256100000003e70f29a100000002a55f3c810000000565553a61000000035f5446310000000205fcfb010000000159535201000000040c037f410000000159567fc10000000159567fc1000000000000000,0x4200000000000000000,5⟩,
  ⟨⟨[0,1,1,3,3,7,15,39],⟨[],[0]⟩⟩,[(19771,.height 7),(28303,.height 8),(24978,.vote 5 6),(18417,.both 5 6),(8532,.successor 6)],0x10000002aa22010310000002542b79231000000200a09810100000022508502b10000001e32ab9a510000001b9ebb65c1000000184e3fc91100000014fdc3ab6100000013265fcd8100000010f0b9a7c10000000ebb0ff591000000184e28000100000013e2d875710000000ebb04dc010000000b0c43a5010000000f779fcbe100000006a0fee6a10000000b0c3d3a01000000046b4e42010000000ebafd28710000000b0c3d3a0100000006a0f56301000000046b4e4201000000046b491fa1000000000000000,0x2040,4⟩,
  ⟨⟨[0,1,1,3,3,7,15,47],⟨[],[0]⟩⟩,[(19235,.height 7),(28468,.height 8),(25172,.vote 5 6),(18275,.both 5 6),(8466,.successor 6),(384,.slope 7 8)],0x10000002a5c5bd1a10000002507909ca10000001fd9336311000000220ca517110000001df6ecaef10000001b6816c641000000181e25bdc100000014e2c1023100000013356386a100000010bcec8d410000000e8ba042b100000019a7a90f6100000013a01e1a510000000f3d900c810000000adafbad810000000f58f700a10000000693d6aee10000000af664821100000004628d0c010000000af676d19100000004629bb20100000004629028e1000000000000000,0x1020,4⟩,
  ⟨⟨[0,1,1,3,3,7,15,55],⟨[],[0]⟩⟩,[(13577,.height 7),(19802,.height 8),(30740,.vote 4 5),(32769,.vote 5 6),(3113,.slope 7 8)],0x10000001fb54405010000001bfa48ec01000000183f4dd301000000183f4dd301000000148452ba0100000013e52efb010000000fda9e590100000012c71e8f010000000f0c2376010000000f95cd29010000000bdad2100100000010c95ef4010000000bdad210010000000b466675010000000874cb03010000000953616f0100000005986da90100000005986da90100000003baf3c601000000059883a20100000003bb026c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,7,15,63],⟨[],[0]⟩⟩,[(11899,.height 7),(17176,.height 8),(34193,.vote 4 5),(34094,.vote 5 6),(2638,.slope 7 8)],0x10000001b9ebb6c01000000185ee3c301000000151f0c1a01000000151f0c1a0100000011df34710100000011548a65010000000dcf615f8100000010e9a596610000000db52a31010000000d96ded2010000000a570729010000000e9f5575010000000a570729010000000aa2c396810000000762ebed81000000081fad760100000004dfce7a0100000004dfce7a01000000033fdefc01000000033fd05601000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,7,15,79],⟨[],[0]⟩⟩,[(17828,.height 5),(44899,.height 8),(13899,.vote 6 7),(3697,.gap 5 7),(19678,.wait 6 7 6)],0x100000033c7dc5a810000002cc53a15810000002569702f0100000026485342e10000001f7a8002210000002301a1b3010000001d12b186210000001a4131f34100000015db34818100000017d9637741000000137366058100000015db462301000000137377a7010000000c3bfd8d0100000009d42f11010000001d7c9eb2c1000000128eedba21000000128f03c4010000000a092432010000000c0717012100000004cf99fc8100000004cfab9e01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,7,15,95],⟨[],[0]⟩⟩,[(35983,.height 8),(9808,.vote 5 6),(54139,.vote 6 7),(70,.both 6 7)],0x100000029795835310000002573dcd831000000213e21c96100000021ca2096310000001dc4cae8110000001d3b0b9b6100000019c1e6f8910000001c20a8d2c1000000181b5324a1000000181d79858100000014184986410000001414432d81000000101149ec310000001010110ce10000000c0cbc10c10000000c1b31fb610000000813903d810000000c10721701000000080af6ba0100000000044cc1c1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,7,15,111],⟨[],[0]⟩⟩,[(41889,.height 8),(58036,.vote 5 6),(75,.both 5 6)],0x10000002ec7f7e9a10000002a1983b6a1000000256b37e391000000256dfb84b100000020bfd8119100000020be3819410000001c126257110000001c0dfebdb100000017624e2bd10000001760fef36100000012b4d8715100000012c7a2f1a10000000e16e10db100000012b9d0cc010000000e0b5c99010000001764ec9ca10000000e0762b6e100000009661f29c1000000095ce8660100000000049b61e1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,1,1,3,3,7,15,127],⟨[],[0]⟩⟩,[(62445,.height 8),(37555,.vote 5 6)],0x100000043e9dd40010000003cef4c690100000035625fcc010000003725a56e81000000302b1497810000002e9828b421000000293083c08100000029df650a0100000022e4d4330100000022e4d433010000001bea435c0100000022e4d433010000001bea435c010000001bea435c0100000014efb285010000002235f2e98100000014efb2850100000014efb285010000000df521ae01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,7,19],⟨[],[0]⟩⟩,[(21261,.height 6),(29765,.height 7),(23462,.vote 4 5),(17008,.nested 4 5),(8504,.successor 5)],0x10000002a32ffdf01000000247f22490100000020791a4c010000001e69f1e7810000001a23080d810000001497c732010000000fd736c4010000001a23080d81000000156273f6010000000fd736c4010000000be169130100000010a1eadb010000000720d8a5010000000be156c38100000004c0906e010000000fd720cb010000000be156c3810000000720d8a50100000004c0906e0100000004c081c801000000000000000,0x100,4⟩,
  ⟨⟨[0,1,1,3,3,7,23],⟨[],[0]⟩⟩,[(21344,.height 6),(29882,.height 7),(23161,.vote 4 5),(17075,.nested 4 5),(8538,.successor 5)],0x10000002a5d6bdb4100000024a3d56d410000002099cad3c10000001e888868e10000001a3d596b2100000014fddc02010000000fe71c97010000001c07310f610000001577e3a1c100000010b298e0010000000bed48a00100000010b2b2828100000007280706010000000bed440c2100000004c55040010000000bed440c2100000004c550400100000004c54c9681000000000000000,0x100,4⟩,
  ⟨⟨[0,1,1,3,3,7,27],⟨[],[0]⟩⟩,[(14110,.height 6),(22360,.height 7),(59405,.vote 4 5),(4125,.slope 6 7)],0x10000001dc0ee150100000019ad83d30100000015bce160010000001565edda81000000115283988100000010094826010000000cd15adb0100000010094826010000000cd15adb010000000bf5dde40100000009097ea3810000000a3089a501000000061d1f6301000000061d1f630100000004136a4201000000061d1f630100000004136a4201000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,7,31],⟨[],[0]⟩⟩,[(14169,.height 6),(23402,.height 7),(57812,.vote 4 5),(4617,.slope 6 7)],0x10000001ea6d493010000001a73ea5a010000001664d4fb01000000160b40da0100000011d856a10100000011716ee1010000000d22e2700100000011716ee1010000000d22e270010000000d67f7fc0100000009350dc3010000000a7f373f01000000064c545901000000064c5459010000000432e2e6010000000432f18c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,7,39],⟨[],[0]⟩⟩,[(55377,.height 7),(938,.successor 3),(7382,.nested 4 5),(10784,.gap 4 6),(25518,.both 5 6)],0x10000002ac0b4993100000024ab3174310000001eca78071100000022033c03510000001c8dd7ed9100000015d84a5c21000000139bad634100000015d8494a61000000139bac51810000000ce610e7610000000aa97a2fc10000001ffc4102a1000000151035fff1000000151034a9c10000000c60b286010000000b2eac5ab100000004791246c10000000479113501000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,7,47],⟨[],[0]⟩⟩,[(53860,.height 7),(18725,.vote 5 6),(972,.successor 3),(26444,.both 5 6)],0x10000002c2b9d9ac100000026427a52c10000002059545c8100000023207dc7e10000001da691b3610000001c3a39d541000000190e01de8100000013a89a090100000010f5dcbc610000000f897f81c10000000c5d4ce7810000001f96ab454100000016facf2861000000120ed744010000000c09e4d80100000006585a7b81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,7,55],⟨[],[0]⟩⟩,[(19026,.height 4),(52383,.height 7),(19061,.nested 4 5),(9530,.successor 5)],0x100000039772fd7c1000000317c28b4c10000002b1a1f1b810000002cb2239f4100000026501a060100000017f215c201000000132810ac8100000026503afb810000001fed7f2941000000132822fc010000000e5e1a3d010000001fed6e12410000000e5e0b970100000017f21dff610000000994117e010000000994068181000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,7,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 4 5)],0x100000037f6dbc80100000031befc40010000002b871cb8010000002b871cb801000000254f3d30010000001f175da80100000018df7e20010000001f175da80100000018df7e200100000018df7e200100000012a79e98010000001f175da80100000012a79e980100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,11,0],⟨[],[0]⟩⟩,[(15098,.height 5),(37601,.height 7),(10733,.vote 6 7),(14064,.both 3 4),(22503,.nested 6 7)],0x10000002b2bab0641000000255e672181000000200d66e7c10000001bd8851bc100000017509289410000001dadc581c100000014839ab4a100000017508c08410000000ef47f26c100000014839549210000000d095e74810000000f2f96fd01000000086fc94601000000086fc3da81000000035fea1c010000001cf66d2f01000000183f4615c1000000140462df0100000010559b7e810000000d30d43541000000138e072dc10000000c13d16ea10000000d30cdb4410000000684b5e0c10000000c13cc032100000006498a3c81000000086fc3da81000000035fea1c01000000035fe5c601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,11,0],⟨[0],[]⟩⟩,[(24625,.height 6),(16369,.vote 2 3),(23448,.vote 5 6),(7974,.both 2 3),(3694,.successor 3),(7826,.wait 4 5 4),(16064,.nested 5 6)],0x10000001460b44e81000000122d6bdcf10000000dde2097010000000c1e4bd2a10000000e59bd51e100000009912f30610000000d64dd8e4100000007a7606cc100000009912f603100000005bd892c01000000089c3b78e100000004c89850e100000004c89880b100000001e9dd46010000000df20a3ea10000000bc45093810000000a85f6c4f1000000072b9a22010000000660b400a1000000089c257fe100000004c886016100000006b257194100000002deb73dc100000004c886313100000001e9cea00100000004c887a29100000001e9cfc78100000001e9cfedc1000000000000000,0x20000,4⟩,
  ⟨⟨[0,1,1,3,3,11,1],⟨[],[0]⟩⟩,[(14003,.height 5),(34873,.height 7),(17209,.vote 6 7),(13044,.both 3 4),(20870,.nested 6 7)],0x1000000292036f8c1000000245a908b810000001ef103bbe10000001a1a939701000000159f920cc10000001b86a23f410000001306a427c1000000159f8c34810000000ddeba950100000013069f48e10000000c174141010000000e15a378c100000007d3252d0100000007d3204e210000000321421201000000167cd8e181000000129087fc610000000f262c58010000000c3bcbd6c10000001222dc09410000000b337efac10000000c3bc5fe81000000060b9568010000000b337a1be100000005d4bd1d0100000007d3204e21000000032142120100000003213e2c81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,11,3],⟨[],[0]⟩⟩,[(12576,.height 5),(26977,.height 7),(17785,.vote 3 4),(11119,.vote 6 7),(11714,.both 3 4),(5427,.successor 4),(14402,.nested 6 7)],0x1000000212a661f210000001cd7694bc10000001a3714f22100000013cee7a68100000011cd561ba10000001514bb42610000000e0dd7f941000000133015f6b10000000b3e49bbc10000000e0dc54751000000086eaba1010000000ca60bf7e10000000706f090810000000706ddde9100000002cf8c1a010000000f75ce4f31000000095eb1cda10000000ca616f4610000000706f9b84100000009d6990a4100000004376b7ac10000000706e7065100000002cf936d010000000706f02e1100000002cf9ac00100000002cf8bcb41000000000000000,0x8,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,1,1,3,3,11,5],⟨[],[0]⟩⟩,[(14839,.height 7),(36258,.vote 3 4),(1677,.vote 5 6),(37262,.vote 6 7),(353,.successor 4),(3242,.both 5 6),(6369,.both 6 7)],0x10000000e7c71b8510000000cd3e5a3510000000b2a9d22310000000a6b216b3100000008c61b6d8100000007f533a271000000073871ffb100000008d518730100000006294f9f0100000005902fd5b100000004c609932100000004b51c782100000003783bd9d100000002e46105d100000001ff7183a1000000035e46661100000002b8f92a310000000239d636a1000000012ab3d5f100000000c7268be100000000c724c441000000000000000,0x303060002000000000,6⟩,
  ⟨⟨[0,1,1,3,3,11,7],⟨[],[0]⟩⟩,[(16084,.height 7),(37344,.vote 3 4),(1983,.vote 5 6),(35273,.vote 6 7),(330,.successor 4),(3031,.both 5 6),(5955,.both 6 7)],0x10000000fff6524310000000e333a68310000000c6a8bb5c10000000b6b1b4a1100000009bb46fb3100000008fde35271000000080e2f553100000009fcaa595100000006fee24f51000000066fb5bab100000005737bfc0100000005435bb7e100000003d0ff13a10000000371e6ca71000000025ca188e1000000028baf428100000002269b7f0100000001174e792100000000ba38ea4100000000ba2ec561000000000000000,0x80830004000000,5⟩,
  ⟨⟨[0,1,1,3,3,11,11],⟨[],[0]⟩⟩,[(14882,.height 5),(2123,.height 6),(25090,.height 7),(28255,.vote 3 4),(5064,.vote 6 7),(13863,.both 3 4),(514,.successor 4),(10208,.nested 6 7)],0x10000001f0a3069110000001a72fe4ac10000001669e5362100000012bea166910000000fc2c3934100000017fb15e2610000000faf17c5010000000fc2c28ea1000000091b99d9e10000000faf163e11000000090cdee5810000000ef7fdaf110000000850e31e010000000850e1d83100000003538e0c010000000ef813a8110000000850f56d810000000850f427b100000003539cb2010000000850e1d83100000003538e0c0100000003538d0761000000000000000,0x10100,5⟩,
  ⟨⟨[0,1,1,3,3,11,15],⟨[],[0]⟩⟩,[(42,.height 6),(14621,.height 7),(37696,.vote 3 4),(16042,.vote 5 6),(31578,.vote 6 7),(21,.both 5 6)],0x1000000105ed0a4d10000000ebb4d9fd10000000d17be28b10000000d17fa1b210000000b748264310000000b740a7f6100000009d1bb18610000000b73382a11000000082d65be11000000082cd73d21000000068a87d62100000004ea27c651000000034733424100000004e6ee350100000003449ece010000000003deae6100000000014a3a2100000000014a3a21000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,3,11,19],⟨[],[0]⟩⟩,[(18648,.height 6),(27972,.height 7),(16534,.vote 3 4),(8875,.vote 4 5),(18648,.gap 3 5),(9324,.successor 5)],0x10000002478a98c010000001f42da78010000001f42da780100000014d73c500100000012c1b6480100000016ecc258010000000de4d2e00100000016ecc258010000000de4d2e00100000012c1b648010000000a6b9e28010000000de4d2e00100000006409218010000000a6b9e2801000000042b0c10010000000e96aa380100000006409218010000000a6b9e2801000000042b0c1001000000042b0c1001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,11,23],⟨[],[0]⟩⟩,[(15417,.height 6),(15417,.height 7),(33143,.vote 3 4),(36022,.vote 4 5)],0x10000001d4a6d2b0100000019d84235010000001666173f0100000012f3ec49010000000f81c153010000000dc8abd8010000000b7c8f34010000000f81c153010000000b7c8f34010000000b7c8f3401000000089d6b670100000006e455ec01000000052b407101000000052b40710100000003722af601000000052b40710100000003722af601000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,11,27],⟨[],[0]⟩⟩,[(28787,.height 6),(28787,.height 7),(15611,.vote 3 4),(26816,.both 3 4)],0x10000002c63573401000000262c867e010000002365b3c00100000018dd55a20100000015a5bb2c010000002363a0b2810000001572af3c010000001eb78bcb0100000010f79337010000001cf46c0a010000001016036d010000001572aeb50100000009a6cedb01000000101602fc81000000066f349201000000101602fc81000000066f349201000000066f343801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,11,31],⟨[],[0]⟩⟩,[(19272,.height 6),(19272,.height 7),(59436,.vote 3 4),(2020,.both 3 4)],0x10000002374d277010000001f2a5134410000001b2219b801000000168450f9c100000012739aa30100000012523151a10000000e5bd7a00100000017570a7f810000000ea88b6a810000000eec9a70410000000ac4e1b80100000009389b3f21000000067621080100000006f235ba81000000044ec0b001000000044ec0b001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,11,43],⟨[],[0]⟩⟩,[(7447,.height 5),(47063,.height 7),(21393,.both 3 4),(9910,.successor 4),(14188,.wait 5 6 5)],0x10000002ae924fff100000024fe9654c1000000217ddb0f51000000197e9809f10000001739b2b6410000001eece8e14100000014a8bc08010000001739ac22e10000000cf58cc1a100000014a8b574a10000000a648d13010000001f2dc206f10000001390da41410000001390d209010000000a84f76a010000000cd541c14100000005221d970100000005221703a1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,11,47],⟨[],[0]⟩⟩,[(49478,.height 7),(26891,.vote 3 4),(23631,.wait 5 6 5)],0x1000000294b1ee98100000023c38b37810000001e1545a7d10000001f0830cd2100000019c007e1410000001b12132fc100000016c76cf26100000013f9051b010000000e320af1010000000f84163f810000000b4e8ddc010000001cf0f70b61000000150bb4b4d10000001096bb16010000000b0f27640100000005c702c641000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,11,59],⟨[],[0]⟩⟩,[(18014,.height 3),(61309,.height 7),(20678,.wait 3 4 3)],0x10000003c383838410000003392433e810000002f07cce9810000002168612e010000001cddead90100000030707bf4a10000001b68421c0100000028f2efc88100000016c90db80100000026bf0208c1000000148e31950100000026bf0208c1000000148e3195010000001c7b5c11a10000000db4210e010000000914f56681000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,11,63],⟨[],[0]⟩⟩,[(37500,.height 7),(62500,.vote 3 4)],0x100000025b7f3d401000000218711a0010000001d562f6c0100000019254d380100000014f46b040100000014f46b040100000010c388d00100000019254d380100000010c388d00100000010c388d0010000000c92a69c0100000010c388d0010000000c92a69c010000000c92a69c010000000861c46801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,0],⟨[],[0]⟩⟩,[(47763,.height 7),(6367,.wait 5 6 5),(45870,.nested 6 7)],0x10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,1,1,3,3,15,0],⟨[0],[]⟩⟩,[(22325,.height 6),(44492,.vote 2 3),(9440,.vote 5 6),(3858,.wait 4 5 4),(19886,.nested 5 6)],0x1000000143ebdf2610000001150d7e2210000000e24d2df610000000b2237d3a10000000b2237d3a1000000080ae7cc610000000da4770b8100000008674da48100000008674da48100000005c8b8f10100000001dc47bde1000000008b8f8a0100000014786c028100000011b13e3e010000000f091ff2c10000000c22e2b50100000009660f6e4100000009660f6e410000000694872c010000000bbc00a881000000070a66cb81000000070a66cb8100000004b199dd0100000000f176a781000000000000000,0xc00,5⟩,
  ⟨⟨[0,1,1,3,3,15,1],⟨[],[0]⟩⟩,[(47372,.height 7),(7655,.wait 5 6 5),(44973,.nested 6 7)],0x100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,3],⟨[],[0]⟩⟩,[(37649,.height 7),(25589,.vote 6 7),(9454,.wait 5 6 5),(22896,.nested 6 7),(4412,.slope 5 6)],0x100000020225836810000001bed32b381000000188726c161000000178825e9810000001410233cc10000001410233cc10000000f415a3ca1000000107cfb4a010000000d30c791010000000d30c7910100000009e493d801000000083e6b1021000000034c2c66010000000cfc8b5c610000000a2b9e0ac10000000a2b9e0ac10000000702eb3da1000000069876180100000004f258920100000004f2589201000000034c3b0c01000000034c294081000000000000000,0x8,3⟩,
  ⟨⟨[0,1,1,3,3,15,5,0],⟨[],[0]⟩⟩,[(32295,.height 8),(5844,.gap 5 7),(29839,.nested 6 7),(32021,.nested 7 8)],0x10000001fb0b10f610000001b2fb136a10000001643faf24100000018598b0c6100000013031e5c61000000115844ade10000000dacb1ac6100000011bf38e1610000000f258f07810000000d7ab559010000000a7655138100000002ffd84c610000000117e12b8100000014d667e9010000000ffc3e22c10000000b22145c810000000ca892cac100000008759bc081000000016dc0d001000000000fadac010000001f5a75dd610000001ae14cdaa100000015fd6d6c410000001812fd866100000012c467ac6100000011198dfde10000000d75d1d26100000011808231610000000eeeaf2d810000000d43d57f010000000a474c0f8100000002d8a61e6100000000f885d3810000001497b139010000000fc55e48c10000000af30b58810000000c81609cc10000000856406881000000014e657801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,5,0],⟨[0],[]⟩⟩,[(23359,.height 7),(15926,.vote 5 6),(11633,.vote 5 7),(14240,.vote 6 7),(4736,.wait 4 5 4),(11927,.nested 5 6),(15682,.nested 6 7),(2496,.slope 4 5)],0x100000016b81ce301000000137f59d7110000001498f213010000001143dfbf41000000107cd21b010000000de313db210000000e9bf9c6e10000000cde5ffc410000000c33c201c10000000a4b80b88100000008943ed5410000000525c231010000000ce07abb810000000a6701724100000007e1ce98a100000006dd1ab9c10000000525d48081000000044a26298100000001b7480e010000001054899c810000000e23b49d010000000bc69598110000000ce02dd4010000000a66bf8741000000099fb1e30100000007e197aa2100000007bed98ee100000006dce3cb41000000063245d0c10000000525a88e81000000044a0ab24100000001b732150100000006defe8a81000000054129484100000003979a75a10000000292e696c100000001b744648100000001b73ce001000000000000000,0x2ea00000,5⟩,
  ⟨⟨[0,1,1,3,3,15,5,1],⟨[],[0]⟩⟩,[(31225,.height 8),(6186,.wait 5 6 5),(32524,.nested 6 7),(30066,.nested 7 8)],0x10000001e3d6b29a10000001b971cec2100000016e48790210000001908e6e92100000013dc785261000000120b35e0610000000e8ed606210000001190b672810000000f4a3cad810000000d78fa3b810000000abe2fda0100000003f3916da100000001a616330100000014da3d4301000000103e883bc10000000b819f7f010000000c344b56010000000838f812010000000207ce05810000000042518a010000001a4b853a2100000015ba18a32100000017de77fc2100000012d3322a610000001101efb8610000000da6b8a3210000001087704a810000000e621f4a810000000c90dcd88100000009f73b3c01000000034dc594a10000000121731f0100000013d0f71b010000000f566ad8c10000000abaaae1010000000b8e7f7d0100000007b454fe0100000001832af181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,5,3],⟨[],[0]⟩⟩,[(10936,.height 5),(19685,.height 7),(10936,.height 8),(26969,.vote 6 7),(4749,.vote 6 8),(17975,.vote 7 8),(8749,.nested 6 7)],0x1000000267cf6bb3100000021d8022c310000001cef7fa8010000001e25c6bb8100000019423e46c100000018b03a840100000014c700bbe100000015637364a100000012553e564100000011d8168ac10000000eaa9789810000000c38d09001000000075549f0010000001294699a010000000ee9c2cd410000000bcbc278c10000000935a484c100000006e83aee61000000061c6848010000000271c3500100000011ef90c0010000000f7b3106c10000000ee92d44010000000c38d523e10000000b9c6624a100000009c712be410000000949eaf2c100000007554d9981000000061c6848010000000271c350010000000825e716c1000000061c6cdbe100000003aaaa76410000000271c6f9810000000271c35001000000000000000,0x3400,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,1,1,3,3,15,5,5],⟨[],[0]⟩⟩,[(30078,.height 8),(5634,.vote 7 8),(5579,.wait 5 6 5),(30681,.nested 6 7),(28028,.nested 7 8)],0x10000001bac24ca91000000184f9af091000000143511d8310000001830eca451000000133f703d310000000ff79975b10000000e300228d10000000f4d4f1da10000000f06442a410000000bbe6d62c10000000aa56cbd81000000041126001100000001e3bde4010000001474994e510000000fffae8d310000000b6cd21ed10000000c221ea041000000083dd8d981000000024719421100000000754d4c01000000162110ce51000000116a3b0d310000000c95739ed10000000d6bb5a041000000094584d98100000002ebe4c21100000000f9234c0100000012a012c3810000000e65cea8610000000a0d98e0010000000afcdd624100000007533e4181000000015d2d4f41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,5,7],⟨[],[0]⟩⟩,[(11133,.height 5),(13669,.height 7),(16630,.height 8),(29081,.vote 6 7),(14647,.vote 7 8),(8906,.nested 6 7),(5933,.both 7 8)],0x100000026bdd3d301000000221c72cb010000001d2cf147110000001e9795abe100000019b681446100000018e7a5ce410000001526a5d30100000015877ca55100000012a99af04100000011f84c8b010000000eee173ca10000000c711f1c3100000007770fd561000000115233dbd10000000daf9d35e10000000b329f6b31000000084b67bf3100000006388edd2100000006389804e1000000027d0a29210000000fc2589fe10000000c7102431100000009f3f760510000000776f8c141000000063885b561000000027cfb8321000000084b66168100000006388d7b4100000003bb829881000000027d01bb01000000027d090e01000000000000000,0x400,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,11],⟨[],[0]⟩⟩,[(10333,.height 5),(10315,.height 7),(17482,.height 8),(30314,.vote 6 7),(15574,.vote 7 8),(8266,.nested 6 7),(7717,.both 7 8)],0x100000023c56836f10000001f827fc0f10000001af97e44710000001c45de7c2100000017b79c3b91000000172da8121100000013a188b30100000013e42dbed10000001131cffa2100000010bb90fb210000000ddb692ba10000000b8c31dc7100000006edb2626100000010d39aba410000000d6cfb16c10000000a648dcbb100000007f4d2245100000005c60df2e100000005c6171aa1000000024f3694210000000df0cdc1910000000b8c49ac9100000008a651f4b100000006edc56f4100000005c6296a21000000024f453a2100000005c61c9b41000000024f3afb01000000024f424e01000000000000000,0x400,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,15],⟨[],[0]⟩⟩,[(5500,.height 5),(22262,.height 7),(10464,.height 8),(31222,.vote 6 7),(14129,.vote 7 8),(4624,.both 5 6),(11798,.nested 6 7)],0x10000002413b56a410000001fce0dd4410000001b472935310000001ca4af170100000018145df581000000174f77770100000013e15c7d41000000141c95f1c1000000117728ec8100000010ce635b810000000e087e2f010000000bb1c3c281000000070443c001000000110ca85cb10000000da7b7db310000000a8654a981000000081c21984100000005d8d77ac100000005d8e0a2810000000256c140010000000bb1b81d4100000007043a6f0100000005d8e0a2810000000256c1400100000005d8d4fd410000000256b7ef010000000256bf4201000000000000000,0x400,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,19],⟨[],[0]⟩⟩,[(27737,.height 7),(15409,.height 8),(35304,.vote 6 7),(9223,.vote 7 8),(12327,.nested 6 7)],0x100000029ace2218100000024da7763810000001fdbf6f0e100000020b86378010000001b8dcd50c10000001add767e4100000016633729810000001c5d55989100000018e7ecf041000000181a32500100000014504ab8210000000c0e0adb010000000a2827a601000000125e6a5c010000000eecb66ac10000000b7b0315c10000000b7b01dd41000000089c41db21000000052a90a9010000000371b5c601000000105c44f5e10000000dc6f638c10000000d169f66410000000a553af4810000000371c46c01000000052a8b2ac10000000371b21c81000000000000000,0x480,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,23],⟨[],[0]⟩⟩,[(29255,.height 7),(16253,.height 8),(35404,.vote 6 7),(6086,.vote 7 8),(13002,.nested 6 7)],0x10000002bf4f9b80100000026defb2c01000000219a7cf0410000002282fb5f010000001d0ffd73810000001c55feb481000000179cff88010000001dde236081000000190c56d68100000018ed58e0c1000000143459b4410000000cb703b1010000000a1a316e01000000135ff218010000000fbdf4b3810000000c1bf887810000000c1bf616810000000914f97b41000000057301950100000003a2010e010000000e87f93b810000000ae5fbd70100000003a2010e010000000572f6988100000003a1f9bb01000000000000000,0x28,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,27],⟨[],[0]⟩⟩,[(28076,.height 7),(15598,.height 8),(36722,.vote 6 7),(7126,.vote 7 8),(12478,.nested 6 7)],0x10000002a2f798701000000254df39901000000203fcdb7c1000000211eed78010000001be427a3810000001b31a7d68100000016a961cf010000001cf49c2c81000000190cfd76c100000017a7fc080100000013d237a2410000000c33d6260100000009e920650100000012d38f21010000000f570c76810000000b9f0a1b810000000c33c954c100000008b746aa41000000053ac97e01000000037c8654010000000d3f8e86810000000a758ba901000000037c865401000000037c7f0101000000000000000,0x28,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,31],⟨[],[0]⟩⟩,[(28903,.height 7),(16057,.height 8),(36288,.vote 6 7),(5906,.vote 7 8),(12846,.nested 6 7)],0x10000002b6d6b920100000026671ab2010000002132d8f4c100000022188d47010000001cb65aac810000001bfe97378100000017542812010000001dcb965a81000000194f1812410000001897549d4100000013ece577c10000000c8fc2dd0100000009f66e2801000000136188d5010000000fcabb35810000000bf6ac30810000000c8fcfae4100000008f9020ec100000005622ef1010000000396c9f6010000000ac46535010000000396c9f6010000000396d14901000000000000000,0xa,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,47],⟨[],[0]⟩⟩,[(12791,.height 7),(11628,.height 8),(9312,.vote 5 6),(39893,.vote 6 7),(14334,.vote 7 8),(7979,.wait 5 6 5),(4063,.nested 6 7)],0x100000019ab15ab8100000016f0739281000000144b3b2421000000159cdf812100000012da977f81000000126659328100000010e72dc4410000000eab239ce10000000d0060d1c10000000cc641ab410000000b0cf716810000000b5fe88d11000000072623a00100000009e9273521000000082094fb810000000726e108410000000439c9ddc1000000034015ea8100000005afef0f1100000002995c080100000004e082791100000001f36b900100000001f3633741000000000000000,0x20000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,1,1,3,3,15,5,63],⟨[],[0]⟩⟩,[(12553,.height 7),(12553,.height 8),(56295,.vote 6 7),(18598,.vote 7 8)],0x10000001aa7bd710100000017d9739b01000000150b29c501000000150b29c501000000123cdfef01000000123cdfef010000000f6e96190100000013a404da0100000010d5bb040100000010d5bb04010000000e07712e0100000009d2026d01000000086add8201000000086add82010000000703b89701000000059c93ac01000000059c93ac0100000004356ec10100000004356ec10100000002ce49d60100000002ce49d601000000000000000,0x4000000,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,69],⟨[],[0]⟩⟩,[(38534,.height 8),(8824,.gap 5 7),(40964,.nested 6 7),(11679,.successor 7)],0x100000023e6f34d010000001f987bdb010000001a1072f90100000020304a2901000000196eafd70100000014886a170100000012ad158501000000140d63f301000000146815b9010000000f81cff9010000000ea2f04f010000000529e0e1010000000318a57b010000002c9707ecc100000023e75766010000001abd91d2010000001dfc99f60100000015cf494a0100000009f27b6a010000000600a7ca010000001cceafec0100000016193e65010000000f63ccde01000000112af5dd010000000b71f93e0100000001f8e9d001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,71],⟨[],[0]⟩⟩,[(38244,.height 8),(8814,.gap 5 7),(40975,.nested 6 7),(11967,.successor 7)],0x100000023b45a6b810000001f6e2eff8100000019ea496161000000201eec5c01000000195d4c8bc1000000146663c341000000129bacbb8100000013e91dc16100000014584c95c10000000f6163cd410000000e92d86f8100000005186d1b010000000307f023010000002d5acc808100000023b57503410000001a93c7e2210000001dcc6f074100000015a6ed902100000009cde7668100000005df94fe010000001618fe4ec10000000f63715081000000112c23fcc10000000b72c2a88100000001f8575401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,15,5,79],⟨[],[0]⟩⟩,[(36538,.height 8),(8551,.gap 5 7),(41247,.nested 6 7),(13664,.successor 7)],0x100000022820602810000001e6ca9b48100000019005394e10000001fb334ad0100000018efe4bbc10000001393fd7541000000122c94ca81000000132d553ee100000014118bcac10000000eb5a484410000000e42e13e8100000004a5f4e80100000002a58c26010000002c1f719b2100000022d94277e100000019931354a10000001d1d6219e100000014cbd85ba100000008c7b0ef81000000051cdc5c010000000f58ccb4810000000b8637208100000001e94aca01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,5,87],⟨[],[0]⟩⟩,[(42148,.height 6),(50604,.height 8),(4832,.nested 6 7),(2416,.successor 7)],0x1000000548bfb60010000004a2e5370010000003f9cd4040100000040a009700100000035dab28801000000350b5498010000002b155ba001000000387fe1e8010000002eac7898010000002ddd1aa80100000023e721b001000000158aadd0010000001028025c010000003971cf80010000002eac78980100000023e721b00100000023e721b0010000001aed5944010000001028025c010000000ac556e8010000001028025c010000000ac556e801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,5,95],⟨[],[0]⟩⟩,[(43776,.height 6),(50479,.height 8),(3830,.nested 6 7),(1915,.successor 7)],0x1000000558e0481010000004b055c440100000040539c9e41000000412111aa0100000036463a9b8100000035a1dcf8810000002b6b638d01000000399515a6c10000002fc2e62e810000002e65477f01000000242ece138100000015b5b5700100000010484814010000003a9dbd3d010000002fc2e62e81000000242ece138100000025fdf0b2c10000001b2319a44100000010484814010000000adadab8010000000adad36501000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,5,111],⟨[],[0]⟩⟩,[(34047,.height 8),(9836,.gap 5 7),(39993,.nested 6 7),(16124,.successor 7)],0x10000001f9784a9c10000001bc96cfcc100000017f427d9210000001f4090880100000018871bc84100000012b061a2c100000011cda7088100000011481ffd2100000012f47cf0410000000d1dc2cac10000000d54713481000000045abd8901000000021459bd01000000280ed260010000001f5e5e894100000016adeab28100000018c5e87141000000112edd9e8100000007c17a788100000004018ff2010000000232d20801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,5,127],⟨[],[0]⟩⟩,[(91148,.height 8),(5902,.nested 6 7),(2951,.successor 7)],0x10000005cc48074810000005294bc9081000000480edaa101000000497324bc810000003eb6a9e5810000003d6dbe40b100000033c1e5e0810000003dbf018181000000344e9cd381000000332e25c7c1000000297d068b41000000276d587c010000001d92025d010000003efd055f01000000344e9cd381000000297d068b4100000029e68fc1810000001f382736010000001d92025d0100000013b6ac3e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,7,0],⟨[],[0]⟩⟩,[(32243,.height 8),(6021,.gap 5 7),(29783,.nested 6 7),(31952,.nested 7 8)],0x10000001f5d4355410000001ade3eb041000000163bb8fe6100000016a63c250100000012fc3dcd4100000011523132c10000000da832db01000000119886dfe10000000f054ecdc10000000d5b4233410000000a5d86fa8100000003001cf681000000010df754010000001012f590c10000000b353f96810000000ca4ff43c100000008738c68810000000179d3a2010000000010a6b2010000001f01ae82410000001a8afd364100000015f0cadd61000000165b4e040100000012b9a30541000000110f966ac10000000d6deb6c010000001155ec17e10000000ecb075ec10000000d20fac4410000000a2b92e48100000002d67c398100000000eca9f0010000000fd8ae21c10000000b034b80810000000c7b5e86c100000008523f04810000000158863e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,7,0],⟨[0],[]⟩⟩,[(24973,.height 7),(10543,.vote 5 6),(8017,.vote 5 7),(19192,.vote 6 7),(4863,.wait 4 5 4),(12760,.nested 5 6),(16770,.nested 6 7),(2884,.slope 4 5)],0x1000000182680fb3100000014cd9be1710000001542c693c10000001268a94561000000118cc8e8810000000eb67e08610000000f9c2994010000000dc0462f810000000cf8d6e3410000000aef515dc1000000092adf3e9100000005801c13010000000b133ab661000000085ca0c85100000007558488010000000580236601000000049575915100000001d561220100000011535940b10000000efb9b51310000000c8d66c8710000000d02917ac10000000b1324bd610000000a3e302361000000085c8e78d10000000846a50c010000000755723881000000069ee9b481000000058014c00100000004956c699100000001d559cf01000000059317506100000003c72df35100000002c011b30100000001d561220100000001d5635241000000000000000,0x319000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,1,1,3,3,15,7,1],⟨[],[0]⟩⟩,[(33926,.height 8),(6856,.gap 5 7),(27086,.nested 6 7),(32132,.nested 7 8)],0x100000020421844010000001d5d4a4501000000188c8b624100000018ed695b8100000014feb06901000000137b3884010000000f8c7f9181000000130535f1c1000000103b81d0810000000eb809eb810000000b8d77d10100000004a81de281000000023163d20100000010960ef7810000000bd5e8bd010000000c5aa57381000000085ea6110100000002559c48010000000066a74c010000001b5c05c90100000016be9a8c41000000171f788581000000136413390100000011e09b54010000000e25360781000000116a98c1c10000000ed43846810000000d50c061810000000a5981ed0100000003a77ba4810000000164153a010000000f2ec56d810000000aa1f2d9010000000b5a033581000000079157790100000001884db001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,7,3],⟨[],[0]⟩⟩,[(13054,.height 5),(31852,.height 8),(6481,.vote 6 7),(19373,.vote 6 8),(10443,.nested 6 7),(18798,.nested 7 8)],0x10000002a62dbec51000000255e168e5100000020d9e2140100000020659559410000001c31f5da010000001bc8d0340100000016f85328c100000017a7794b4100000013ed953fc10000001377fbf6a10000000facee7c610000000d21582681000000074b6ce9c1000000127ab1bd410000000e96c2f0210000000babcd51c100000008c0da7281000000074b63c20100000002eaf4b401000000152e0f440100000011fb9d6401000000119277be010000000e37750cc10000000d7120d5410000000b2cb723c10000000ab71ddaa100000008618aba61000000074b6ce9c100000002eafc070100000009b9d3a141000000074b5f2e210000000460698fc100000002eaf10a8100000002eaf4b401000000000000000,0x4,3⟩,
  ⟨⟨[0,1,1,3,3,15,7,5],⟨[],[0]⟩⟩,[(12396,.height 5),(30246,.height 8),(14315,.vote 6 7),(4614,.vote 6 8),(10663,.vote 7 8),(9917,.nested 6 7),(17850,.nested 7 8)],0x1000000295fc68761000000249bc731610000001f5d43ddf10000002195ca8bc10000001c990d74010000001aa12cc311000000172e19074100000016e80748c100000014bf5ba44100000012db944a610000001040d6dda10000000dda7d0041000000084fe2c50100000010bb70ab410000000d3de78d410000000a44640ac100000007b34a92e100000006ed43140100000002c54e080100000015264a5981000000118c3445c10000000dda786c610000000b152b4ec1000000084fdf1b8100000006ed39ec4100000002c546b501000000093c6026c100000006ed47a7e10000000427fa8a4100000002c551b18100000002c54e0801000000000000000,0x8,3⟩,
  ⟨⟨[0,1,1,3,3,15,7,7],⟨[],[0]⟩⟩,[(11980,.height 5),(29231,.height 8),(17710,.vote 6 7),(14244,.vote 7 8),(9584,.nested 6 7),(17251,.nested 7 8)],0x100000027dab0fb81000000233fa29a810000001e4fd394410000001f8695f2410000001bab77eb8100000019eb9c6e4100000016c2b93c4100000016399ea9e1000000141538f4410000001295583fc10000001010fa5d010000000d637cd42100000008087d2e810000000eba418c010000000c0cc1440100000008ed00f00100000006b1c0b40100000006b1c0b40100000002ad80480100000010f576cb810000000d637840410000000ab5f7f841000000080879850100000006b1bc202100000002ad7c9e8100000008ed00f00100000006b1c0b4010000000404406c0100000002ad80480100000002ad804801000000000000000,0x8,3⟩,
  ⟨⟨[0,1,1,3,3,15,7,11],⟨[],[0]⟩⟩,[(9768,.height 5),(1411,.height 7),(23725,.height 8),(28406,.vote 6 7),(13812,.vote 7 8),(7814,.nested 6 7),(15064,.both 7 8)],0x100000021202241510000001d3985b95100000019223753d100000019d4c380010000001645b83c0100000015c34f3981000000128eef3e41000000127c4708410000001020a4aa810000000fb0dcf1810000000d199b3e010000000aeab0e4c1000000068cd2c7010000000c8c66c7c100000009d32837010000000764de628100000005754d6c810000000575569441000000022ef0ed010000000d078b85810000000aeaa400c1000000080c91b401000000068cc877010000000575569441000000022ef0ed01000000057549b041000000022ee69d01000000022eedf001000000000000000,0xa00,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,15],⟨[],[0]⟩⟩,[(748,.height 5),(23911,.height 7),(9808,.height 8),(29207,.vote 6 7),(13784,.vote 7 8),(8440,.both 5 6),(14102,.nested 6 7)],0x1000000210b45cc010000001d3129f3010000001934e0b99100000019e185ca01000000167e06fb010000001592acbc8100000012a282dac10000001289b5c841000000104dc528010000000f840a17010000000d276a34010000000af62fe9410000000693b646010000000cb93d426100000009dd7f64810000000788c07301000000057b08c201000000057b11e9c1000000023137e0010000000af63f4ac10000000693c29401000000057b2439410000000231468601000000057b0efbc1000000023135880100000002313cdb01000000000000000,0xa00,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,19],⟨[],[0]⟩⟩,[(26797,.height 7),(14887,.height 8),(22861,.vote 4 5),(23545,.vote 6 7),(11910,.nested 6 7)],0x10000002798fb238100000022f06467810000001e399b06c10000001e6432f5010000001a10cc1581000000192da6ab810000001513057d01000000186a715f7100000015130b9781000000144c46950100000010a33d99c10000000b17784c0100000008519a39010000000ef953c9810000000b178348810000000b1785b9810000000851a360c100000004fdc2ef010000000353d74a010000000fce4b70c10000000d4f6824810000000ca5086b8100000009fb8d31010000000353d74a0100000004fdcdeb810000000353de9d01000000000000000,0x900,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,23],⟨[],[0]⟩⟩,[(27601,.height 7),(15334,.height 8),(36215,.vote 6 7),(8582,.vote 7 8),(12267,.nested 6 7)],0x1000000295b7ae5c1000000248f1990c10000001fb418a4610000001fdff76a810000001b6b53a1c10000001abbd88941000000164734c0810000001d219868c100000018958e83410000001878503ee10000001403ac76210000000bfef6fe010000000a01d885010000000eda1dacc10000000b6cb4f9c10000000b6cb3c1410000000891874621000000052420b601000000036d6b24010000000db5a711c10000000a483dc281000000036d6b240100000005241b37c1000000036d677a81000000000000000,0x12,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,27],⟨[],[0]⟩⟩,[(25976,.height 7),(14431,.height 8),(37999,.vote 6 7),(10049,.vote 7 8),(11545,.nested 6 7)],0x100000026ec116441000000226803af410000001dd632b9210000001dff7c7c8100000019ce024e410000001928db40c100000014f76112810000001bf2be9fc10000001831228141000000170b99da01000000135a8145810000000b4a1e9b0100000009ad3ece010000000e3152bcc10000000ac0842a410000000b4a2503a100000008106394e100000004d69f67010000000339bf9a010000000c41dcd8c100000009ad4277810000000339bf9a010000000339c34381000000000000000,0x900,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,1,1,3,3,15,7,31],⟨[],[0]⟩⟩,[(26489,.height 7),(14716,.height 8),(37888,.vote 6 7),(9133,.vote 7 8),(11773,.nested 6 7)],0x100000027b0d95e410000002315f6ef410000001e6d0baaa10000001e97262b810000001a5078be4100000019a80ebac10000001561614d810000001c8ddb3e0100000018714851a100000017c8de4e21000000138230e0e10000000b83326c0100000009c11626810000000e7913e0c10000000af6e02e410000000b8338d4a100000008392897e100000004ef159c01000000034a0e680100000009de2ee181000000034a0e6801000000034a121181000000000000000,0x240,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,47],⟨[],[0]⟩⟩,[(7884,.height 7),(13614,.height 8),(10241,.vote 5 6),(42722,.vote 6 7),(18290,.vote 7 8),(6781,.wait 5 6 5),(467,.nested 6 7)],0x1000000180616b9c1000000159f06abc1000000134a293e21000000140251e66100000011b0cb930100000011a36f2a01000000100865f1c10000000e57a3e1610000000cb79801c10000000cb0e9cd410000000b0f3260810000000bc08347f100000007be671e010000000752e1b801000000067eafd1c10000000402159cc1000000032de3b68100000005e0422b71000000030affd401000000042503b5f100000001a867760100000001a8684ec1000000000000000,0x2000000000,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,63],⟨[],[0]⟩⟩,[(19894,.height 8),(53537,.vote 6 7),(17068,.vote 7 8),(9501,.wait 7 8 7)],0x100000015a2e74e610000001369bb4c61000000112c4f685100000011390f0e810000000f196258e10000000ee663c0210000000cc6b70a810000001002f6cd510000000df009bde10000000dbd0b25210000000b9d5e6f810000000821606dc100000006f807d2c100000005cebb070100000004a5626c0100000004a5626c01000000037c09d101000000037c09d1010000000252b136010000000252a566c1000000000000000,0x48000000000,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,71],⟨[],[0]⟩⟩,[(36859,.height 8),(9057,.gap 5 7),(40768,.nested 6 7),(13315,.successor 7)],0x100000021e7f3df010000001dc9687e01000000193ac60b810000001a8b0b4001000000190d0a480100000013cbf57601000000124df47e010000001314110b8100000013e974bb010000000ea85fe9010000000e2d7e640100000004cfc8ea0100000002b591b60100000022d9739a0100000019e08e3b010000001cc6b6e80100000014d0f0fc01000000091bce2381000000054332d00100000016258bcf010000000f70722c010000001115ee90010000000b63f4600100000002063ee601000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,3,15,7,79],⟨[],[0]⟩⟩,[(30429,.height 5),(15906,.height 6),(36238,.height 8),(11618,.nested 6 7),(5809,.successor 7)],0x100000047285299e10000003dede3e2e1000000347624e9b100000036bb054a010000002e79e227810000002c3431cd0100000025685a0541000000223e97bde10000001ded0cc2810000001b8662830100000016abd4078100000016abdf04010000000a33bdf50100000027f5438f110000001e9b2ee28100000017ce03bfc10000001100de1b410000001100e7430100000006cd294e010000001100de1b4100000006cd21fb0100000006cd294e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,7,87],⟨[],[0]⟩⟩,[(40353,.height 6),(50742,.height 8),(5937,.nested 6 7),(2968,.successor 7)],0x100000053450597c10000004916c5e2c10000003ed34b4da10000003f12fbee0100000035641d79c100000034655af8410000002ab67c840100000037ca2c92810000002e45c5b3410000002d46fdb38100000023981f3f41000000155b3a988100000010046b08010000002e45d93b4100000023983056410000002398318ec10000001ab224b5e1000000100479ae010000000aada6740100000010047f2c410000000aadaa1d81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,7,95],⟨[],[0]⟩⟩,[(42000,.height 6),(50615,.height 8),(4923,.nested 6 7),(2462,.successor 7)],0x100000054513f5d4100000049f782d8410000003f8c2a92e10000003fc0fdd40100000035d0e7d14100000034fd9accc10000002b0d84ca0100000038df3d5ff10000002f5ba6e8410000002dd0ac488100000023e09645c10000001586bebb8100000010250ff7010000002f5b92664100000023e0852ec100000025abc0f6e10000001ae86542a100000010250151010000000ac35636010000000ac3613281000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,7,111],⟨[],[0]⟩⟩,[(25338,.height 5),(58221,.height 8),(16441,.gap 5 7)],0x100000044ad4433010000003b569fce0100000031fffb690100000037095d71010000002db2b90c010000002cc7884e81000000281c3272810000001f52b29f010000001b057042010000001a1a3f8481000000156ee9a8810000002193fdbb010000000fd8630f010000002f3fb9bcc100000025dd8bda010000001a06dd5c0100000013852605010000001bf08eb0010000000d036eae0100000009569d1201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,7,127],⟨[],[0]⟩⟩,[(86930,.height 8),(13070,.vote 6 7)],0x10000005a291ff2910000005072099c9100000046a2b1ec0100000046ed7b6e010000003d366518010000003c7b6d530100000032c456fd010000003ceb9b9601000000337f4ec20100000032c456fd01000000290d40a70100000026dc5958010000001d2543020100000030936fae0100000026dc59580100000026dc5958010000001d254302010000001d25430201000000136e2cac01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,11],⟨[],[0]⟩⟩,[(20810,.height 7),(41556,.vote 3 4),(175,.vote 5 6),(21822,.vote 6 7),(5846,.wait 5 6 5),(9792,.nested 6 7)],0x1000000133eec870100000010eb8b89010000000e8e97f6210000000dcc3acd810000000b888a14c10000000c2bf604c100000009c25796a10000000b191c380100000007c0dd0001000000084cf06001000000065ac7140100000004dd6dbd210000000276747c0100000004c89890c1000000039a3460a10000000224cd2a01000000016dde1c01000000016de34e81000000000000000,0x100800000,4⟩,
  ⟨⟨[0,1,1,3,3,15,15,0],⟨[],[0]⟩⟩,[(34199,.height 8),(5385,.gap 5 7),(28054,.nested 6 7),(32362,.nested 7 8)],0x100000021a1b9f7410000001ce7d06ac1000000182de6de41000000182de6de410000001373fd51c10000001373fd51c10000000f82bc2dc100000013ab961b810000000f8bbd7a010000000f8bbd7a010000000c348d4101000000047d9843c100000002638b2d010000000b7861de0100000008a8ce710100000002048ec50100000000691d2e010000001f5f997a410000001ada3e84c10000001654e38f410000001654e38f4100000011cf8899c100000011cf8899c10000000e12d60cc100000012072163810000000e1bd759010000000e1bd759010000000af935b7010000000376cf50c1000000019150d1010000000a3ed7c10100000007d6941501000000013421d601000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,1,1,3,3,15,15,0],⟨[0],[]⟩⟩,[(27786,.height 7),(9174,.vote 5 6),(11384,.vote 5 7),(17011,.vote 6 7),(8576,.gap 4 6),(6861,.nested 5 6),(19210,.nested 6 7)],0x10000001a19ea4ee1000000165ae94ec100000016b8263ff10000001313c8f2710000001313c8f2710000000fea1a94c1000000104c3bbc610000000d9d3aeee10000000d9d3aeee10000000b1f4cff21000000099593d84100000005c023ad010000000995a193e100000005c02ea98100000004cace800100000001eab90001000000136e0e0b1100000010bf0d3d910000000df1efa7f10000000e605930810000000bb15863010000000bb158630100000009958f4461000000090255c0c10000000748b173410000000748b1734100000005c020038100000004cac5584100000001eab1ad0100000004cad313e100000001eabca98100000001eab90001000000000000000,0x8800,4⟩,
  ⟨⟨[0,1,1,3,3,15,15,1],⟨[],[0]⟩⟩,[(34148,.height 8),(5341,.gap 5 7),(28119,.nested 6 7),(32392,.nested 7 8)],0x10000001fbdcc77c10000001cd48091c1000000181bd59fc1000000181bd59fc100000013632aadc100000013632aadc10000000f739f290100000013a3c86d410000000f83ec22410000000f83ec22410000000c2d2f448100000004700a6a81000000025b37d4010000000b6be4d88100000008a42f948100000001fa929e0100000000647aa8010000001ade1b49c10000001657adabc10000001657adabc100000011d1400dc100000011d1400dc10000000e13f1dd010000001211ddcd410000000e243ed6410000000e243ed6410000000affbf4c810000000374d7c68100000001924284010000000a3e74e08100000007db3a448100000001319d4e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,3],⟨[],[0]⟩⟩,[(32367,.height 8),(7927,.vote 6 7),(5085,.gap 5 7),(23766,.nested 6 7),(30854,.nested 7 8)],0x10000001da5c458c10000001a07bd5bc1000000178ff584c100000015d696cbc100000013153f2b4100000013153f2b410000000f4485aa4100000013280959810000000f3ecea7010000000f3ecea7010000000bff90cd0100000004fb1f464100000002d921b70100000009ed885301000000075106a10100000001d01d7a010000000056931601000000160a5fa1c100000011baf2d34100000011baf2d3410000000e1582dd4100000011cdbd01810000000e0fcbda010000000e0fcbda010000000afbd78b010000000422af8f41000000022bfb8b0100000008e9cf110100000006a3e075010000000122f74e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,5],⟨[],[0]⟩⟩,[(11716,.height 5),(28586,.height 8),(16658,.vote 6 7),(16798,.vote 7 8),(9372,.nested 6 7),(16870,.nested 7 8)],0x100000026e3b754810000002262aaaa810000001d7ac6a3d10000001f6c8631810000001a72cfa3010000001959433881000000164236ad01000000159a97e8c1000000131dbca181000000122c68d8810000000fb64144010000000d17f0504100000007db27f5010000000bc8b0f301000000068bea6c81000000068bfcbc01000000029e65180100000013a3bf45810000000ff93b43010000000d17d4d90100000009f35acd8100000007db11fc01000000068bf39441000000029e5dc501000000068bea6c81000000029e567201000000029e651801000000000000000,0x8,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,7],⟨[],[0]⟩⟩,[(11165,.height 5),(27242,.height 8),(17839,.vote 6 7),(18745,.vote 7 8),(8932,.nested 6 7),(16077,.nested 7 8)],0x100000024f03620b100000020a560dbb10000001c17e6a1f10000001d0c4378c100000019346c118100000018281bb6c1000000153641dfc1000000149687ad2100000012379e1bc10000001151a260410000000ef91cdb010000000c7a474a61000000077c8e6d810000000b3ae61f01000000063d2a8301000000063d2a8301000000027eddce010000000f38f4d9810000000c7a398ec1000000097b95cac1000000077c837101000000063d1cc761000000027ed2d181000000063d2a8301000000027eddce01000000027eddce01000000000000000,0x40,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,11],⟨[],[0]⟩⟩,[(2821,.height 5),(29147,.height 8),(14905,.vote 6 7),(13965,.vote 7 8),(6930,.both 5 6),(13346,.nested 6 7),(18886,.nested 7 8)],0x10000001ff1e42c110000001c5f478c1100000018c9bde0e100000018fb54b64100000015774ab6e100000016b27c6961000000137ec4e6e10000001208a2ade10000000f4975dca10000001057a075a10000000dc2f0e0410000000b77af6e5100000006e1722d010000000a5224e44100000005bbe8b2d100000005bbcd3b91000000024b239e010000000d85edf1610000000b77c83de10000000850a3cca100000006e186064100000005bbd66351000000024b2af10100000005bbdce361000000024b302441000000024b1a2b41000000000000000,0x8,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,15],⟨[],[0]⟩⟩,[(27328,.height 8),(16168,.vote 6 7),(16189,.vote 7 8),(8507,.both 5 6),(13612,.nested 6 7),(18195,.nested 7 8)],0x10000001b9319ae4100000018853d6e4100000015654daed100000015d7495f6100000012db50b25100000012db50b2510000001159d720710000000f7efea4b10000000d648585b10000000d648585b10000000c3f7054e10000000a34d48af1000000061fb63a81000000092fa275a1000000051a814ad1000000051a6efb51000000020a982e010000000a34c27f71000000061fa7cae1000000051a5817f1000000020a85de81000000051a73d331000000020a9c0de1000000020a8d67e1000000000000000,0x100,4⟩,
  ⟨⟨[0,1,1,3,3,15,15,19],⟨[],[0]⟩⟩,[(15775,.height 7),(8764,.height 8),(50511,.vote 3 4),(11974,.vote 6 7),(5965,.vote 7 8),(7011,.nested 6 7)],0x100000019a74ca34100000016e93ba2410000001416458241000000120597b6410000000f4786b5410000000f4786b5410000000cbb9b3a81000000112e6a43410000000df2fc5d010000000df2fc5d010000000bc0ddc68100000006db2e2c0100000005e070b80100000006879431c100000004e5aeb02100000002f0385c0100000001f57ae8010000000af8422f4100000007719b154100000007719b154100000005e06d0e8100000001f57ae80100000001f5773e81000000000000000,0x140000000,4⟩,
  ⟨⟨[0,1,1,3,3,15,15,23],⟨[],[0]⟩⟩,[(27500,.height 8),(28468,.vote 6 7),(33261,.vote 7 8),(3479,.nested 6 7),(7292,.both 7 8)],0x10000001eebdde6410000001bd915e24100000018c64dde4100000018c64dde4100000015b385da4100000015b385da4100000012c8f5944100000016c926d1a100000013cd5f0ec100000013aeb40d4100000010d37948010000000c52f610410000000a3ecec2810000000943e4ec010000000694a76a8100000006d5ccf0c100000004a2faa1810000000392f1d98100000002ea89638100000000f8d97f8100000000f8d66481000000000000000,0x2200,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,1,1,3,3,15,15,27],⟨[],[0]⟩⟩,[(19484,.height 7),(10824,.height 8),(21788,.vote 3 4),(14179,.vote 6 7),(5583,.vote 7 8),(19484,.both 3 4),(8659,.nested 6 7)],0x10000001a2a47146100000016f0217b2100000016355e9b610000000fd7f2fda10000000ecb3e7861000000178102c8610000000faeffa921000000147e75c4610000000d1455a16100000016102bdec10000000df816d2210000000877cc0e0100000006fc0db30100000008107e21c1000000060c5e242100000003a1080801000000026b5ab0010000000dde7f79c1000000074229b281000000026b695601000000026b570681000000000000000,0xa00000,4⟩,
  ⟨⟨[0,1,1,3,3,15,15,31],⟨[],[0]⟩⟩,[(14059,.height 7),(7810,.height 8),(54304,.vote 3 4),(11798,.vote 6 7),(5780,.vote 7 8),(6248,.nested 6 7)],0x100000017649b7f0100000014f2ee2801000000128140d101000000100f937a010000000d9de623010000000d9de623010000000b58e93a0100000011a1ceab010000000cbe73fd010000000cbe73fd010000000a79771401000000061c2db001000000053cbb8a0100000005d1a3a801000000045d3abe01000000029e56720100000001bee44c01000000053cca300100000001bef2f20100000001bee44c01000000000000000,0x480000,4⟩,
  ⟨⟨[0,1,1,3,3,15,15,47],⟨[],[0]⟩⟩,[(15766,.height 8),(60778,.vote 3 4),(16198,.vote 5 6),(7258,.vote 7 8)],0x100000011d7fc4c010000001014eaaa010000000e51d908010000000e188d10010000000c557b6e010000000c557b6e010000000a9269cc010000000c8ec766010000000908a422010000000908a422010000000745928001000000059f26da01000000059f26da0100000008cf582a01000000054934e60100000003862344010000000386234401000000000000000100000000000000010000000000000001000000000000000,0x802000000,5⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,0],⟨[],[0]⟩⟩,[(50296,.height 9),(4895,.nested 7 9),(44810,.nested 8 9)],0x100000039b5bc6a8100000032b33cefc10000002bb0bd75010000002bb0bd750100000024ae3dfa4100000024ae3dfa410000001dabbe7f8100000024ae3dfa410000001dabbe7f810000001dabbe7f8100000016a93f04c100000016a93f04c10000000fa6bf8a01000000196f92e401000000131c227981000000131c2279810000000cc8b20f0100000001a1c094810000000021d13a0100000038ead50e8100000031f93e30c10000002b07a753010000002b07a75301000000241610754100000024161075410000001d2479978100000024161075410000001d247997810000001d247997810000001632e2b9c10000001632e2b9c10000000f414bdc01000000190a1f360100000012c797688100000012c79768810000000c850f9b01000000015e1e2081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,0],⟨[0],[]⟩⟩,[(47548,.height 8),(5132,.wait 6 7 6),(47319,.nested 7 8)],0x10000002ff22448d1000000294eb464c1000000295100048100000022ae30634100000022ae3063410000001c1dbdc00100000022a501e4410000001c023243010000001c02324301000000156d286041000000156d2860410000000ebc930081000000184d097301000000123d0db5c1000000123d0db5c10000000c2d11f881000000015b684101000000000d1a7e01000000364654f6110000002faa1293d1000000290d2feec1000000290f7b8e810000002273392c410000002273392c410000001be953c801000000226a0aad410000001bcdc84b010000001bcdc84b01000000153f4ba741000000153f4ba7410000000e954386810000001825b9f901000000121c4b7ac1000000121c4b7ac10000000c12dcfc810000000141334501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,1],⟨[],[0]⟩⟩,[(51021,.height 9),(5820,.nested 7 9),(43159,.nested 8 9)],0x1000000385db2af8100000034084cf2c10000002cf640c1810000002cf640c18100000025e434904100000025e43490410000001ed2285f0100000025e43490410000001ed2285f010000001ed2285f0100000017c01c2dc100000017c01c2dc100000010ae0ffc81000000197c7a1d01000000133a919cc1000000133a919cc10000000cf8a91c810000000289f79a010000000074d81c010000003185a858c10000002aae0835810000002aae08358100000023d668124100000023d66812410000001cfec7ef0100000023d66812410000001cfec7ef010000001cfec7ef01000000162727cbc1000000162727cbc10000000f4f87a881000000181df1c90100000012167556c100000012167556c10000000c0ef8e48100000001a0476201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,3],⟨[],[0]⟩⟩,[(47762,.height 9),(6339,.wait 7 8 7),(45899,.nested 8 9)],0x100000033510b6fa10000002dfa9019a10000002a45235dd100000027b762094100000023a932478100000023a93247810000001d2119fcc1000000239ddaf7c10000001cff140d810000001cff140d810000001671501ae10000001671501ae10000000fc1863901000000181044cf010000001226da1dc10000001226da1dc10000000c3d6f6c810000000261f27541000000006a9a0a010000002830212bd100000021c97d1a8100000021c97d1a810000001b76b1d4c100000021be25cac10000001b54abe5810000001b54abe58100000014fc34f7e100000014fc34f7e10000000e81b81b0100000016d076b101000000111c5904c1000000111c5904c10000000b683b5881000000018cbe6141000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,5],⟨[],[0]⟩⟩,[(47354,.height 9),(7731,.wait 7 8 7),(44915,.nested 8 9)],0x1000000321679f8710000002ccbaaea7100000026dba2f6510000002a7ab569c100000023eea4898100000021010af4410000001d7e3d60c100000020bdab20210000001d54becd810000001ad23b290100000016dd6d36e100000016dd6d36e1000000103c9d0d01000000174714e7010000001198338fc10000001198338fc10000000be952388100000002fafcb941000000008b8f8a0100000027c0e7b7c1000000217a9e9c810000001b4fff38c10000001b2680a58100000014f4f6d3e100000014f4f6d3e10000000e99ee6f0100000015a4664901000000103b4cb6c1000000103b4cb6c10000000ad233248100000001e3dda541000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,1,1,3,3,15,15,63,7],⟨[],[0]⟩⟩,[(47290,.height 9),(7750,.wait 7 8 7),(44961,.nested 8 9)],0x100000031a60cb1a10000002c5d1263a100000026c668147100000027e342c38100000023dbde824100000020ed8064810000001d6d09468100000020aa09d2e10000001d437098010000001ac0447e8100000016cdac948100000016cdac9481000000102e4fe28100000017389ad901000000118bc53041000000118bc530410000000bdeef878100000002ef967e81000000008544360100000021842b8f410000001b57f86e810000001b2e5fc00100000014fb3dd78100000014fb3dd7810000000e9e83408100000015a8ce3701000000103e9aa941000000103e9aa9410000000ad4671b8100000001e50e1281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,11],⟨[],[0]⟩⟩,[(47718,.height 9),(9072,.wait 7 8 7),(43210,.nested 8 9)],0x1000000328f1f8ef10000002d39e67cf1000000280a341a7100000027809b9701000000222b62850100000024fc878e810000001e92b4b50100000021e7a4d3c10000001bf7e3d2010000001e6203910100000017f013318100000017f0133181000000114d71ae01000000171ce1ae010000001196260c810000001196260c810000000c0f6a6b0100000004082ea7010000000101f3280100000020a744c7810000001abe6b82010000001a8dba5e01000000149cc39281000000149cc392810000000e7b1ba30100000014170836010000000f114628810000000f114628810000000a0b841b010000000237cbc401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,15],⟨[],[0]⟩⟩,[(47593,.height 9),(9140,.wait 7 8 7),(43267,.nested 8 9)],0x100000031dfd5bc410000002c8e303141000000272d5c2021000000276506b6c10000002213612bc10000002213612bc10000001e7f1055c10000002134b6d1410000001be31146410000001be311464100000017df6b430100000017df6b4301000000113fc6304100000016fe02d901000000117c646bc1000000117c646bc10000000bfac5fe8100000004007c0ac100000000f78924010000001acb8f4e0100000014a7aecd4100000014a7aecd410000000e83ce4c810000001417676d010000000f118d91c10000000f118d91c10000000a0bb3b681000000023c0d4b01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,19],⟨[],[0]⟩⟩,[(48112,.height 9),(8282,.wait 7 8 7),(43606,.nested 8 9)],0x100000031e7fa08910000002c877b3891000000275081bb0100000026b8438ce10000002157c4bce10000002157c4bce10000001b78f5e1a100000024f0a26de10000001e583ea5610000001e583ea56100000017d614b1a100000015664ac0a1000000112777146100000014a3dbd8c1000000120427ab810000000f945dba810000000c58b7110100000003ca3bd9e10000000101d5dc0100000020a829f3810000001a90b119010000001a90b11901000000148f7213410000000e61bf64010000000f7f9105810000000a550b590100000002065a0581000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,23],⟨[],[0]⟩⟩,[(48758,.height 9),(8288,.wait 7 8 7),(42954,.nested 8 9)],0x1000000325e711de10000002ceb76dbe1000000277779c901000000277b2ec701000000220834850100000021a1cb7a810000001c1944a3410000002292fe1cc10000001eecdc8a010000001c86664b01000000185ce51c8100000015f66edd8100000011a071c701000000153060bf4100000012775e4c810000001010e80d810000000cbe480b0100000004278b1c01000000014c1b88010000001a33d486010000001449eadc810000000e33854b010000000f391978810000000a2610fb010000000206ba2801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,27],⟨[],[0]⟩⟩,[(21178,.height 7),(5648,.height 8),(33602,.height 9),(27149,.vote 8 9),(12424,.nested 8 9)],0x10000003ea8b8476100000037e7dc6361000000313ae3492100000030f46220b10000002a33863cb10000002a4bc2842100000023189b34410000002b501d21010000002462d2ba0100000025148cc6010000001dfad3dc010000001d2b7ace0100000017ab130c0100000016ccea7d0100000012ef427001000000123d8864010000000e3371d4010000000bd589860100000004bbd09c01000000148332a4010000000fc76208010000000bd58986010000000719b8ea0100000004bbd09c0100000004bbd09c01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,31],⟨[],[0]⟩⟩,[(20747,.height 7),(2363,.height 8),(35454,.height 9),(26730,.vote 8 9),(14707,.nested 8 9)],0x10000003cde38be510000003652b132510000002fd61477f10000002fa13105210000002915a979210000002915a97921000000222d93e4310000002a0c7991010000002380f205010000002380f205010000001d5e9bcb410000001c6928b601000000172fbf16210000001628c10961000000128c9709c100000011ba3465410000000de971bc810000000b97e1d50100000004a32722010000000f752665410000000b97dd412100000006f4b534c100000004a323788100000004a3272201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,47],⟨[],[0]⟩⟩,[(9710,.height 7),(30202,.height 9),(22313,.vote 5 6),(17283,.vote 8 9),(15598,.nested 8 9),(4894,.slope 7 8)],0x10000002af6b463f10000002680d02bf100000022146aed8100000021f1995a810000001d7bb522810000001d7bb5228100000018c02dc4810000001baa7b3c010000001734970401000000173497040100000012beb2cc0100000013c304a4810000000ef427ef4100000011d78d36810000000c2f6a8e810000000d0e8c238100000009caea050100000008291e74010000000343a5c80100000009f8134c8100000006cb097b4100000004e56daf8100000003439e75010000000343a5c801000000000000000,0x20,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,63],⟨[],[0]⟩⟩,[(10646,.height 7),(10646,.height 8),(10646,.height 9),(52127,.vote 3 4),(15935,.vote 8 9)],0x100000024204b0851000000208e8a22510000001cfcc93c51000000196b08565100000015d947705100000015d94770510000001224e9e68100000019c754b60100000012a3d2ea0100000012a3d2ea010000000f121204010000000f121204010000000be5d854010000000be5d854010000000984ad10010000000984ad1001000000072381cc0100000005f2ec2a0100000002612b440100000005f2ec2a0100000002612b440100000002612b4401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,79],⟨[],[0]⟩⟩,[(39196,.height 8),(39196,.height 9),(21609,.vote 8 9)],0x1000000533ab97c010000004a77e9540100000041b5192c0100000041b5192c0100000038f249040100000038f2490401000000302f78dc0100000038f2490401000000302f78dc01000000302f78dc01000000276ca8b401000000276ca8b4010000001ea9d88c010000002992a3fdc100000022088546010000002208854601000000198663f4810000000d24383c0100000008c2d028010000001185a050010000000d24383c010000000d24383c0100000008c2d02801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,95],⟨[],[0]⟩⟩,[(40866,.height 8),(40866,.height 9),(18268,.vote 6 7)],0x100000056c686f2010000004da427e6010000004481c8da010000004481c8da010000003b5f69ce010000003b5f69ce01000000323d0ac2010000003b5f69ce01000000323d0ac201000000323d0ac201000000291aabb6010000002830d568010000001e729228010000002830d568010000001e729228010000001ff84caa0100000016d5ed9e010000000db38e920100000009225f0c010000000db38e920100000009225f0c01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,1,1,3,3,15,15,63,111],⟨[],[0]⟩⟩,[(41003,.height 8),(41003,.height 9),(17995,.vote 8 9)],0x10000005710ffe3010000004de6ca010100000044bc941f0100000044bc941f010000003b925e3d010000003b925e3d010000003268285b010000003b925e3d010000003268285b010000003268285b01000000293df27901000000293df279010000002013bc97010000002bf20a41010000002317ff90810000002292623e0100000019edc9ae810000000dbf50d301000000092a35e2010000000dbf50d301000000092a35e201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,127],⟨[],[0]⟩⟩,[(41384,.height 8),(41384,.height 9),(17231,.vote 6 7)],0x100000057e01be8010000004ea018f801000000456016080100000045601608010000003c201318010000003c2013180100000032e01028010000003c2013180100000032e010280100000032e010280100000029a00d380100000028b34020010000001ed55f200100000029a00d380100000020600a480100000020600a480100000017200758010000000de0046801000000094002f001000000094002f001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,191],⟨[],[0]⟩⟩,[(19892,.height 7),(60645,.height 9),(19463,.wait 7 8 7)],0x10000004f654c182100000046651d7d210000003d64eee2210000003d64eee2210000003464c047210000003464c047210000002b98ccfb4100000038cab4e8210000002fca864d210000002fca864d2100000026fe93014100000026fe93014100000021952e1661000000192ff927010000001495bf2d010000001495bf2d010000000ffb8533010000001c7322f5d10000000d8e227e0100000009345fe041000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e2340010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb417800100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,15,79],⟨[],[0]⟩⟩,[(28519,.height 5),(4450,.height 6),(38147,.height 8),(19255,.nested 6 7),(9628,.successor 7)],0x10000003cf26e698100000034ffc945810000002d0d2421810000002fbdd02e0100000027cb2b0a0100000027cb2b0a01000000230f6962210000001d27d9d9810000001865241a810000001865241a81000000153f9ce4c1000000153fa26301000000098fdcd5010000001caf650ec10000000fefa865210000000fefacf901000000065fdeca010000000fefa86521000000065fdb2081000000065fdeca01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,95],⟨[],[0]⟩⟩,[(30480,.height 6),(51502,.height 8),(12012,.nested 6 7),(6006,.successor 7)],0x10000004c517f1f010000004327f9050100000039fe72eb0100000039fe72eb0100000030d4ecd10100000030d4ecd10100000028ad269a010000003336e2b8010000002a0d5c9e010000002a0d5c9e0100000021e596670100000014569aa0010000000f40f3f80100000021e5966701000000196c2ef8810000000f40f3f8010000000a2b4d50010000000a2b3eaa01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,111],⟨[],[0]⟩⟩,[(15239,.height 5),(61587,.height 8),(23174,.gap 5 7)],0x10000003ffc962d01000000376693bf010000002ed0915101000000331b9288010000002a85901a010000002a85901a01000000263a8ee3010000001da48c750100000019598b3e0100000019598b3e01000000150e8a07010000002012b75c010000000f78071701000000261dbf660100000014a60dfb010000001bf08eb0010000000dc40952010000000896026e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,15,15,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 6 7)],0x100000053488ebe810000004a6a056b81000000418b7c1881000000418b7c188100000038acf2c58100000038acf2c5810000002fce69728100000038acf2c5810000002fce6972810000002fce69728100000026efe01f81000000237a254c010000001a9b9bf901000000237a254c010000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,3,15,19],⟨[],[0]⟩⟩,[(11146,.height 6),(23250,.height 7),(59552,.vote 4 5),(6052,.slope 6 7)],0x10000001cd494b60100000018fc80e20100000015246d0e0100000015246d0e01000000114c593a010000000dea9a5e010000000bafad24010000000bfe9074010000000a12868a010000000a12868a0100000007eb52240100000005c41dbe0100000003d813d40100000007b027a80100000005c41dbe0100000005c41dbe0100000003d813d401000000000000000,0x80000,4⟩,
  ⟨⟨[0,1,1,3,3,15,23],⟨[],[0]⟩⟩,[(9806,.height 6),(22861,.height 7),(60805,.vote 4 5),(6528,.slope 6 7)],0x10000001b6188eb0100000017baecaa0100000014145069010000001414506901000000106db428010000000e9abea7010000000af4143d010000000cc7f3a10100000009215760010000000af437a381000000074d9b62810000000579df650100000003a694ee010000000579f55e0100000003a6a39401000000000000000,0x80000,4⟩,
  ⟨⟨[0,1,1,3,3,15,27],⟨[],[0]⟩⟩,[(14094,.height 6),(14094,.height 7),(57196,.vote 3 4),(14616,.vote 4 5)],0x10000001ac6f42a0100000017a07d1601000000147a06020100000011538eee010000000e2d17da010000000da6aeac010000000a8037980100000011538eee010000000b06a0c6010000000a8037980100000007e029b20100000004b9b29e01000000032677140100000004b9b29e010000000326771401000000000000000,0x20100,4⟩,
  ⟨⟨[0,1,1,3,3,15,31],⟨[],[0]⟩⟩,[(2479,.height 6),(19868,.height 7),(4149,.vote 3 4),(64809,.vote 4 5),(8695,.slope 6 7)],0x1000000121513f2010000000f95b9a1010000000d51b967810000000c9fab21010000000a2050d00100000007a0f67f0100000005219c2e01000000085304c58100000005219c2e0100000005219c2e0100000002a241dd0100000003befc7d01000000027f52fe01000000027f61a401000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,1,1,3,3,15,47],⟨[],[0]⟩⟩,[(9492,.height 7),(32119,.vote 3 4),(28574,.vote 4 5),(29810,.vote 5 6),(5,.wait 5 6 5)],0x10000000bab0164210000000a9b6fe821000000098be8ba41000000087c4cf021000000076cbee381000000065d01e9c1000000054d950cc1000000065cb1cd01000000043dd81301000000043dd81301000000032e6b3601000000021fc33181000000021f22f8010000000000501cc1000000000000000,0x8000000000,6⟩,
  ⟨⟨[0,1,1,3,3,15,63],⟨[],[0]⟩⟩,[(18570,.height 7),(6669,.vote 3 4),(74760,.vote 4 5)],0x1000000136c6de50100000011592327010000000fa53f04810000000e870b32010000000c73c074010000000a6075b601000000084d2af8010000000b7ea98881000000084d2af801000000084d2af8010000000639e03a010000000639e03a010000000426957c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,1,1,3,3,19],⟨[],[0]⟩⟩,[(9876,.height 3),(40446,.height 6),(14010,.gap 3 5),(19109,.nested 4 5),(16559,.successor 5)],0x1000000233d078b810000001d9d4e35810000001d5d4514e1000000125ddb898100000011cbf3da4100000011cbee5c0100000008022e310100000018069011410000000d590255610000000d58fdc1810000000556d33a010000000d58f005e10000000556c83d810000000556c49401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,23],⟨[],[0]⟩⟩,[(52786,.height 6),(1968,.vote 4 5),(30164,.nested 4 5),(15082,.successor 5)],0x10000002afb0205010000002514c9cf0100000021b5d166010000001fe72222010000001c8829b90100000010dae160010000000ca42908010000001c178d99010000001511ac07810000000ca4290801000000086d70b001000000086d7f5601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,27],⟨[],[0]⟩⟩,[(48367,.height 6),(6695,.successor 2),(27531,.gap 3 5),(5356,.nested 4 5),(12051,.successor 5)],0x100000022320b28010000001d89cc50010000001a76213f01000000113b200c010000000e2774fb0100000015d23e20010000000a3658760100000019dba4e8010000000dac1e460100000011d6b17c81000000081e04a8010000000627562201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,3,31],⟨[],[0]⟩⟩,[(42836,.height 6),(57164,.vote 4 5)],0x1000000264c61e0010000002182d5a4010000001cb94968010000001cb949680100000017efbd2c01000000132630f0010000000e5ca4b401000000132630f0010000000e5ca4b4010000000e5ca4b4010000000993187801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,5,0],⟨[],[0]⟩⟩,[(37494,.height 6),(24304,.vote 5 6),(809,.nested 2 3),(910,.successor 3),(13752,.both 4 5),(22731,.nested 5 6)],0x10000001e8c9d904100000019d923f6c100000014e6004ec100000014e605cd01000000107fad7ca10000000d32f45e4100000009e635a5810000000affd3a7c1000000083fd90841000000034cbee2010000001159a208410000000e4c87dfc10000000affc3a8c10000000affc92701000000083fd047a100000004f3172941000000034cb7e18100000004f3205101000000034cbb8b01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,5,0],⟨[0],[]⟩⟩,[(19984,.height 5),(27848,.vote 1 2),(31806,.vote 4 5),(431,.nested 1 2),(485,.successor 2),(7330,.both 3 4),(12116,.nested 4 5)],0x10000000ef304dec10000000b237e75610000000b237a2fa100000008cb292e210000000708ebcda10000000546acc74100000005dcc7e0c1000000046594971100000001c235e801000000098a851b8100000007ea2d3ec100000005dcdcbd6100000005dcd877a10000000465a26a2100000002a36509a100000001c240f74100000002a361602100000001c240f741000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,5,1],⟨[],[0]⟩⟩,[(31075,.height 6),(19726,.vote 2 3),(17538,.vote 5 6),(670,.nested 2 3),(754,.successor 3),(11398,.both 4 5),(18840,.nested 5 6)],0x10000001a16f19d41000000173effdac1000000115213ff2100000011520b73a10000000dac91bd610000000af072b1e1000000083451edc1000000091db4020100000006d648deb100000002bc17a2010000000c4ea152c1000000091dcd1921000000091dc48da100000006d656a861000000041a379ce100000002bc22a9c1000000041a3049e100000002bc22a9c1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,5,3],⟨[],[0]⟩⟩,[(14284,.height 6),(51529,.vote 2 3),(18814,.vote 5 6),(363,.successor 3),(9886,.both 5 6),(5125,.slope 4 5)],0x100000009fbe902f1000000086da08ff1000000052784e5f10000000441c86cd1000000036fb1aef10000000494e5aa41000000036fb3124100000003d8c6c51100000002dd1c2a7100000001253bb0c100000001b7d0706100000000929b11c100000001b7d0706100000001253bb0c10000000125413e01000000000000000,0x880000,5⟩,
  ⟨⟨[0,1,1,3,5,5],⟨[],[0]⟩⟩,[(13272,.height 4),(23890,.height 6),(36237,.vote 2 3),(5364,.vote 5 6),(10618,.nested 2 3),(10618,.nested 5 6)],0x10000001809cf5dc1000000142e8ae3410000000e3fa7704100000015aa4baf410000000e3facee810000000850cb50410000000850cef9c10000000d5977d381000000076a93280100000002f76e10010000000d5982d001000000076a9c4fc100000002f7756301000000076a9a7b0100000002f76e1001000000000000000,0x100,4⟩,
  ⟨⟨[0,1,1,3,5,7],⟨[],[0]⟩⟩,[(4412,.height 4),(14028,.height 5),(9220,.height 6),(52019,.vote 2 3),(6291,.vote 5 6),(9220,.nested 2 3),(4808,.slope 4 5)],0x100000011c6505f010000000ef0e6ce0100000009ada558010000000e12ddfc0100000008a5dc0c01000000062eb7c801000000062eb7c80100000009c9f852010000000526ee7c01000000020f929801000000037eed9001000000020f929801000000020f929801000000000000000,0xc00,5⟩,
  ⟨⟨[0,1,1,3,5,11],⟨[],[0]⟩⟩,[(4785,.height 5),(8816,.height 6),(65573,.vote 2 3),(20827,.vote 5 6)],0x10000000c137322010000000a8e526f01000000078411090100000006fb2aa60100000005fef056010000000687d6b9010000000502b6060100000003f0e9400100000002f4aef00100000001f874a001000000019ab329010000000111ccc601000000000000000,0xe0408200000,6⟩,
  ⟨⟨[0,1,1,3,5,15],⟨[],[0]⟩⟩,[(12815,.height 5),(12815,.height 6),(58449,.vote 2 3),(3106,.vote 5 6),(12815,.nested 2 3)],0x10000001210a2dc410000000f8f041981000000099521f401000000101a9a815100000009e521720100000007ae7eda0100000007ae7eda01000000094f291c81000000044beb970100000002dd47ba0100000002dd47ba01000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,5,21],⟨[],[0]⟩⟩,[(7252,.height 4),(49307,.height 6),(20544,.vote 4 5),(1197,.nested 2 3),(1346,.successor 3),(20354,.both 4 5)],0x100000028eb5b900100000022c8433ec10000001c4704e4e10000001f87c3af4100000019067ddec10000000f448ef5a10000000c03f902410000001b48790aa100000015e84004910000000b055e820100000009c1dc0b2100000006813b1b41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,5,23],⟨[],[0]⟩⟩,[(7040,.height 4),(50260,.height 6),(20701,.vote 4 5),(780,.successor 3),(21220,.both 4 5)],0x10000002994218281000000234314aa810000001cf20567c10000001fede2cb81000000199cd5f3810000000f9d696d410000000c483ece810000001ef998d7e1000000165fbe8d210000000b3be6780100000006aa4b9281000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,1,1,3,5,31],⟨[],[0]⟩⟩,[(42836,.height 6),(57164,.vote 2 3)],0x1000000264c61e0010000002182d5a40100000017efbd2c0100000017efbd2c01000000132630f001000000132630f0010000000e5ca4b401000000132630f0010000000e5ca4b4010000000993187801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,0],⟨[],[0]⟩⟩,[(47097,.height 6),(8158,.gap 4 5),(44745,.nested 5 6)],0x100000023717490c10000001cedf54b01000000166a760541000000166a7605410000000fe6f6bf810000001154de03410000000bbac5b78100000002dff8340100000000869520010000002113d580c10000001ad3a0cb0100000014936c154100000014936c15410000000e53375f8100000010046933410000000aad9b778100000001d2cdf401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,0],⟨[0],[]⟩⟩,[(17849,.height 5),(35156,.vote 1 2),(29390,.vote 4 5),(243,.successor 2),(6603,.both 3 4),(10760,.nested 4 5)],0x10000000d5c3a6ce10000000a090c30110000000a150e735100000007ec274b3100000006569c16f100000004c0ed03e100000003f60a7dd10000000195a2c601000000087f8a49e10000000705af54e1000000054823de11000000055426215100000003f6105c3100000002608527f10000000195a777e1000000019598d1e1000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,1],⟨[],[0]⟩⟩,[(37683,.height 6),(25911,.vote 5 6),(13610,.wait 4 5 4),(22797,.nested 5 6)],0x10000001d849a534100000019f18a58010000001512b5af010000001557a1f4c100000010a2fb18c10000000d4f280e4100000009fb5d9581000000085180eae10000000353c8a4010000000e4c4c1a010000000b175bc3010000000b5c4808c10000000851857ec100000004fdb274410000000353cc4d810000000353d1b181000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,3],⟨[],[0]⟩⟩,[(9681,.height 6),(53333,.vote 2 3),(34221,.vote 5 6),(1702,.nested 5 6),(1064,.slope 4 5)],0x1000000084c7ed9810000000737851681000000050d91908100000004f538a78100000003ec6b590100000004d0afa08100000003cdfa6101000000024253c20100000001c88fe201000000005b47eb81000000001e69a501000000005b47eb81000000003cda9d01000000003ce1f001000000000000000,0xc11c0c10000000,7⟩,
  ⟨⟨[0,1,1,3,7,5],⟨[],[0]⟩⟩,[(5252,.height 4),(21869,.height 6),(44809,.vote 2 3),(4385,.vote 5 6),(7067,.nested 2 3),(11842,.nested 5 6),(4775,.slope 4 5)],0x100000011deb09b010000000f094c88410000000a615eb6710000000ecf5bc4c10000000945e5e5410000000656943fc1000000065697e941000000059a5fb501000000023dbfe2010000000845716e01000000040e354001000000023dc73501000000023dbfe201000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,7],⟨[],[0]⟩⟩,[(16782,.height 6),(57527,.vote 2 3),(5037,.vote 5 6),(3873,.nested 2 3),(10327,.nested 5 6),(6454,.slope 4 5)],0x10000000ac8d81f81000000090468c241000000050cbb54c100000006ff5d7a41000000045412fe01000000045411294100000004540f5481000000039b52d98100000001715baa0100000000b8b17e81000000017158008100000001714d0401000000000000000,0x8000,5⟩,
  ⟨⟨[0,1,1,3,7,11,0],⟨[],[0]⟩⟩,[(45139,.height 7),(12059,.gap 5 6),(42802,.nested 6 7)],0x1000000248d3f52810000001e4faa9c01000000181215e5810000001cb3cb2801000000167636718100000011d4812f010000001038a1bb010000000f336f46810000000a4edd5101000000055957c20100000003bd784e010000000085b9660100000021f0a054810000001bf5e8510100000015fb304d810000001a9ce5900100000014a22d8c810000001000784a010000000ea77589010000000de51fc78100000009436a8501000000040b08430100000002b2058201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,0],⟨[0],[]⟩⟩,[(22185,.height 6),(15908,.vote 4 5),(39413,.vote 5 6),(309,.successor 2),(309,.successor 3),(8414,.both 4 5),(13462,.nested 5 6)],0x1000000136052b5c100000010929408c1000000105d88eec10000000da5e75ba10000000e9f81f1c10000000bb2d2204100000007cc816fe100000005d965ebc1000000067fcbec8100000004dfdda7f100000001f32252010000000c72d160410000000a9a3844c100000008c60ac0c10000000890ffa6c100000006d2ef3ca100000007cc89d2c100000005d96b2a4100000002ecaba2e100000001f32147c100000002ecb69f6100000001f3289ac1000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,1],⟨[],[0]⟩⟩,[(34808,.height 7),(32024,.gap 5 6),(33168,.nested 6 7)],0x10000001a4f88e0010000001758e7e4010000001287ce10010000001287ce10010000000db6b43c01000000114aeb04010000000c79d13001000000041480940100000002d79d88010000000ba73ef00100000007e41c7001000000005dd7700100000015b29e6c01000000111070500100000011107050010000000c6e423401000000100278fc010000000b604ae0010000000329e5fc01000000021beea8010000000abca4580100000007286d9001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,3],⟨[],[0]⟩⟩,[(36025,.height 7),(27448,.vote 6 7),(502,.successor 3),(502,.successor 4),(13663,.both 5 6),(21860,.nested 6 7)],0x10000001fed32cc410000001bf4e0934100000018cd084ea1000000173e239ba1000000140d4433d1000000140d4915d10000000fd499b7710000000caa082f31000000097f8a14610000000a8dc4a44100000007ea560371000000032a871e010000000db82f65a10000000a8daed9d10000000a8db3bbd100000007ea47ec7100000004bfb66431000000032a7bd86100000004bfcc5d31000000032a8a7e61000000000000000,0x10,3⟩,
  ⟨⟨[0,1,1,3,7,11,5],⟨[],[0]⟩⟩,[(8178,.height 5),(8178,.height 6),(8178,.height 7),(35674,.vote 2 3),(19700,.vote 5 6),(11914,.vote 6 7),(8178,.nested 2 3)],0x10000001629e16d8100000013a67369010000000db59dea0100000011d2807d010000000ccba474010000000be1aafe010000000af7b18801000000074fcbb001000000057bd8c4010000000491df4e010000000491df4e0100000001d3f2ec010000000a82b4cd010000000665d23a01000000057bd8c40100000002bdec620100000001d3f2ec0100000001d3f2ec01000000000000000,0x10000,4⟩,
  ⟨⟨[0,1,1,3,7,11,7],⟨[],[0]⟩⟩,[(5699,.height 5),(10792,.height 7),(50244,.vote 2 3),(16992,.vote 5 6),(10573,.vote 6 7),(202,.successor 4),(5497,.both 6 7)],0x100000010442ae7310000000e6c5b36310000000abcbbd4310000000ab12cd83100000008eab3d8810000000976a3082100000007a49ad52100000005186713e100000003d24da1e1000000045e3b69f1000000032f402741000000014619e0a1000000047559465100000003d24d334100000001e9266251000000014619e0a10000000146197201000000000000000,0x1000000,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,0],⟨[],[0]⟩⟩,[(33208,.height 8),(27785,.gap 5 7),(7178,.nested 6 7),(31829,.nested 7 8)],0x10000001cec394321000000185279f76100000013b8baaba100000013b8baaba10000000f1efb5fe100000012dc78de010000000e0b3f4d0100000005eb7cc86100000004a00437210000000d16f3a0c1000000094a91930100000001b1cd77810000000f519971810000000b0a5e6a41000000029f397f010000000a1612be0100000006d3af3a01000000004ee832010000001b3a3c302100000016c7f0fd610000001255a5caa10000001255a5caa10000000de35a97e100000011a0d816010000000cf7129e0100000004fec4326100000003dabfba210000000c02c6f1c1000000085dd8fd010000000113fd13810000000e545504810000000a38b10c010000000201691b010000000950ce41010000000635ded601000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,1,1,3,7,11,11,0],⟨[0],[]⟩⟩,[(23557,.height 7),(14777,.vote 4 5),(3876,.vote 5 6),(19352,.vote 5 7),(3194,.vote 6 7),(493,.wait 2 3 2),(7333,.both 4 5),(11733,.nested 5 6),(15684,.nested 6 7)],0x10000001779ad36b1000000146dea6701000000144f0f5441000000115a6edc51000000137b80f0810000001041a558310000000b337fa0310000000972b242010000000a36982071000000087422043100000004ef3de4810000000d328aa9e10000000a8ed5316100000005477219a100000005dd90e4a100000004662b1ca100000001c27f260100000010dcc615510000000ead3178b10000000c82ae3c010000000c63d329410000000a507244510000000c718458810000000a18e8533100000005ec022e31000000050c74630100000005dd7aeba1000000046618cd2100000001c27080010000000709cda4e1000000054757bf6100000001c273cda100000002a3ac22d100000001c2702421000000000000000,0x400,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,1],⟨[],[0]⟩⟩,[(33217,.height 8),(27756,.gap 5 7),(7153,.nested 6 7),(31874,.nested 7 8)],0x10000001b293f6ee10000001856e1e56100000013bc8e48e100000013bc8e48e10000000f223aac6100000012e16f02410000000e0f7fdce100000005ed93736100000004a08463a10000000d1d063181000000094f58b80100000001b3fdc5010000000f45b1f5410000000b00e8d8610000000299510b810000000a0e6f2d0100000006cde7bc01000000004cd8da0100000016d6a5a3610000001262be73e10000001262be73e10000000deed7446100000011ae0b9a410000000d0288e1e1000000050708e56100000003e06642a10000000c100f36810000000868ce2a01000000011a4c11010000000e4d5f66c10000000a3374b70100000001ff9f5781000000094e510c010000000634360801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,11,3],⟨[],[0]⟩⟩,[(22100,.height 8),(11515,.vote 5 6),(6252,.vote 7 8),(17067,.both 5 6),(22693,.nested 6 7),(20374,.nested 7 8)],0x100000012e78f1de1000000106f45e1e10000000ed19382a10000000dae1fb1a10000000beb740c1100000010c8aa05e10000000d1c56c1a1000000058fa66731000000053421816100000008c3537071000000067e2a07e10000000164487f010000000e3a3f81610000000add4d48a10000000393da1f6100000006d3ab02f100000004dde2a5e10000000062c334010000000ce3c37ea10000000a2f05a2110000000f0c3b9be10000000b9149f1a10000000435fb3131000000040bd7e5610000000769a83a710000000555e06be1000000009ec217010000000ce0944b6100000009b503aca100000002ce53b76100000005dcc300f100000004185c3de1000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,5],⟨[],[0]⟩⟩,[(10335,.height 5),(6149,.height 6),(13683,.height 7),(10335,.height 8),(23718,.vote 5 6),(15811,.vote 6 7),(16621,.vote 7 8),(3348,.nested 6 7)],0x100000027c52dd601000000233e6854010000001eb7a2d2010000001eb7a2d2010000001a30dd50010000001bb856990100000017199eb8010000001123524c010000000ddc2ef6010000000ea15d7a010000000b8cde020100000006ee1ece010000000f03c177010000000b8cb9630100000005c65cb1810000000815ce9b0100000005c66f0101000000024f5f9a01000000132ac4d0010000000fcbaf1b010000000ddc205001000000090d83b10100000006ee10280100000005c66f0101000000024f5f9a0100000006ee018201000000024f50f401000000024f5f9a01000000000000000,0x32,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,7],⟨[],[0]⟩⟩,[(10363,.height 5),(18654,.height 7),(10363,.height 8),(22218,.vote 5 6),(16241,.vote 6 7),(13870,.vote 7 8),(8291,.nested 6 7)],0x100000026b35f3b41000000224cb37f410000001de607c3410000001de607c341000000197f5c07410000001bcbd08f410000001729d78d0100000010e8c71d410000000de5e588810000000eab8322010000000b94e0ca0100000006f2ed46010000000f0e7862810000000b94fc414100000005ca7e20a1000000081b6a270100000005ca7065010000000250f9c2010000000f49baac410000000de5f0850100000008cd5cf64100000006f2f8428100000005ca7065010000000250f9c20100000006f3033f01000000025104be810000000250f9c201000000000000000,0x18,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,11],⟨[],[0]⟩⟩,[(13116,.height 5),(5545,.height 6),(28455,.height 8),(1540,.vote 5 6),(5817,.vote 6 7),(3247,.vote 7 8),(20884,.wait 3 4 3),(6057,.nested 6 7),(15339,.nested 7 8)],0x10000002466e0a8410000001f5aec51c10000001b25a62501000000160a911201000000131c102a0100000022711f4881000000164cb300810000000d3f0e5a010000000eb656210100000017f70d11610000000dbcad2a4100000007dfa89b2100000017c3c63ca10000000d73608441000000075446d7e10000000fba9b9b81000000075442440100000002ee80e80100000018bd7cef010000000e6d147781000000084df80c010000000fbaac164100000007544fffa100000002ee8be4810000001012bfb1c100000007965dc9e100000002ee8491810000000980d66f0100000002ee80e801000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,15],⟨[],[0]⟩⟩,[(10757,.height 5),(19362,.height 7),(10757,.height 8),(23034,.vote 5 6),(16553,.vote 6 7),(10933,.vote 7 8),(8605,.nested 6 7)],0x100000028649a36c100000023d32172c10000001f41a8aec10000001f41a8aec10000001ab02feac10000001cda2370c1000000180b1e7301000000118d3e62c10000000e6d1477810000000f3a4bde010000000c059a360100000007368fba010000000fa0c11d810000000c057ebec10000000602bf5f61000000086a5259010000000602cd1b010000000267853e010000000e6d097b01000000073684bd810000000602cd1b010000000267853e01000000073679c10100000002677a41810000000267853e01000000000000000,0x1a,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,23],⟨[],[0]⟩⟩,[(13268,.height 7),(7371,.height 8),(28995,.vote 5 6),(25538,.vote 6 7),(18932,.vote 7 8),(5897,.nested 6 7)],0x1000000178f6308c10000001540e67bc100000012f269eec100000012f269eec100000010a3ed61c1000000114ca44cc10000000ed3fa05010000000c06f447c100000009e2a57581000000069716880100000005c433b70100000004f150e601000000083ce7268100000006971fafc1000000041e72a8e1000000034b8b44010000000278a8730100000001a5c5a2010000000642c090c100000004f1548f8100000001a5c5a20100000001a5c94b81000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,31],⟨[],[0]⟩⟩,[(13662,.height 7),(7590,.height 8),(29087,.vote 5 6),(27047,.vote 6 7),(16542,.vote 7 8),(6072,.nested 6 7)],0x1000000184289760100000015e2832a0100000013827cde0100000013827cde01000000112276920100000011d02f3a010000000f44bac4010000000c6269fa010000000a2dd1d80100000006c936900100000005f00fbe010000000516e8ec01000000087b84340100000006c9369001000000043dc21a0100000003649b4801000000028b74760100000001b24da4010000000516e8ec0100000001b24da40100000001b24da401000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,1,1,3,7,11,11,43],⟨[],[0]⟩⟩,[(21986,.height 7),(31473,.height 8),(15197,.vote 5 6),(1376,.wait 3 4 3),(20480,.both 5 6),(9488,.successor 6)],0x1000000305caf01010000002a66e6ec01000000247f43e9010000002401ed74010000001e5ae32b010000002194991b010000001b073ac1010000001287c2260100000010617a2d010000001b070b5281000000161d12ab010000000c490d0e81000000161d287a010000001133223f01000000075f0f99010000001061523d010000000c48ffdf8100000004e9fde60100000010616836010000000c49122f0100000004ea0c8c01000000075effe80100000004ea020001000000000000000,0x8,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,47],⟨[],[0]⟩⟩,[(19417,.height 7),(34075,.height 8),(13939,.vote 5 6),(20493,.both 5 6),(9493,.successor 6),(2583,.slope 7 8)],0x1000000306d72b3510000002a7307975100000024789c7b5100000024789c7b510000001ea9495ee100000021352db6210000001b0b56ff31000000125e4327c10000000fe8d811510000001bf80322410000001567ec66310000000b924d9c0100000015ca4a93610000001135b37861000000076025442100000010df9c75510000000c4affc0e100000004eacafa010000000c4b12106100000004ead9a00100000004eace6d21000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,63],⟨[],[0]⟩⟩,[(15737,.height 7),(24590,.height 8),(55246,.vote 5 6),(4426,.slope 7 8)],0x1000000240e3421010000001f8c705c010000001b0aac97010000001c8b396a01000000180975a5010000001688e17f0100000013278cd68100000012b49bca010000000e32d8050100000011f902e3010000000e32d805010000000a07d6f1810000000d856148010000000b447bbc0100000006c2b0a401000000090396300100000006c2b0a4010000000481cb18010000000481bc7201000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,11,75],⟨[],[0]⟩⟩,[(30726,.height 5),(17687,.height 6),(35941,.height 8),(10431,.nested 6 7),(5216,.successor 7)],0x1000000498f5dabd10000004021fa85d100000036e6558bc100000036511b08010000002ce3b7e2010000002eee0153c100000025c5cf7f210000001c02ee0e8100000016e475b5c10000001dc2a0a70100000016e47b34010000000a4d34830100000025c5c482a10000001ee7980ac1000000112b4cd6a100000016e46eff01000000112b516a8100000006de193e0100000016e47f79c1000000112b5f262100000006de243a810000000a4d3bd60100000006de27e401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,79],⟨[],[0]⟩⟩,[(30956,.height 5),(19068,.height 6),(35711,.height 8),(9511,.nested 6 7),(4755,.successor 7)],0x10000004a8520b5d100000040f03ad0d10000003788ad9ac10000003700a38e010000002d6bbda9010000002f47e394c1000000260e26c8a10000001c638e6281000000171062d3c10000001e71b66e0100000017105259010000000a60eae60100000028a68f48e10000001f22fd1ec1000000114c584fa100000018379b9c01000000114c4a940100000006eb510801000000114c584fa100000006eb5c048100000006eb510801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,95],⟨[],[0]⟩⟩,[(24841,.height 6),(51935,.height 8),(15483,.nested 6 7),(7741,.successor 7)],0x100000044e506bc410000003c5072844100000033bbde4c4100000037600fa7c10000002ecb7b6fc10000002c7381138100000027831e37010000002835b2c48100000020ed558bc100000018b1eaa50100000013c187c8810000000ed124ec0100000027833f2c8100000020ed66a2c100000018b20e59a100000013c19a18010000000ed133920100000009e0cd0c0100000009e0d80881000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,107],⟨[],[0]⟩⟩,[(50000,.height 5),(50000,.height 8)],0x100000053d1ac100100000048a4a630010000003d77a050010000003d77a05001000000324a9a700100000037e11d60010000002cb41780010000001bf08eb001000000165a0bc001000000306dc420010000002540be400100000010c388d001000000306dc420010000002540be400100000010c388d0010000002540be40010000001bf08eb0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,111],⟨[],[0]⟩⟩,[(50000,.height 5),(50000,.height 8)],0x100000053d1ac100100000048a4a630010000003d77a050010000003d77a05001000000324a9a700100000037e11d60010000002cb41780010000001bf08eb001000000165a0bc001000000312c8040010000002540be400100000010c388d001000000312c8040010000002540be400100000010c388d001000000271d9490010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,11,127],⟨[],[0]⟩⟩,[(91408,.height 8),(8592,.gap 5 7)],0x10000005bf0d5b00100000051b9a1800100000047bfe1bc0100000046e8ca42010000003cb19612010000003e18128801000000331404f0010000002fb7a70801000000267644880100000033b7e6100100000028dcd0c0010000001cb9f9300100000036995b20010000002b435cf8010000001ea59c90010000002bbe45d00100000020913ff001000000146e686001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,15],⟨[],[0]⟩⟩,[(8864,.height 7),(54276,.vote 2 3),(17884,.vote 5 6),(13777,.vote 6 7),(1816,.both 5 6),(3383,.both 6 7)],0x100000009ac4283c100000008aea8a3c100000006b374e3c100000006b374e3c100000005b9ac9f410000000623c53fe100000005262b5fe100000003b6d5a84100000002ff3c832100000002eb170d4100000002254101710000000147da6d61000000014e9c17c1000000006f87a861000000006f8cc701000000000000000,0x802800020000000,5⟩,
  ⟨⟨[0,1,1,3,7,11,23,0],⟨[],[0]⟩⟩,[(45130,.height 8),(12167,.gap 6 7),(42703,.nested 7 8)],0x10000002adb2dd381000000249e904e410000001e61f2c9010000001e61f2c90100000018255543c10000001c8907bcf10000001683cb9dc100000011e8b7be810000001045217fa1000000140ceec3010000000f2c6b02c10000000a4be74281000000056f7cb40100000003cdf30e01000000008adfc20100000027df5f288100000021e83184410000001bf103e0010000001bf103e00100000015f9d63bc10000001a94ea1b01000000149dbc76c10000001002a897810000000ea68ed281000000126c4f7d010000000dd13b9dc1000000093627be8100000004144d4f0100000002b8338a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,23,0],⟨[0],[]⟩⟩,[(24841,.height 7),(51096,.vote 5 6),(76,.gap 5 6),(23988,.nested 6 7)],0x10000001bba5e9e010000001848165c01000000184a43000100000014d7fabe0100000014d5ce1a010000001165b27c010000001167df20010000000df596de010000000df13d96010000000a8121f8010000000711065a01000000003bae5201000000003981ae010000000030cf1e010000001e2033bb010000001ac6530801000000176c725501000000176e9ef9010000001414be4601000000141291a20100000010badd930100000010bd0a37010000000d632984010000000d5ed03c010000000a071c2d0100000006af681e01000000000685ec010000000004594801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,23,1],⟨[],[0]⟩⟩,[(45091,.height 8),(12142,.gap 6 7),(42768,.nested 7 8)],0x10000002862731101000000248a4944010000001e4e525f010000001e4e525f0100000018125b7a010000001c80234781000000167482a70100000011d664950100000010388bc20100000014073d3e010000000f26a903010000000a4614c801000000055e76cb0100000003c09df8010000000084ec520100000021f1abaa010000001bf82aee010000001bf82aee0100000015feaa32010000001a9cc8440100000014a347880100000010052976010000000ea9c6cc0100000012787848010000000dda5a3601000000093c3c2401000000041227fe0100000002b6c55401000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,1,1,3,7,11,23,3],⟨[],[0]⟩⟩,[(27825,.height 8),(46789,.vote 6 7),(104,.gap 6 7),(25282,.nested 7 8)],0x100000020875548210000001d6b40e5210000001b3bfbe18100000019d54c2681000000176e0c7d0100000016ac4a21e1000000139d23608100000013a01d18810000000fcf33fc010000000fc9408c010000000bfb512781000000082d61c30100000000a0639201000000009d69da01000000009182fa0100000018ad2e7c81000000152800950100000014aeffb6e1000000119fd8f58100000011a2d2ad810000000e1aab0e010000000e14b79e010000000a8f89b681000000070a5bcf010000000008ed28010000000005f37001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,23,5],⟨[],[0]⟩⟩,[(18711,.height 6),(33680,.height 8),(32640,.vote 7 8),(14969,.nested 7 8)],0x10000003159bf80810000002b7ed45b8100000025a3e761c10000002708c7db0100000020c2cba7410000001ef2db09a10000001a7cd280c10000001a7ccf738100000014e94725e1000000141327c78100000010baa126410000000c8bf867810000000df0d70c010000000a74a14901000000042ea6ea01000000164e2ea401000000121f85e5410000000df0ddc2c10000000df0dc8a410000000a74a5dce10000000645ffdd41000000042eaa93810000000645fa5f01000000042ea6ea01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,23,7],⟨[],[0]⟩⟩,[(28200,.height 8),(46155,.vote 6 7),(81,.both 6 7),(25564,.nested 7 8)],0x10000001e58e053a10000001b32115ba1000000180b4263a10000001a321ee5a100000017c22902a100000014e49f067100000013e4ac907100000013e780a3e10000001009d896e10000000e96a9e0d10000000c290540d1000000084dda11a100000000a29731d100000000a0c8bf410000000096d548010000001566d3e2a100000011d4c2147100000011d79627e10000000e4558bee10000000aaff00cd100000007202f81a100000000071f63d10000000004f9bba1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,23,11],⟨[],[0]⟩⟩,[(8355,.height 6),(21248,.height 8),(24916,.vote 6 7),(37127,.vote 7 8),(8355,.wait 7 8 8)],0x10000001d89146c610000001a3a21936100000016eb2eba6100000017c3cc97c10000001474d9bec100000013b2a7dd01000000113c52e16100000011fe84c3210000000ec5fde5c10000000ce7ea33c10000000a7195382100000007fb403c8100000008715179710000000627d47511000000030e96454100000007784ec801000000068944ef01000000059a3b160100000003bc27640100000002cd1d8b0100000001de13b20100000001de13b201000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,23,15],⟨[],[0]⟩⟩,[(7891,.height 6),(7891,.height 7),(7891,.height 8),(50429,.vote 2 3),(6111,.vote 6 7),(19787,.vote 7 8)],0x1000000160c1541010000001366cb060100000010c180cb01000000117c811b810000000ed736e0810000000df604bb010000000bda817f010000000c8957cc0100000009d7e38d8100000008d1a21a01000000070e1b4801000000054a947601000000062c57df010000000468d10d0100000001c386d201000000062c57df01000000054a94760100000002a54a3b0100000001c386d20100000001c386d201000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,7,11,23,23],⟨[],[0]⟩⟩,[(11825,.height 6),(21285,.height 8),(15020,.vote 2 3),(26080,.vote 4 5),(16330,.vote 7 8),(9460,.nested 7 8)],0x10000001eec97f3010000001b394f11010000001786062f0100000018d857120100000015250e3001000000133a7f4d41000000101f746b0100000010bd55e6010000000d3728de010000000c6c2b89010000000a0b338a0100000007ede5520100000008cf709401000000069b946f0100000002a4a1c60100000008cf709401000000069b946f0100000002a4a1c60100000003f6f2a90100000002a4a1c601000000000000000,0x4000,4⟩,
  ⟨⟨[0,1,1,3,7,11,23,31],⟨[],[0]⟩⟩,[(8057,.height 6),(8067,.height 7),(8062,.height 8),(69861,.vote 2 3),(5947,.vote 7 8),(5,.slope 6 7)],0x10000001686644a0100000013d26cbc0100000010aad8030100000010d13702810000000e1d3f74810000000dbd51f5c10000000b69666b010000000b552b95c1000000090232f68100000009028e840100000007353ed0010000000567ef1c01000000064e96f601000000048147420100000001cd4fb4010000000480ebb48100000001cd4fb40100000001cd4fb401000000000000000,0x80000,5⟩,
  ⟨⟨[0,1,1,3,7,11,23,43],⟨[],[0]⟩⟩,[(6355,.height 7),(6355,.height 8),(66559,.vote 2 3),(20731,.vote 5 6)],0x10000000cc8b962010000000b5d1690010000000885d0ec010000000885d0ec01000000071a2e1a0100000007cfff830100000006645cb10100000005ae8b480100000004bc1ebc0100000005ae8b480100000004bc1ebc01000000038d170d0100000002d745a4010000000221743b01000000016ba2d20100000002d745a4010000000221743b01000000016ba2d201000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,7,11,23,47],⟨[],[0]⟩⟩,[(7539,.height 7),(7539,.height 8),(65296,.vote 2 3),(19625,.vote 5 6)],0x10000000f2a7722010000000d7b1490010000000a1c4f6c010000000a1c4f6c01000000086cecda0100000009449e230100000007953b910100000006bd8a4801000000059df33c01000000074d55ce01000000059df33c010000000436766d01000000035ec52401000000028713db0100000001af629201000000028713db0100000001af629201000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,7,11,23,63],⟨[],[0]⟩⟩,[(8011,.height 7),(8011,.height 8),(83979,.vote 2 3)],0x1000000101d89b2010000000e532510010000000abe5bcc010000000abe5bcc0100000008f3f72a0100000009b86b6f6100000007e0edfc01000000072992880100000005f7fa1c01000000080ec4d90100000006446037010000000479fb95010000000394c9440100000002af96f30100000001ca64a20100000001ca64a201000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,7,11,23,87],⟨[],[0]⟩⟩,[(45902,.height 8),(53994,.vote 6 7),(104,.gap 6 7)],0x10000003340c404010000002e1f7fba0100000028fe3b7001000000290135280100000023dff0de0100000023dcf726010000001ebeac94010000001ec1a64c0100000019a0620201000000199a6e9201000000147c2400010000000f5dd96e010000000a51692c010000000a4e6f74010000000a428894010000000008ed28010000000005f37001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,23,95],⟨[],[0]⟩⟩,[(46370,.height 8),(53524,.vote 6 7),(106,.gap 6 7)],0x100000033c66ec4010000002e97c6be0100000029691eb801000000296c271601000000243d7f1001000000243a76b2010000001f0ed70a010000001f11df680100000019e337620100000019dd26a60100000014b186fe010000000f85e756010000000f9b21e8010000000a697184010000000a5d500c01000000000610bc01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,1,1,3,7,11,23,127],⟨[],[0]⟩⟩,[(70616,.height 8),(29384,.vote 6 7)],0x10000004b5674c38100000043721dbb810000003b2f3308010000003c2b677c01000000344710740100000031d08d52010000002abe6200010000002e0710d801000000247e6264010000002775b328010000001f915c200100000017ad0518010000001f915c200100000017ad0518010000000fc8ae1001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,31,0],⟨[],[0]⟩⟩,[(47886,.height 8),(5951,.wait 6 7 6),(46163,.nested 7 8)],0x100000030d3e0edd10000002a2faa6991000000238ea593c10000002386a95fb10000001ce272db710000001d0a5fdfc1000000165630f36100000016364023210000000fa2020701000000184a679f0100000012507387c10000000c567f70810000000239a42e4100000000629742010000002eb5a102d10000002842b61f9100000021d2fceac100000021cb00b6b10000001b5815d3710000001b8002d7c100000014fd1f8c6100000014dd2ebc210000000e7a3c41010000001722a1d9010000001159f962c10000000b9150ec81000000017475aa41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,31,0],⟨[0],[]⟩⟩,[(47886,.height 7),(5951,.wait 5 6 5),(46163,.nested 6 7)],0x10000002a2faa6991000000238ea593c10000002386a95fb10000001ce272db710000001d0a5fdfc1000000165630f36100000016364023210000000fa2020701000000184a679f0100000012507387c10000000c567f70810000000239a42e4100000000629742010000002eb5a102d10000002842b61f9100000021d2fceac100000021cb00b6b10000001b5815d3710000001b8002d7c100000014fd1f8c6100000014dd2ebc210000000e7a3c41010000001722a1d9010000001159f962c10000000b9150ec81000000017475aa41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,31,1],⟨[],[0]⟩⟩,[(47420,.height 8),(7695,.wait 6 7 6),(44885,.nested 7 8)],0x10000002e86fbd5a10000002a7b54456100000023f1b83d4100000023e764f6310000001d59a79e710000001d8d4801c100000016eae41be100000016c196ffa10000001048803601000000175763b50100000011a5ce3a410000000bf438bf810000000303b86a4100000000910dca0100000027a60f53610000002164fa3041000000215aa6e9310000001b157076710000001b4910d9c100000014ef33d8e100000014c5e6bca10000000e9556d80100000015a43a5701000000103b2bc1410000000ad21d2b8100000001e19cd641000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,31,3],⟨[],[0]⟩⟩,[(47287,.height 8),(7760,.wait 6 7 6),(44952,.nested 7 8)],0x10000002c9a1b7501000000275137200100000023ce9e6f01000000214129b0010000001d39caed010000001d6ddaf40100000016ce9dd70100000016a4f76b01000000102f60ba01000000173733f601000000118acdff010000000bde68080100000002f0e6800100000000859c1a0100000021755ffa010000001b235a85010000001b576a8c0100000014fafb7c0100000014d15510010000000e9e8c6c0100000015a65fa801000000103cc7be010000000ad32fd40100000001e5ae4c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,31,5],⟨[],[0]⟩⟩,[(48052,.height 8),(8475,.wait 6 7 6),(43473,.nested 7 8)],0x10000002d81f66db100000028232f11b100000022231e17d100000024ed4793410000001e578ec6810000001c2287f49100000017e3f39cb100000017b676c37100000011377c63510000001525207f8100000011efc355410000000c4c83498100000003de8df091000000010603320100000020922000f10000001a7f68cd31000000148ecf3c6100000014615263210000000e65599c010000000f60bb58410000000a407ce58100000002126e5b41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,11,31,7],⟨[],[0]⟩⟩,[(47905,.height 8),(8573,.wait 6 7 6),(43522,.nested 7 8)],0x10000002ce33f86610000002788acd36100000022093296b10000002265756f010000001e422de5810000001c0d1bf37100000017d2d2a99100000017a4cf28d10000001129f30cb100000014fe931d0100000011d0921a810000000c33fac50100000003d833d2f100000000facc1a010000001a8cf26d51000000149afd3e61000000146cf9bda10000000e6f83ae810000000f5d93d9810000000a3e6291010000000218908ec1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,31,11],⟨[],[0]⟩⟩,[(4699,.height 6),(34655,.height 8),(31577,.vote 7 8),(9461,.wait 6 7 6),(19607,.nested 7 8)],0x1000000263517803100000021cf2a32310000001d6875e2410000001d6aa31ad10000001904b5ccd100000019a5715c41000000154d43b561000000149181a2f100000010d135a39100000010d13d1d010000000d743141c10000000a17256681000000086897ff71000000035d0db0010000000d742396410000000b361aa5610000000868936b9100000006ba140d01000000050b8f09c1000000035d0a0681000000035d0582c1000000000000000,0x80,3⟩,
  ⟨⟨[0,1,1,3,7,11,31,15],⟨[],[0]⟩⟩,[(29223,.height 8),(16911,.vote 2 3),(25040,.vote 7 8),(397,.successor 5),(10812,.both 6 7),(17617,.nested 7 8)],0x10000001c50f0fc01000000190cdd570100000015c8c9b20100000016492fd341000000131077e5410000001292d2b9b1000000106e14e0010000000f85dbc5610000000cf89e61a10000000be5d256410000000a60718d0100000007c85af301000000067c4ce6e1000000029819c40100000008a5c79401000000067c5df7a100000003e43123010000000298276b01000000029823c181000000000000000,0x2000,4⟩,
  ⟨⟨[0,1,1,3,7,11,31,23],⟨[],[0]⟩⟩,[(9509,.height 6),(17117,.height 8),(51344,.vote 2 3),(3840,.vote 6 7),(10582,.vote 7 8),(7608,.nested 7 8)],0x100000018de4a820100000015e483dc0100000012eabd360100000013afd7380100000010b61092010000000fc8e8a8010000000d650597010000000e759b15810000000b4569c58100000009fd6944010000000813b09d01000000066062a001000000055045fb0100000002201bfe010000000815471b8100000005f523ca8100000002202aa40100000002201bfe01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,31,31],⟨[],[0]⟩⟩,[(7105,.height 6),(12790,.height 8),(63571,.vote 2 3),(357,.vote 6 7),(10493,.vote 7 8),(5684,.nested 7 8)],0x10000001294f73401000000105bc3df010000000e1629e5a10000000e4f5115010000000c161dc0010000000b9585958100000009ba594c010000000a10c419810000000800387b810000000776f68b01000000060909c90100000004c3c4be0100000003f8732e8100000001969bcc010000000407b2fd8100000001968d260100000001968d2601000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,7,11,31,43],⟨[],[0]⟩⟩,[(2435,.height 7),(19585,.height 8),(17755,.vote 2 3),(51650,.vote 5 6),(8575,.slope 7 8)],0x10000001632e0e50100000013bce199010000000ee5507f010000000ee5507f010000000c6f5133010000000c6f51330100000009f951e7010000000783529b01000000050d534f01000000050d534f0100000003d253a901000000029754030100000003b0fef2010000000275ff4c0100000004ebfe980100000003b0fef2010000000275ff4c01000000000000000,0x8200000000,4⟩,
  ⟨⟨[0,1,1,3,7,11,31,47],⟨[],[0]⟩⟩,[(1578,.height 7),(18023,.height 8),(28434,.vote 2 3),(43742,.vote 5 6),(8222,.slope 7 8)],0x100000013807c2c01000000114fb229010000000cee1e23010000000cee1e23010000000abd5420010000000abd542001000000088c8a1d01000000065bc01a01000000042af617010000000543576f0100000003128d6c0100000001fa2c140100000003493a01010000000230d1560100000003492408010000000230c2b001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,11,31,63],⟨[],[0]⟩⟩,[(6685,.height 7),(6685,.height 8),(79829,.vote 2 3),(6800,.vote 7 8)],0x10000000e31eda5010000000cb368d70100000009b65f3b0100000009b65f3b010000000837da6d010000000837da6d0100000006b9559f0100000006b9559f01000000053ad0d101000000077898060100000005fa133801000000047b8e6a01000000023dc73501000000017e84ce01000000017e84ce01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,1,1,3,7,11,31,95],⟨[],[0]⟩⟩,[(45254,.height 8),(54687,.vote 6 7),(59,.wait 6 7 6)],0x1000000328cadf8a10000002d7df3c6a1000000286f3994a10000002870e9b5a100000023622f83a10000002360a7eb410000001e539dda410000001e552572a1000000194693c9410000001942e276010000001435d865010000000f28ce54010000000a24d70a810000000a1d7464010000000003b15341000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,31,127],⟨[],[0]⟩⟩,[(35455,.height 8),(64545,.vote 2 3)],0x1000000279fc1c20100000023a96195010000001bbca13b010000001bbca13b0100000017c6410e0100000017c6410e0100000013cfe0e10100000013cfe0e1010000000fd980b40100000013cfe0e1010000000fd980b4010000000be32087010000000be320870100000007ecc05a01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,43],⟨[],[0]⟩⟩,[(15081,.height 5),(48631,.height 7),(18281,.vote 5 6),(616,.successor 3),(616,.successor 4),(16775,.both 5 6)],0x1000000342a406a610000002d1d0f82610000002618ae766100000025aef026610000001ed6a573110000002277c2a1210000001b35b2912100000010527739b10000000cb1763e610000001d03df5eb100000016a901e8310000000adeb02a010000000ae31f24b100000007421e2961000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,47],⟨[],[0]⟩⟩,[(15309,.height 5),(48918,.height 7),(18664,.vote 5 6),(606,.successor 4),(16501,.both 5 6)],0x100000034aa6ae1210000002d7cde482100000026695366210000002646a672210000001f4d234f3100000022b89fd9610000001b9c69ba610000001089f731110000000cd9318c210000001fc7cfd61100000016e4dd4a210000000aef1c4401000000076194c421000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,11,63],⟨[],[0]⟩⟩,[(36842,.height 7),(63158,.vote 5 6)],0x1000000250e85ce0100000020f076f0010000001cd26812010000001cd268120100000018b459340100000018b459340100000014964a560100000010783b78010000000c5a2c9a0100000010783b78010000000c5a2c9a01000000083c1dbc01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,15,0],⟨[],[0]⟩⟩,[(47390,.height 7),(7754,.wait 5 6 5),(44856,.nested 6 7)],0x10000002a760604c100000023e95980c10000001d593523a10000001d639caf0100000016ebbf41c100000016c2211441000000104a43a701000000119d7cb6010000000beea8300100000003074c71810000000090ff240100000027a10a50c1000000215cdd5ec10000001b153893a10000001b1fa01f0100000014f04243c100000014c6a416410000000e97463b010000001032fedc010000000acca9e80100000001e54e2981000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,15,0],⟨[0],[]⟩⟩,[(27011,.height 6),(46893,.vote 5 6),(9755,.wait 4 5 4),(16340,.nested 5 6)],0x10000001606fbf9010000001298a84721000000127a6d0c410000000f1af0f0e10000000f4c5737710000000becdb1c11000000098a4fef010000000727bdc80100000005f66dba910000000262997a010000000ec4f33c010000000c7c9611010000000a3f8f1c210000000a2153e14100000007f32482e100000008248ac97100000005f65b6b110000000393d03e0100000002628ad40100000002628b1b41000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,15,1],⟨[],[0]⟩⟩,[(47332,.height 7),(7720,.wait 5 6 5),(44949,.nested 6 7)],0x100000027d97f3e0100000023d0d165c10000001d41af71810000001d4c0b4f0100000016d5150a4100000016aba594410000001034af4f810000001194c851410000000be5f9498100000002f3e3da0100000000885b3a01000000216b36e0c10000001b204289810000001b2a9e670100000014f7d5bf4100000014ce6649410000000e9b9da181000000103fe440410000000ad542d58100000001e32d6601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,7,15,3],⟨[],[0]⟩⟩,[(5712,.height 5),(35060,.height 7),(30719,.vote 6 7),(8949,.wait 5 6 5),(19560,.nested 6 7)],0x1000000236f3e13910000001ee0bf07910000001b25304da100000019dbdbd4c100000015f14848210000001655123f110000001152afd6710000000ddbc119010000000a64cefe0100000008a95292f10000000376eac8010000000f04fa91a10000000b8c87f0210000000bf051e71100000008a964e27100000005327625010000000376f96e010000000376f0e0c1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,15,5],⟨[],[0]⟩⟩,[(13003,.height 5),(23406,.height 7),(8015,.vote 2 3),(21768,.vote 6 7),(23406,.nested 2 3),(10403,.nested 6 7)],0x10000001b64a482e100000017fa62b2610000000ffc3d38610000001d4e85c08100000012685126410000000d143396610000000e883de5a10000000ba03702c100000008b827e281000000074418150100000002e809a201000000132264098100000009b0344041000000074425d0a1000000045c1eedc100000002e8149e8100000002e809a201000000000000000,0x100,4⟩,
  ⟨⟨[0,1,1,3,7,15,7],⟨[],[0]⟩⟩,[(24739,.height 7),(16770,.vote 2 3),(19510,.vote 6 7),(14577,.nested 2 3),(336,.successor 4),(9153,.both 5 6),(14914,.nested 6 7)],0x100000013c1fb0a710000001166747a310000000c3aabcc810000001437922de10000000de8b01cb100000009e20090b10000000afb18f2d100000008c8d40a510000000696a4f0a1000000057d87e581000000023230e60100000007521d6ab1000000057d9eb3d1000000034b59cb5100000002324324a100000002323bd1a1000000000000000,0x400,4⟩,
  ⟨⟨[0,1,1,3,7,15,11],⟨[],[0]⟩⟩,[(11557,.height 7),(52137,.vote 2 3),(14249,.vote 5 6),(10818,.vote 6 7),(4323,.both 5 6),(6916,.nested 6 7)],0x10000000b79ff8be10000000a2f598ce1000000079a0d8ee1000000079a0d8ee100000006587ec35100000007a322dbc1000000063933b0a100000003b1045e71000000031c9bbee10000000297e1be9100000001098f66010000000401acf6c1000000031c857ea100000001097cf2e100000001098b98e1000000000000000,0x800000000,5⟩,
  ⟨⟨[0,1,1,3,7,15,15],⟨[],[0]⟩⟩,[(14759,.height 7),(38388,.vote 2 3),(14544,.vote 5 6),(9122,.vote 6 7),(8833,.nested 2 3),(5521,.both 5 6),(8833,.nested 6 7)],0x10000000cedb0e9210000000b869c78e100000007bbbcc5610000000c2cf37ae1000000081a8465310000000749034a8100000007f294bde100000004b6c7dd9100000003f9448f21000000034fc72181000000015316a40100000003f950d1e1000000015317472100000001532243a1000000000000000,0x80000,5⟩,
  ⟨⟨[0,1,1,3,7,15,23],⟨[],[0]⟩⟩,[(12069,.height 6),(12069,.height 7),(63261,.vote 2 3),(531,.vote 6 7),(12069,.nested 2 3)],0x100000012d492c5c100000010784dc7810000000b51bad90100000011d9325b010000000bc75c5f81000000090d2bcd01000000090d2bcd01000000091c5cf60100000006d545b881000000040be3fd0100000002b297fe01000000040be3fd0100000002b297fe01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,1,1,3,7,15,31],⟨[],[0]⟩⟩,[(10324,.height 6),(10324,.height 7),(69029,.vote 2 3),(10324,.nested 2 3)],0x1000000100e9803010000000e09b15a0100000009a9bd96810000000f58729e010000000a2746100100000007b125900100000007b125900100000008139aa40100000005c4dc2c0100000003761db401000000024ebe7801000000024ebe7801000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,7,15,47],⟨[],[0]⟩⟩,[(2879,.height 5),(51510,.height 7),(22385,.vote 5 6),(23226,.wait 5 6 5)],0x10000002de01651c100000027cc0162c100000021b7ec73c100000021b7ec73c10000001be22c0d810000001e8eb63fc100000018b8f5d9810000000f3d591e010000000c1422ea01000000164b486e610000000b836d04010000000652668781000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,7,15,63],⟨[],[0]⟩⟩,[(23872,.height 7),(76128,.vote 2 3)],0x10000001802d9c0010000001557de00010000001001e680010000001001e680010000000d56eac0010000000d56eac0010000000aabef00010000000aabef00010000000800f340010000000800f340010000000555f78001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,7,23],⟨[],[0]⟩⟩,[(32257,.height 6),(21526,.vote 2 3),(29798,.vote 4 5),(582,.successor 3),(15837,.both 4 5)],0x100000017fc4cca21000000147212292100000010e7d7acb10000001249094c410000000f0169bc61000000094e2c91910000000767be58210000000dc33546610000000735c2a60100000003ccce5f21000000000000000,0x2400,4⟩,
  ⟨⟨[0,1,1,3,7,31],⟨[],[0]⟩⟩,[(23062,.height 6),(76938,.vote 2 3)],0x1000000149e791001000000120aa9ee010000000ce30baa010000000ce30baa010000000a4f3c88010000000a4f3c880100000007bb6d660100000007bb6d660100000005279e4401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,11,0],⟨[],[0]⟩⟩,[(33661,.height 6),(34502,.wait 3 4 3),(31836,.nested 5 6)],0x100000015c2fdfb410000001178d3468100000010ad2d7c81000000077220c00100000006a67af60100000016aeae64a100000009b5f15e01000000094041be8100000000686d660100000013ed11b0410000000fd71dae810000000f3fae97810000000638d88e0100000005a169770100000015a99ce5a100000008e5169201000000086f66f281000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,11,0],⟨[0],[]⟩⟩,[(28918,.height 5),(14529,.vote 2 3),(28614,.vote 4 5),(10444,.wait 2 3 2),(17494,.nested 4 5)],0x10000001598310001000000130a84e9810000000def2e3e010000000b618227810000000faf627c8100000009fea43501000000066230ea41000000028dafc0010000000db70d34010000000b617200010000000a1a9dc98100000006461efe0100000004ff4ac781000000094d2b1c8100000004e344b501000000028daa9501000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,11,1],⟨[],[0]⟩⟩,[(1567,.height 3),(44527,.height 6),(12360,.vote 5 6),(15062,.wait 3 4 3),(26484,.nested 5 6)],0x100000022473163e10000001e064846210000001bc92ef3c100000015d9122c0100000011d0a46a01000000185f608f210000000f77240a010000000a14fcb52100000004086dc20100000011d09310810000000fafe5adc100000009bfc8e60100000007bb9205010000000e4a4e2a21000000076648860100000004085c6881000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,11,3],⟨[],[0]⟩⟩,[(35952,.height 6),(22011,.vote 5 6),(15612,.both 3 4),(7232,.successor 4),(19193,.nested 5 6)],0x10000001bf759ed0100000018139605c100000017b96e7dc10000000fc8bc94410000000efbd28fc100000012bad739410000000b3ce32781000000095d6dbc6100000003bef52a010000000c7c8effc1000000059e6da6c1000000095d72504100000003bef8d38100000003befc3981000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,11,5],⟨[],[0]⟩⟩,[(5546,.height 5),(5546,.height 6),(30442,.vote 2 3),(42433,.vote 3 4),(16034,.vote 5 6)],0x10000000b281a1c0100000009eac1e00100000007701168010000000632b92c0100000004f560f0010000000456b4d20100000003b808b40100000001dc045a01000000013d583c01000000027ab0780100000001dc045a01000000013d583c01000000000000000,0x4000,5⟩,
  ⟨⟨[0,1,1,3,11,7],⟨[],[0]⟩⟩,[(10176,.height 6),(15653,.vote 2 3),(40020,.vote 3 4),(34150,.vote 5 6),(1,.wait 5 6 6)],0x10000000b5f5549610000000a3c32096100000007f5eb896100000006d2c7998100000005afa5096100000005af9af6e1000000048c81198100000003695476e100000002463939c1000000000015f90100000000000ea601000000000000000,0x41000000,5⟩,
  ⟨⟨[0,1,1,3,11,11],⟨[],[0]⟩⟩,[(11371,.height 5),(26736,.height 6),(15791,.vote 3 4),(21073,.vote 5 6),(18200,.wait 3 4 3),(6829,.nested 5 6)],0x10000001c8a6803c10000001878ff9fc1000000163f7466c10000000f92d063c10000000d59452ac1000000163f77bbe10000000d5946ff810000000b1fbb0b0100000004731672010000000b1fbf9ee100000004731a1b81000000047318ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,11,15],⟨[],[0]⟩⟩,[(1,.height 5),(15137,.height 6),(18960,.vote 2 3),(43426,.vote 3 4),(22476,.vote 5 6)],0x100000010eaf596010000000f39db90010000000bd7a784010000000a268d7e01000000087573780100000008756c250100000006c45972010000000513381901000000036225660100000000000ea601000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,11,27],⟨[],[0]⟩⟩,[(57632,.height 6),(14843,.vote 3 4),(27525,.wait 3 4 3)],0x10000002a964ba261000000246f4c41c10000002111ee00c100000016f9d58301000000139c77420100000021b5edbb2100000013529820010000001883923bf10000000ce1bac00100000006baba3cc1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,1,1,3,11,31],⟨[],[0]⟩⟩,[(37500,.height 6),(62500,.vote 3 4)],0x1000000218711a0010000001d562f6c0100000019254d380100000014f46b040100000010c388d00100000010c388d0010000000c92a69c010000000c92a69c010000000861c46801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,0],⟨[],[0]⟩⟩,[(51406,.height 6),(48594,.nested 5 6)],0x10000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,0],⟨[0],[]⟩⟩,[(51406,.height 5),(48594,.nested 4 5)],0x1000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,1],⟨[],[0]⟩⟩,[(51302,.height 6),(48698,.nested 5 6)],0x1000000286cd5c201000000240d6363810000001cf54f9e010000001cf54f9e0100000015dd3bd88100000015dd3bd8810000000ec528130100000000950088010000002203e187810000001b364e06010000001b364e06010000001468ba84810000001468ba84810000000d9b270301000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,3],⟨[],[0]⟩⟩,[(38946,.height 6),(43744,.vote 5 6),(17309,.nested 5 6)],0x1000000203dbefc010000001be37df601000000182e4f3d010000001736b3c9810000001358407d410000001358407d410000000e8231bd8100000004d6143e0100000009ac12830100000007410de24100000007410de24100000004d6094181000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,5],⟨[],[0]⟩⟩,[(26194,.height 6),(25701,.vote 2 3),(24821,.vote 5 6),(11642,.nested 2 3),(11642,.nested 5 6)],0x1000000147de2c70100000011e3bd54810000000c328aba4100000013841e59010000000d02bb3c8100000009c207d98100000009c20b83010000000340ac100100000009c21a290100000004e10d14810000000340b36301000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,15,7],⟨[],[0]⟩⟩,[(12586,.height 6),(66657,.vote 2 3),(16764,.vote 5 6),(3993,.nested 5 6)],0x10000000be0dfbec10000000a78c920c100000007b6e3982100000007c52b4b810000000679a4144100000006408546c100000004f4fe0f8100000001ebb2060100000001ac670541000000011d9a0381000000000000000,0x0,5⟩,
  ⟨⟨[0,1,1,3,15,11],⟨[],[0]⟩⟩,[(12465,.height 6),(20704,.vote 2 3),(46127,.vote 3 4),(20704,.vote 5 6)],0x10000000dee43de010000000c89a37b0100000009c062b501000000085bc2520100000006f721ef0100000006f721ef010000000592818c0100000002c940c60100000000000000010000000000000001000000000000000,0x4800,5⟩,
  ⟨⟨[0,1,1,3,15,15,0],⟨[],[0]⟩⟩,[(34185,.height 7),(33529,.nested 5 6),(32286,.nested 6 7)],0x10000001fa5ae26c10000001aecb64d410000001633be73c10000001633be73c1000000117ac69a41000000117ac69a410000000db1a02f8100000002600d9f010000000a37811781000000006ca962010000001d865f3cc10000001903bc1441000000148118ebc1000000148118ebc10000000ffe75c3410000000ffe75c3410000000c6ba409810000000186badb01000000095e2e5381000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,0],⟨[0],[]⟩⟩,[(28539,.height 6),(5705,.vote 4 5),(39555,.vote 5 6),(9357,.nested 4 5),(16843,.nested 5 6)],0x100000018bf29c20100000015162f6cc100000015162f6cc1000000116d351781000000116d3517810000000e0727f00100000007d7cb5c81000000068924e3e1000000029d40200100000010a48387410000000e4a2942010000000befcefcc10000000befcefcc1000000099574b781000000099574b781000000077e07a001000000029d4b1c81000000029d43c981000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,1],⟨[],[0]⟩⟩,[(34101,.height 7),(33597,.nested 5 6),(32302,.nested 6 7)],0x10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,3],⟨[],[0]⟩⟩,[(3507,.height 5),(39727,.height 7),(23284,.vote 5 7),(10956,.nested 5 6),(22526,.nested 6 7)],0x100000026aa23f34100000021d534ad410000001dd71885410000001c94dbd84100000018610ae8c100000018610ae8c100000013395a5541000000099ca896c10000000b88cdf80100000003d83fc60100000010623950410000000cd84b96c10000000cd84b96c1000000099cbae64100000003d847190100000003d84e6c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,5],⟨[],[0]⟩⟩,[(9680,.height 5),(29719,.height 7),(21489,.vote 5 6),(20081,.vote 6 7),(4031,.nested 5 6),(15000,.nested 6 7)],0x1000000253d610b4100000020d62a26410000001c394e58410000001d4586e5410000001873062e41000000179c728a4100000013bd5a728100000009deaf0e0100000008398d4d21000000034a3a5a01000000101c9d7d410000000cef39f34100000009deab6481000000034a3a5a01000000034a36b081000000000000000,0x2,3⟩,
  ⟨⟨[0,1,1,3,15,15,7],⟨[],[0]⟩⟩,[(5905,.height 5),(30442,.height 7),(21295,.vote 5 6),(19446,.vote 6 7),(6496,.nested 5 6),(16417,.nested 6 7)],0x100000022b91c2ec10000001ea936cdc10000001a85bf5aa10000001ac07591010000001725fc9cc1000000163b23c34100000012cf215701000000096790ab8100000007d64ad70100000003228456010000000c2d2d6fc10000000967945501000000032287ff810000000322845601000000000000000,0x2,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,1,1,3,15,15,11],⟨[],[0]⟩⟩,[(31484,.height 7),(20798,.vote 5 6),(18815,.vote 6 7),(10323,.nested 5 6),(18581,.nested 6 7)],0x10000001ebe95fec10000001b39d24ac100000017cb350f610000001788c1a5810000001403fdf181000000150dcb9901000000114df70b8100000008a6f607810000000735d7b4a100000002e250ca010000000af5b0d60100000008a704ad8100000002e254738100000002e25bc681000000000000000,0x2,3⟩,
  ⟨⟨[0,1,1,3,15,15,15],⟨[],[0]⟩⟩,[(26330,.height 7),(24644,.vote 5 6),(29381,.vote 6 7),(7016,.nested 5 6),(12629,.nested 6 7)],0x10000001a4a2617410000001758d76941000000146788bb41000000146788bb4100000011763a0d4100000011763a0d410000000f116e71010000000815caf1810000000647404c81000000030ffa3e0100000005e17fb70100000001f5d6758100000001f5d2cc01000000000000000,0x200,4⟩,
  ⟨⟨[0,1,1,3,15,15,31,0],⟨[],[0]⟩⟩,[(50933,.height 8),(5668,.nested 6 8),(43399,.nested 7 8)],0x100000033dc11b4c10000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab9753010000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,0],⟨[0],[]⟩⟩,[(47805,.height 7),(6136,.wait 5 6 5),(46059,.nested 6 7)],0x10000002a2fb21f81000000238e8b4c41000000238e8b4c410000001ced6479010000001ced647901000000165cb526c10000000fab16d2810000001238b46dc10000000c471b02810000000247da2a010000000063e82c010000002eab5c00c1000000283c29438100000021ccf6864100000021ccf686410000001b5dc3c9010000001b5dc3c90100000014ff088cc10000000e7f5e4e81000000113eefffc10000000b7f4aaa81000000018009d201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,1],⟨[],[0]⟩⟩,[(47331,.height 8),(7876,.wait 6 7 6),(44793,.nested 7 8)],0x10000002e82a486c10000002a78e05c8100000023ee5754c100000023ee5754c10000001d63ce4d010000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000002160d386c10000001b1ee75d010000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,3],⟨[],[0]⟩⟩,[(47263,.height 8),(7821,.wait 6 7 6),(44916,.nested 7 8)],0x10000002cb3799581000000276b45088100000023cf6aaf81000000214ce361810000001d45f27b810000001d45f27b8100000016d17765e1000000103302138100000011836c59010000000bd9b6dc0100000002f6176ec100000000864be20100000021731536810000001b2cc2f3810000001b2cc2f38100000014fb6dcee10000000ea01e6d810000001033aea4010000000acd1f180100000001e97faac1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,5],⟨[],[0]⟩⟩,[(47707,.height 8),(9114,.wait 6 7 6),(43179,.nested 7 8)],0x10000002d2eb1c02100000027d9c93f2100000021ea75300100000024ee8ef6a10000001e64cf59610000001bfb2120e100000017f38528e10000001151501ee10000001192142dc10000000c0d157e81000000040ce60ae1000000010318200100000020945951410000001a8c25c401000000149c67a3810000000e7bbea9810000000f0a57ddc10000000a06e53e81000000023a6cb581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,7],⟨[],[0]⟩⟩,[(47609,.height 8),(9131,.wait 6 7 6),(43260,.nested 7 8)],0x10000002caa48b8d100000027582dfdd100000021d2815b51000000226d3711d10000001e5087c3d10000001be5b0e9d100000017e182b67100000011417b73d1000000117fb433010000000bfd6b7c0100000004016cee9100000000f8da0e010000001a98e3d08100000014a64bca210000000e82b18e810000000f119310010000000a0bb76001000000023b7d1741000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,11],⟨[],[0]⟩⟩,[(47540,.height 8),(9143,.wait 6 7 6),(43317,.nested 7 8)],0x10000002c2e448ad100000026de232ed100000021c1a51f710000002126bb39910000001bd699dd910000001e4241751100000017d4d5a67100000011365725910000001172c3d2410000000bf263ff8100000003f95a23d100000000f1a45a010000001aa1dbf98100000014ad4257e10000000e879604010000000f16a8f1410000000a0f1b4b81000000023c3d5c41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,15],⟨[],[0]⟩⟩,[(47423,.height 8),(9163,.wait 6 7 6),(43414,.nested 7 8)],0x10000002ba35037d1000000265687cad10000002109bf5dd10000002109bf5dd10000001bbcf6f0d10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,0],⟨[],[0]⟩⟩,[(47726,.height 9),(7075,.gap 6 8),(6590,.nested 7 9),(38609,.nested 8 9)],0x100000033dde849810000002d452ac84100000026ac6d470100000026ac6d47010000002013afc5c10000002013afc5c1000000197af2448100000012e234c341000000146383adc10000000e953105810000000e08ea60810000000a55e3698100000005b0b9c0c100000002f88bb50100000002aec9df010000000090989a01000000307a54ad810000002a29e3794100000023d972450100000023d97245010000001d890110c10000001d890110c100000017388fdc8100000010e81ea84100000012696d92c10000000ce36737810000000c5e5d99810000000934b2358100000004473c3fc100000001d75a81010000000194d5b201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,0],⟨[0],[]⟩⟩,[(31862,.height 8),(5859,.gap 5 7),(30562,.nested 6 7),(31717,.nested 7 8)],0x10000001e27b740e100000019b5476f2100000019b5476f210000001542d79d610000001542d79d6100000010d067cba10000000d3890ab610000000d042b47410000000a13f4c001000000029e7fa4e100000000c924eb810000000b415d6501000000089a8efb01000000015fd93e0100000000084c060100000022685eeea10000001dfa151fe1000000198bcb5121000000198bcb5121000000151d818261000000151d81826100000010af37b3a10000000d1b8696610000000ce721324100000009fb10ae010000000289c195e100000000b88cdf810000000b287953010000000889f6ef01000000014f413201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,1],⟨[],[0]⟩⟩,[(34186,.height 9),(5591,.gap 6 8),(27875,.nested 7 8),(32348,.nested 8 9)],0x1000000249401ab4100000021a94ee2410000001cefde2f410000001cefde2f4100000018366d7c4100000018366d7c41000000137cfcc9410000000f8aecbc810000000f74ee3e410000000c22d3e68100000004894a0a0100000002611c9e010000000b8520ce81000000089c1e2681000000021243120100000000692bd4010000001f66ddd4410000001ae2030b410000001ae2030b41000000165d284241000000165d28424100000011d84d79410000000e1ad356810000000e04d4d8410000000ae7506a8100000003825c7801000000018ec4f6010000000a499d528100000007c9c67e81000000013feb6a01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,1,1,3,15,15,31,31,3],⟨[],[0]⟩⟩,[(33633,.height 9),(6839,.gap 6 8),(27600,.nested 7 8),(31929,.nested 8 9)],0x100000022bed862210000001efc98ef210000001c6ad925210000001aa219a7a100000017c439f36100000017c439f361000000131d9ac1a10000000f3c64abe10000000e6a697bc10000000b4cddbb01000000046454106100000001fc21c9810000000be9473c0100000008791cf801000000024a568a01000000006180f0010000001a83547521000000160d75bb61000000160d75bb6100000011979701a10000000de72163e10000000d152633c10000000a285aeb01000000037091b86100000001391fe9810000000ac4c46c0100000007b61b1801000000018754aa01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,5],⟨[],[0]⟩⟩,[(33583,.height 9),(6846,.gap 6 8),(27636,.nested 7 8),(31934,.nested 8 9)],0x10000002212f38fc10000001e522252c10000001a1f1ca2810000001c5a22e2c100000017b4e8bf4100000015ec16f241000000130fae9bc10000000f301f7f410000000e5d7cc4810000000b41cb4201000000045a552a4100000001f3bc21010000000be3368001000000087564d201000000024471c001000000005e5b46010000001a825a84c1000000160c4e044100000011964183c10000000de5e00a410000000d133d4f810000000a26b97001000000036e70fb4100000001370595010000000ac824ae0100000007b8ae46010000000187bb3401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,7],⟨[],[0]⟩⟩,[(33957,.height 9),(6787,.gap 6 8),(27327,.nested 7 8),(31928,.nested 8 9)],0x1000000225b50f3c10000001e8fcc74c10000001a9e384ec10000001b106743c1000000182940aec1000000166084dac100000013795e45c10000000f8cf118010000000ebc4412c10000000b92045e0100000004a641cf81000000022fb007810000000c07973e81000000088ac7ac81000000026c8e4e01000000007419ae01000000161ecd1fc100000011a8f78dc10000000df69737010000000d2a13de410000000a39e100810000000384019c81000000014ba658010000000aab4a348100000007a294508100000001845af201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,11],⟨[],[0]⟩⟩,[(33944,.height 9),(6787,.gap 6 8),(27323,.nested 7 8),(31945,.nested 8 9)],0x1000000220a5c28e10000001e3f36e0e10000001a9a2670010000001a27e7eaa1000000165cc2a2a10000001825bcb82100000013761a65610000000f89e5fae10000000ebb2583610000000b911e91e100000004a3c584e1000000022f590de10000000c0227a48100000008870f868100000002691f66010000000072623a01000000162302b32100000011ac917d610000000df98e2fe10000000d2d5156010000000a3c7b81810000000385cff3e1000000014d1837810000000aab00f68100000007a24b128100000001845af201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,15],⟨[],[0]⟩⟩,[(34849,.height 9),(8787,.gap 6 8),(24482,.nested 7 8),(31882,.nested 8 9)],0x100000023841f9e410000001f9f15eb410000001bba0c38410000001bba0c384100000017d502854100000017d502854100000014d40281c100000010e03004810000000ec33f2ec10000000ba4ad96c100000005f3d10bc100000002ab1ae0c10000000ca9ca1241000000082aa2a3010000000348b62b0100000000a9c5ea01000000124e11ca010000000e91fae0c10000000c92316c0100000009c882c901000000044b6242c10000000178b5fd010000000ac4ae730100000006d716cf0100000001f6cbd201000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,7,15,31,63,63,127,255,0,0,0] [0,1,1,3,15,15,31,31,15,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.all validated2)) (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5)))) (Vetted.join (Vetted.join (Vetted.all validated6) (Vetted.all validated7)) (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated11) (Vetted.all validated12)) (Vetted.join (Vetted.all validated13) (Vetted.join (Vetted.all validated14) (Vetted.all validated15)))) (Vetted.join (Vetted.join (Vetted.all validated16) (Vetted.all validated17)) (Vetted.join (Vetted.all validated18) (Vetted.join (Vetted.all validated19) (Vetted.all validated20)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.all validated22)) (Vetted.join (Vetted.all validated23) (Vetted.join (Vetted.all validated24) (Vetted.all validated25)))) (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.all validated27)) (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.all validated32)) (Vetted.join (Vetted.all validated33) (Vetted.join (Vetted.all validated34) (Vetted.all validated35)))) (Vetted.join (Vetted.join (Vetted.all validated36) (Vetted.join (Vetted.all validated37) (Vetted.all validated38))) (Vetted.join (Vetted.all validated39) (Vetted.join (Vetted.all validated40) (Vetted.all validated41)))))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,15,31,63,63,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,63,127,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩]]],.leaf ⟨[0,0,1,7,15,31,63,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,127,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,127,127,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,63,127,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,127,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,127,255,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,1535],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,511,2047],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,127,255,511,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511,1023],false⟩ [⟨[0,1,2],[3,5]⟩]]]]]]]]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,7,15,31,63,63,127,255,0,0,0] [0,1,1,3,15,15,31,31,15,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,255],⟨[0,1,2],[3,5]⟩⟩,[(70330,.vote 6 7),(428,.late 3 9),(23248,.late 3 10),(5994,.slope 8 9)],0x100000015e6674201000000147a78cf810000001341070e01000000109ba6da010000000df646a6010000000b50e672010000000606260a010000000606260a010000000360c5d60100000005c8ec360100000003db482401000000016f784401000000000000000,0x4000000000000,6⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,383],⟨[0,1,2],[3,5]⟩⟩,[(55461,.vote 7 8),(73,.gap 7 8),(44466,.late 3 10)],0x100000031ab8f1b010000002f000eca410000002cb360650100000027bb31af0100000022c302f9010000001dcad4430100000018d4bc380100000013da76d7010000000ee45ecc0100000009f8b8180100000009f05d6c0100000000042d5601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,3],⟨[0,1,2],[5]⟩⟩,[(49424,.nested 9 10),(50576,.late 5 11)],0x10000003c84fd16010000003ccb6484010000003885e8e001000000317d6924010000002a74e96801000000236c69ac010000001c63e9f0010000001c63e9f001000000155b6a3401000000155b6a34010000000e52ea78010000000041eb00010000003b1a709601000000373c51e0010000003054c7a401000000296d3d68010000002285b32c010000001b9e28f0010000001b9e28f00100000014b69eb40100000014b69eb4010000000dcf147801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,5],⟨[0,1,2],[3]⟩⟩,[(49057,.nested 9 10),(50943,.late 3 11)],0x10000003d418462410000003cf038cb2100000038eee8c20100000031de8908410000002ace294e8100000023bdc994c10000001cad69db010000001cad69db01000000159d0a2141000000159d0a21410000000e8caa6781000000006beaf4010000003a9eac8d2100000036d351fe010000002ff8e7be41000000291e7d7e810000002244133ec10000001b69a8ff010000001b69a8ff01000000148f3ebf41000000148f3ebf410000000db4d47f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,7],⟨[0,1,2],[3,5]⟩⟩,[(48485,.nested 9 10),(51515,.late 3 11)],0x10000003df99fbb410000003ae1c5302100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,15],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 9 10),(51473,.late 3 11)],0x10000003c910372810000003979ce2d2100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,31],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 9 10),(51406,.late 3 11)],0x10000003b1f65dd810000003809383e410000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,63],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 9 10),(52688,.late 3 11)],0x10000003b7bf76001000000385215020100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,127],⟨[0,1,2],[3,5]⟩⟩,[(47510,.nested 9 10),(52490,.late 3 11)],0x10000003972e5d201000000364c0e984100000033952594010000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,191],⟨[0,1,2],[3,5]⟩⟩,[(22031,.vote 9 10),(38984,.late 3 10),(38984,.late 3 11)],0x100000055c46637510000005115ed91510000004d0db78751000000445708d7510000003ba05a275100000032e9ab77510000002ac5906101000000297bc4474100000021f83b5a010000002230db3381000000197a2c838100000008b6aeb001000000116d5d60010000000d1206080100000008b6aeb001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,255],⟨[0,1,2],[3,5]⟩⟩,[(86301,.late 3 10),(13699,.late 3 11)],0x100000067a511d20100000061a3eff6010000005c780bf201000000514b061201000000461e0032010000003af0fa52010000002fc3f472010000002fc3f472010000002496ee92010000002496ee92010000001969e8b201000000030fdcf2010000001cef463501000000134a2ece01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,383],⟨[0,1,2],[3,5]⟩⟩,[(15575,.vote 9 10),(42213,.late 3 10),(42213,.late 3 11)],0x10000005bf21c236100000056e05ee1a10000005282a9a56100000049133727610000003fa3c4a9610000003634522b610000002ca60e3d010000002d11eb468100000023a278c88100000022eeb30e010000001a33064a81000000096f727e010000000e272bbd01000000096f727e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,511],⟨[0,1,2],[3,5]⟩⟩,[(10769,.vote 9 10),(44615,.late 3 10),(44615,.late 3 11)],0x1000000608a9e23810000005b2f08dc410000005691ba19810000004c98d60f81000000429ff2058100000038a70dfb810000002eae29f1810000002eae29f18100000024b545e78100000024b545e7810000001abc61dd8100000009f8e40a0100000009f8e40a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,191],⟨[0,1,2],[3,5]⟩⟩,[(28827,.nested 6 7),(14414,.successor 7),(3155,.late 3 7),(53603,.late 3 9)],0x100000034279dea8100000030bf2bdc410000002dcfc1e8810000002777e5e681000000212009e4810000001d32c0fcc10000000d23ad130100000015e603772100000008c2699e0100000008c265f481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,255],⟨[0,1,2],[3,5]⟩⟩,[(43189,.vote 6 7),(6727,.nested 6 7),(25042,.late 3 9),(25042,.late 5 9)],0x10000002f8e7f46810000002f8e7f46810000002b7682d74100000025dd98ab410000002044ae7f410000001adbe1d4810000000f49d27a0100000012abe590810000000b31d45801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,3],⟨[0,1,2],[5]⟩⟩,[(49731,.nested 7 8),(50269,.late 5 9)],0x10000002e2776bae10000002e64c1d4410000002a2a40db8100000023285786410000001c266e3101000000152484dbc10000000e229b8681000000001ec8dc010000002d9ceedce100000029af1d6b8100000022bc9884410000001bca139d0100000014d78eb5c10000000de509ce81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,5],⟨[0,1,2],[3]⟩⟩,[(49196,.nested 7 8),(50804,.late 3 9)],0x10000002ef9fec9010000002eacd333810000002aac5bbe01000000239ef791010000001c9193640100000015842f37010000000e76cb0a01000000005c02b0010000002d0ec71b81000000293c50fe01000000225cee29010000001b7d8b5401000000149e287f010000000dbec5aa01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,7],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 7 8),(51406,.late 3 9)],0x10000002fa1ec49810000002c8bbeaa410000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,15],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 7 8),(52688,.late 3 9)],0x10000002fb52280010000002c8b40220100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,31],⟨[0,1,2],[3,5]⟩⟩,[(47458,.nested 7 8),(52542,.late 3 9)],0x10000002e37eaf2810000002b104719410000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,63],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 7 8),(54717,.late 3 9)],0x10000002f71db99810000002c28c8ffa100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,3],⟨[0,1,2],[5]⟩⟩,[(31428,.nested 7 8),(34030,.nested 8 9),(34542,.late 5 10)],0x10000002331b61841000000235ddd4e81000000207502ef010000001ba55afa8100000016d5b3060100000012060b11810000000e172d800100000002b648d10100000009027fde01000000001d4c000100000022909418410000001fe286ef010000001b2184fa810000001660830601000000119f8111810000000dbf498001000000027bb0d10100000008c7e7de01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,5],⟨[0,1,2],[3]⟩⟩,[(33434,.nested 7 8),(32723,.nested 8 9),(33843,.late 3 10)],0x10000002226cae84100000021f2afeca10000001f4896f9810000001a9647d64100000015e3f8b3010000001131a98fc10000000d6e7de801000000022b98aa8100000009d78f530100000000401640010000002092358ca10000001e0827b9810000001975e3b64100000014e39fb30100000010515bafc10000000cae3b280100000001ab6c2a81000000095762d301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,7],⟨[0,1,2],[3,5]⟩⟩,[(42015,.nested 7 9),(6631,.nested 8 9),(51354,.late 3 10)],0x10000003208a81d010000002ef3471d410000002da759ab81000000268e2841010000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,15],⟨[0,1,2],[3,5]⟩⟩,[(33597,.nested 7 8),(32302,.nested 8 9),(34101,.late 3 10)],0x1000000218bcbf3c10000001f7f9e84e10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,31],⟨[0,1,2],[3,5]⟩⟩,[(32273,.nested 7 8),(32187,.nested 8 9),(35540,.late 3 10)],0x100000022905e30a1000000206e1235210000001e978f74a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,63],⟨[0,1,2],[3,5]⟩⟩,[(32258,.nested 7 8),(32258,.nested 8 9),(35484,.late 3 10)],0x1000000219e2dc3410000001f7cbe24c10000001da6f92f4100000019afc49b4100000015b890074100000012a8159cc10000000eb0e108c100000003278f3ac10000000a7475570100000000b897dc01000000103916eb010000000c9e2e450100000001cd7453010000000903459f01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,127,127],⟨[0,1,2],[3,5]⟩⟩,[(26526,.vote 7 8),(17684,.vote 8 9),(10724,.nested 8 9),(15916,.late 3 8),(2510,.late 3 9),(26640,.late 3 10)],0x10000002e3a3fdf010000002b858685410000002930e6a10100000024278d63010000001f1e3425010000001a14dae701000000155835e4010000000aac1af20100000008e4cd5401000000038eb888010000000aac0c4c01000000038ea9e201000000038eb88801000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,3],⟨[0,1,2],[5]⟩⟩,[(2335,.vote 8 10),(7680,.nested 8 10),(40754,.nested 9 10),(49231,.late 5 11)],0x1000000366347116100000036a32b5501000000327d1605810000002ba2261b0100000024c73630810000001dec4646010000001711565b8100000010366671010000001186710d810000000bbe29a3010000000280869c01000000002d9ace010000003551a63d6100000031824298810000002abe20150100000023f9fd91810000001d35db0e010000001671b88a810000000fad96070100000011146e0a810000000b62f407010000000225510001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,5],⟨[0,1,2],[3]⟩⟩,[(6626,.nested 8 10),(42928,.nested 9 10),(50446,.late 3 11)],0x100000037a8cf500100000037664383c10000003367f9db810000002c62443c01000000255c8e9c810000001e56d8fd010000001751235d81000000104b6dbe01000000127d46c0010000000c6487f8010000000240027f0100000000330a680100000036340513c1000000324f409f810000002b631034010000002476dfc8810000001d8aaf5d01000000169e7ef1810000000fb24e860100000011fdacbc010000000bfe73280100000001d9edaf01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,7],⟨[0,1,2],[3,5]⟩⟩,[(5668,.nested 8 10),(43399,.nested 9 10),(50933,.late 3 11)],0x1000000382e51c781000000351f6970a100000033dc11b4c10000002ccbe8e98100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,15],⟨[0,1,2],[3,5]⟩⟩,[(7876,.wait 8 9 8),(44793,.nested 9 10),(47331,.late 3 11)],0x100000033cccb1fc100000030f540dda10000002e82a486c10000002a78e05c8100000023ee5754c10000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,31],⟨[0,1,2],[3,5]⟩⟩,[(7840,.wait 8 9 8),(44885,.nested 9 10),(47275,.late 3 11)],0x1000000326ed70f010000002f982929e10000002d264a9e0100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,63],⟨[0,1,2],[3,5]⟩⟩,[(12964,.vote 9 10),(19341,.nested 9 10),(24177,.late 3 9),(43518,.late 3 11)],0x100000046bc8b5a8100000042abfb8fe10000003f2bc65d81000000379b016081000000300a3c63810000002903cdd4410000002185166c410000001a7dad024100000014e91fc7c10000000faed935610000000d828c2f0100000005676b4601000000176ab737810000001203516fc10000000d827e7361000000081b106e41000000056760498100000005676b4601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,127],⟨[0,1,2],[3,5]⟩⟩,[(9163,.wait 8 9 8),(43414,.nested 9 10),(47423,.late 3 11)],0x100000030f018a4d10000002e17245c310000002ba35037d1000000265687cad10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,255],⟨[0,1,2],[3,5]⟩⟩,[(28640,.vote 8 9),(36119,.vote 9 10),(3857,.both 8 9),(6172,.nested 9 10),(25211,.late 3 11)],0x10000001f5fa9cda10000001ddc230a810000001c8e5eeca100000019bd140ba100000016ebc92aa1000000141a7e49a100000011514fbf710000000f8b2334e10000000b9e814fd1000000096fd18da1000000061b43014100000004416b9a0100000002c6e066e100000000ecfa59a100000000ecebb3a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,383],⟨[0,1,2],[3,5]⟩⟩,[(31225,.vote 7 8),(34387,.late 3 10),(34387,.late 3 11)],0x10000004904944b0100000044e36e92c10000004154f0790100000039a54ca70100000031f5a8d5010000002a460503010000002296613101000000199eccbc01000000199eccbc010000001337198d010000000b8775bb0100000007afa3d2010000000b8775bb0100000007afa3d201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,511],⟨[0,1,2],[3,5]⟩⟩,[(44849,.vote 7 8),(26776,.late 3 10),(27842,.late 3 11),(533,.slope 9 10)],0x100000039fd04b50100000036b577ad4100000033e26287010000002dc7c0590100000027ad1e2b0100000021927bfd010000001b77d9cf01000000143f5ceb010000001537181b810000000f1c75ed810000000927f34501000000061aa22e01000000061aa22e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,767],⟨[0,1,2],[3,5]⟩⟩,[(13091,.wait 8 9 8),(29750,.late 3 9),(57159,.late 3 11)],0x1000000594a4165a100000054125963c10000004f93c4dea100000045dd4857a10000003c26cbd0a100000032704f49a100000028dcf46e4100000022c8c42be10000001529b80901000000103cec5d010000001c4862dd110000000cc6aa0a0100000009d9a50d41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,383],⟨[0,1,2],[3,5]⟩⟩,[(13263,.nested 7 8),(6632,.successor 8),(28448,.late 3 8),(51658,.late 3 10)],0x10000004d32ce9081000000486378c2c1000000443ef4b2810000003b4b1ad481000000325740f6810000002963671881000000218c28b9c10000000f18ab780100000019291319a10000000a10688c010000000a10738881000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,127,511],⟨[0,1,2],[3,5]⟩⟩,[(22277,.vote 7 8),(9203,.nested 7 8),(34260,.late 3 10),(34260,.late 5 10)],0x100000046fb7f566100000046fb7f56610000004161bef9e100000039b95f81e100000032110009e10000002a68a091e10000002302144c2100000014ea84d601000000198b5e5e810000000f50bef001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,3],⟨[0,1,2],[5]⟩⟩,[(49579,.nested 8 9),(50421,.late 5 10)],0x1000000355286bf210000003594549d810000003154640ac10000002a4f37bf81000000234a0b74410000001c44df2901000000153fb2ddc10000000e3a86928100000000302dfc010000003461a0d321000000307b951cc1000000298e7fcf8100000022a16a82410000001bb455350100000014c73fe7c10000000dda2a9a81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,5],⟨[0,1,2],[3]⟩⟩,[(49114,.nested 8 9),(50886,.late 3 10)],0x10000003620051d0100000035d06a8fc100000031cf7356810000002ac04cb90100000023b1261b810000001ca1ff7e010000001592d8e0810000000e83b24301000000006565080100000033d57167c100000030072cb281000000292ab89901000000224e447f810000001b71d0660100000014955c4c810000000db8e83301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,7],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 8 9),(51473,.late 3 10)],0x100000036d05bef8100000033b926aa21000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,15],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 8 9),(51406,.late 3 10)],0x10000003560a91381000000324a7b74410000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,31],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 8 9),(52688,.late 3 10)],0x100000035988cf001000000326eaa92010000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,63],⟨[0,1,2],[3,5]⟩⟩,[(47458,.nested 8 9),(52542,.late 3 10)],0x10000003417280c8100000030ef8433410000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,127],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 8 9),(54717,.late 3 10)],0x1000000358f52e08100000032464046a10000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,3],⟨[0,1,2],[5]⟩⟩,[(38832,.nested 8 10),(10769,.nested 9 10),(50398,.late 5 11)],0x1000000387c29c44100000038bd4c9001000000347e2cbac10000002d79809c010000002674d47d410000001f70285e81000000186b7c3fc10000001166d02101000000035d77e3810000000b34b0c401000000002d9ace01000000376a88f0410000003383594dc10000002c957a960100000025a79bde410000001eb9bd268100000017cbde6ec100000010ddffb70100000003024247810000000ad97b2801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,5],⟨[0,1,2],[3]⟩⟩,[(41784,.nested 8 10),(7374,.nested 9 10),(50842,.late 3 11)],0x1000000388297440100000038344afd4100000034339852810000002d2563680100000026172e7d810000001f08f9930100000017fac4a88100000010ec8fbe0100000002d025e9010000000c6d57d40100000000605bf80100000035f2232d4100000032219e7e810000002b43979001000000246590a1810000001d8789b30100000016a982c4810000000fcb7bd601000000020f6df9010000000bac9fe401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,7],⟨[0,1,2],[3,5]⟩⟩,[(41902,.nested 8 10),(6688,.nested 9 10),(51410,.late 3 11)],0x1000000393bba490100000036257cec4100000034d86b25810000002dbe061d0100000026a3a114810000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e810000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,15],⟨[0,1,2],[3,5]⟩⟩,[(42015,.nested 8 10),(6631,.nested 9 10),(51354,.late 3 11)],0x100000037c5e80b0100000034b0870b410000003208a81d010000002da759ab81000000268e2841010000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,31],⟨[0,1,2],[3,5]⟩⟩,[(33597,.nested 8 9),(32302,.nested 9 10),(34101,.late 3 11)],0x1000000255b6f22c1000000234f41b3e1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,63],⟨[0,1,2],[3,5]⟩⟩,[(32273,.nested 8 9),(32187,.nested 9 10),(35540,.late 3 11)],0x100000026892ceca10000002466e0f12100000022905e30a10000001e978f74a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,127],⟨[0,1,2],[3,5]⟩⟩,[(16967,.vote 9 10),(8911,.nested 9 10),(25450,.late 3 9),(14312,.late 3 10),(34361,.late 3 11)],0x10000004e2569cda100000049b20b748100000045dcbcbca10000003d940faba1000000354b629aa10000002d02b589a100000024f9c4ffe10000001c715b67a10000001110d330810000000e38a6d60100000005b042bc0100000013e8fccbe10000000e38b491a100000005b04db88100000005b042bc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,255],⟨[0,1,2],[3,5]⟩⟩,[(49937,.late 3 9),(25031,.late 3 10),(25031,.late 3 11)],0x10000006494f2f5010000005e93d508610000005967f468010000004e3af5db01000000430df74e0100000037e0f8c1010000002cb3fa34010000002186fba7010000000dfcb6990100000014f22114010000000598490a0100000014f22114010000000598490a010000000b296b0601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,3],⟨[0,1,2],[5]⟩⟩,[(7590,.nested 9 11),(41860,.nested 10 11),(50550,.late 5 12)],0x10000003edb369c410000003f20d883810000003adc4ae90100000033d459ff810000002ccc69160100000025c4782c810000001ebc87430100000017b496598100000010aca5700100000012287271010000000c2ff20e01000000029cc39d01000000003ef148010000003d421648410000003962a33901000000327a2af3810000002b91b2ae0100000024a93a68810000001dc0c2230100000016d849dd810000000fefd19801000000118b173d010000000bb20f7e01000000021ee10d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,5],⟨[0,1,2],[3]⟩⟩,[(7024,.nested 9 11),(42373,.nested 10 11),(50603,.late 3 12)],0x10000003f0f7c8b410000003ec847fda10000003ac909b60100000033bff5a9410000002cb6e19c8100000025adcd8fc10000001ea4b98301000000179ba576410000001092916981000000126ea63e410000000c60c4d581000000028069500100000000450204010000003d07bae3a1000000392afd9e0100000032446a93410000002b5dd788810000002477447dc10000001d90b1730100000016aa1e68410000000fc38b5d8100000011c22134410000000bd6c0cd8100000001f6654801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(5626,.nested 9 11),(43436,.nested 10 11),(50938,.late 3 12)],0x10000003f3da800810000003c2eabfcc10000003aeb3a270100000033daf5e4810000002ccab1a20100000025ba6d5f810000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f50810000002ab1f74a0100000023d75f43810000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(5668,.nested 9 11),(43399,.nested 10 11),(50933,.late 3 12)],0x10000003ddf8636810000003ad09ddfa1000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(7375,.nested 9 11),(41255,.nested 10 11),(51370,.late 3 12)],0x10000003dbf94b9010000003aa9f4c3410000003801df9b0100000032442a7d010000002de2498f8100000026c8c041010000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df78100000024073905010000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(43783,.nested 10 11),(9710,.late 3 10),(46507,.late 3 12)],0x100000040d36bbc010000003d734a8ba10000003a8b0a21010000003442a886010000002dfa46eb0100000028eb0e6141000000216983b50100000019e7f908c100000012666e5c8100000013df13dec10000000d73575c810000000363590401000000009bde5801000000262da5d5410000001efa0a550100000017c66ed4c10000001092d3548100000012596802c10000000c3b9aac81000000022b9c5401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(41651,.nested 10 11),(11570,.late 3 10),(46779,.late 3 12)],0x100000042d878d8c10000003f57921ce10000003c531801c100000035cdb72ac10000002f485653c100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(12275,.vote 10 11),(29242,.late 3 10),(29242,.late 3 11),(29242,.late 3 12)],0x1000000629b3e82010000005d56c78ec100000058cd6218010000004eff85ae010000004531a944010000003b63ccda010000003195f0700100000027c81406010000001f785e6b810000001887d99a010000001265e3338100000010571a060100000006893d9c0100000015c978080100000010571a060100000009cddc6a0100000006893d9c0100000006893d9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(206,.vote 10 11),(33265,.late 3 10),(33265,.late 3 11),(33265,.late 3 12)],0x10000006ea27d404100000068a4821421000000637b54d74100000058542c6e410000004d2d0405410000004205db9c4100000036deb333410000002bb78aca41000000217e506a010000001a0ee02401000000129f6fde01000000129698af01000000076f704601000000129698af01000000076f704601000000076f704601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,767],⟨[0,1,2],[3,5]⟩⟩,[(2024,.height 11),(50000,.late 3 11),(47976,.late 3 12)],0x1000000737be760010000006d99e21301000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(5267,.height 11),(50000,.late 3 11),(44733,.late 3 12)],0x1000000743aa380010000006e8a779821000000690d9da0010000005de097c00100000052b391e00100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,1535],⟨[0,1,2],[3,5]⟩⟩,[(9680,.height 11),(50000,.late 3 10),(40320,.late 3 12)],0x10000006fc23ac0010000006a55e44201000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,511,2047],⟨[0,1,2],[3,5]⟩⟩,[(11319,.height 8),(4406,.height 11),(42137,.late 3 12),(42137,.late 5 12)],0x10000007507aa46a10000007507aa46a10000006c625f4a01000000613560bd0100000056086230010000004adb63a3010000003fae651601000000348166890100000027a49ee0010000002a2c4c8a010000001dbb7728010000001dbb77280100000013d24f7001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,767],⟨[0,1,2],[3,5]⟩⟩,[(7761,.height 10),(50000,.late 3 9),(42239,.late 3 11)],0x1000000684ee1800100000062c50ba1610000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(873,.height 8),(49564,.late 3 11),(49564,.late 5 11)],0x10000006ca32faf010000006ca32faf01000000646fffba810000005942f287810000004e15e5548100000042e8d8218100000037bbcaee810000002c8ebdbb81000000213c397801000000216e2d8e010000001628265001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,3],⟨[0,1,2],[5]⟩⟩,[(49424,.nested 9 10),(50576,.late 5 11)],0x10000003c84fd16010000003ccb6484010000003885e8e001000000317d6924010000002a74e96801000000236c69ac010000001c63e9f001000000155b6a34010000000e52ea78010000000041eb00010000003b1a709601000000373c51e0010000003054c7a401000000296d3d68010000002285b32c010000001b9e28f00100000014b69eb4010000000dcf147801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,5],⟨[0,1,2],[3]⟩⟩,[(49057,.nested 9 10),(50943,.late 3 11)],0x10000003d418462410000003cf038cb2100000038eee8c20100000031de8908410000002ace294e8100000023bdc994c10000001cad69db01000000159d0a21410000000e8caa6781000000006beaf4010000003a9eac8d2100000036d351fe010000002ff8e7be41000000291e7d7e810000002244133ec10000001b69a8ff01000000148f3ebf410000000db4d47f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,7],⟨[0,1,2],[3,5]⟩⟩,[(48485,.nested 9 10),(51515,.late 3 11)],0x10000003df99fbb410000003ae1c5302100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,15],⟨[0,1,2],[3,5]⟩⟩,[(48527,.nested 9 10),(51473,.late 3 11)],0x10000003c910372810000003979ce2d2100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,31],⟨[0,1,2],[3,5]⟩⟩,[(48594,.nested 9 10),(51406,.late 3 11)],0x10000003b1f65dd810000003809383e410000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,63],⟨[0,1,2],[3,5]⟩⟩,[(47312,.nested 9 10),(52688,.late 3 11)],0x10000003b7bf76001000000385215020100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,127],⟨[0,1,2],[3,5]⟩⟩,[(47458,.nested 9 10),(52542,.late 3 11)],0x100000039f665268100000036cec14d410000003417280c810000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,255],⟨[0,1,2],[3,5]⟩⟩,[(45283,.nested 9 10),(54717,.late 3 11)],0x10000003bacca27810000003863b78da1000000358f52e0810000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,511],⟨[0,1,2],[3,5]⟩⟩,[(10769,.vote 9 10),(44615,.late 3 10),(44615,.late 3 11)],0x1000000608a9e23810000005b2f08dc410000005691ba19810000004c98d60f81000000429ff2058100000038a70dfb810000002eae29f18100000024b545e7810000001abc61dd8100000009f8e40a0100000009f8e40a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511,1023],⟨[0,1,2],[3,5]⟩⟩,[(100000,.late 3 11)],0x10000006fc23ac00100000069c118e401000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,7,15,31,63,63,127,255,0,0,0] [0,1,1,3,15,15,31,31,15,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44))) (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,7,15,31,63,63,127,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,127,511],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,31,63,63,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,63,255],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,63],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,127,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,127],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,15,31,63,127,127,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,511],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,767],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,255,1023],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,15,31,63,127,127,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,127,511],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,15,31,63,127,255,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,15,31,63,127,255,511],false⟩ [⟨[0],[1]⟩]]]]]]]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,7,15,31,63,63,127,255,0,0,0] [0,1,1,3,15,15,31,31,15,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,63,127,255],⟨[0],[1]⟩⟩,[(44842,.vote 6 7),(26785,.late 1 9),(27844,.late 1 10),(529,.slope 8 9)],0x10000003a000d130100000036b854c22100000033e51a540100000033e51a54010000002dca27950100000027af34d60100000021944217010000001b794f580100000014409cbe0100000015387b55010000000f1d8896010000000928771b01000000061afa1201000000061aeb6c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,383],⟨[0],[1]⟩⟩,[(13085,.wait 7 8 7),(29759,.late 1 8),(57156,.late 1 10)],0x1000000594b9cd66100000054139d38410000004f94f45d610000004f94f45d6100000045de4be4610000003c27a36b610000003270faf26100000028dd7005c100000022c90fb2210000001529e3fb01000000103d0256010000001c48588ef10000000cc67e180100000009d9c8c0c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,127,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,191],⟨[0],[1]⟩⟩,[(13260,.nested 6 7),(6630,.successor 7),(28452,.late 1 7),(51658,.late 1 9)],0x10000004d339f4e01000000486439c2c1000000443fa82401000000443fa824010000003b4bb0fa010000003257b9d0010000002963c2a601000000218c52d7010000000f18c8c40100000019293c4c810000000a1085d8010000000a10773201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,63,255],⟨[0],[1]⟩⟩,[(17245,.vote 6 7),(7976,.nested 0 1),(7976,.nested 6 7),(66803,.late 1 9)],0x10000004430671c8100000044a2873c610000003ef3a43f810000003d2b404f81000000377c647681000000300524ad81000000288de4e481000000214fb19981000000149d5b6b0100000018a03c47010000000eee7f9201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,1],⟨[0],[]⟩⟩,[(51512,.height 8),(48488,.nested 7 8)],0x10000003991b3900100000036dc13340100000032751e3a0100000032751e3a010000002b5888e401000000243bf38e010000001d1f5e38010000001602c8e2010000000ee6338c0100000000ad08e00100000036308730010000002f6a764a010000002f6a764a0100000028a465640100000021de547e010000001b18439801000000145232b2010000000d8c21cc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,2],⟨[0],[1]⟩⟩,[(49143,.nested 7 8),(50857,.late 1 9)],0x100000035678f20e100000035c890a7a100000031c7c69dc10000002f08c793410000002ab93f4d8100000023aab7fd410000001c9c30ad01000000158da95cc10000000e7f220c810000000062136c0100000033de2f8ba1000000300e6f37c10000002930f19d8100000022537403410000001b75f66901000000149878cec10000000dbafb3481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,3],⟨[0],[1]⟩⟩,[(48542,.nested 7 8),(51458,.late 1 9)],0x1000000361e40d7c100000033b4e020410000003266d3c7810000002fb06daa810000002b4b671301000000242ffa5e810000001d148daa0100000015f920f5810000000eddb4410100000000a6dad8010000002f77fafb8100000028affbb30100000021e7fc6a810000001b1ffd22010000001457fdd9810000000d8ffe9101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,5],⟨[0],[1]⟩⟩,[(48551,.nested 7 8),(51449,.late 1 9)],0x1000000361b8476e100000032570bdde10000002fadeaf74100000032647209c10000002b4936c581000000242dfb81410000001d12c03d0100000015f784f8c10000000edc49b48100000000a5d32c010000002f7a3bc3c100000028b1ea158100000021e99867410000001b2146b9010000001458f50ac10000000d90a35c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,7],⟨[0],[1]⟩⟩,[(48594,.nested 7 8),(51406,.late 1 9)],0x10000003560a91381000000324a7b74410000002fa1ec49810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,15],⟨[0],[1]⟩⟩,[(47312,.nested 7 8),(52688,.late 1 9)],0x100000035988cf001000000326eaa92010000002fb52280010000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,31],⟨[0],[1]⟩⟩,[(47458,.nested 7 8),(52542,.late 1 9)],0x10000003417280c8100000030ef8433410000002e37eaf2810000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,63],⟨[0],[1]⟩⟩,[(45283,.nested 7 8),(54717,.late 1 9)],0x1000000358f52e08100000032464046a10000002f71db99810000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,1],⟨[0],[]⟩⟩,[(32280,.height 9),(35809,.nested 7 8),(31911,.nested 8 9)],0x10000002612114941000000244993b6c1000000219248b801000000219248b8010000001d128026c10000001892b795810000001412ef04410000000f932673010000000c137e1e810000000113ac82810000000a2b7ceb8100000000151d4601000000259361a541000000211e27b701000000211e27b7010000001ca8edc8c10000001833b3da8100000013be79ec410000000f493ffe010000000bd4264c8100000000e971f6810000000a01425f81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,127,2],⟨[0],[1]⟩⟩,[(41803,.nested 7 9),(7380,.nested 8 9),(50817,.late 1 10)],0x100000037c8c1b7e1000000382b17c0a1000000342a8c09c1000000316afa83410000002d1ce07381000000260f34dd410000001f0189470100000017f3ddb0c100000010e6321a8100000002cadaee010000000c68fae281000000005d7f8c0100000035fa1a78a100000032284e87c10000002b4962b781000000246a76e7410000001d8b8b170100000016ac9f46c10000000fcdb37681000000020fdbd6010000000badfbca81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,3],⟨[0],[1]⟩⟩,[(41939,.nested 7 9),(6663,.nested 8 9),(51397,.late 1 10)],0x100000038876df961000000361f343a4100000034d2647ba1000000321b22a4a10000002db848b121000000269e2ce6a10000001f84111c210000001869f551a1000000114fd98721000000031ba1f2210000000cf792ca81000000009fee62010000003163935f010000002a996ec58100000023cf4a2c010000001d05259281000000163b00f9010000000f70dc5f8100000001dc932c810000000bb7b60681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,5],⟨[0],[1]⟩⟩,[(41980,.nested 7 9),(6630,.nested 8 9),(51390,.late 1 10)],0x100000038821e6a8100000034be57f8810000003215ff07c100000034cd5e2ac10000002db366ff4100000026996fd3c10000001f7f78a8410000001865817cc1000000114b8a514100000003179bfa410000000cf8ca1201000000009f12a801000000316337d1810000002a98c9fa0100000023ce5c22810000001d03ee4b0100000016398073810000000f6f129c0100000001da36ed010000000bbaa4c201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,7],⟨[0],[1]⟩⟩,[(42015,.nested 7 9),(6631,.nested 8 9),(51354,.late 1 10)],0x100000037c5e80b0100000034b0870b410000003208a81d010000003208a81d010000002da759ab81000000268e2841010000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,15],⟨[0],[1]⟩⟩,[(33597,.nested 7 8),(32302,.nested 8 9),(34101,.late 1 10)],0x1000000255b6f22c1000000234f41b3e1000000218bcbf3c1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,31],⟨[0],[1]⟩⟩,[(32273,.nested 7 8),(32187,.nested 8 9),(35540,.late 1 10)],0x100000026892ceca10000002466e0f12100000022905e30a100000022905e30a10000001e978f74a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,63],⟨[0],[1]⟩⟩,[(16967,.vote 8 9),(8907,.nested 8 9),(25451,.late 1 8),(14317,.late 1 9),(34358,.late 1 10)],0x10000004e261ed94100000049b2b4b20100000045dd5bcf4100000045dd5bcf410000003d9498c541000000354bd5bb410000002d0312b14100000024fa04db810000001c718dc2410000001110ebe8a10000000e38cb750100000005b051620100000013e9166e610000000e38c6e12100000005b04db88100000005b0516201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,127],⟨[0],[1]⟩⟩,[(49934,.late 1 8),(25033,.late 1 9),(25033,.late 1 10)],0x1000000649534e0010000005e9413040100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a0010000000dfcffd70100000014f20ec481000000059866560100000014f20ec48100000005986656010000000b293f1401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,1],⟨[0],[]⟩⟩,[(47644,.height 10),(5229,.wait 8 9 8),(47127,.nested 9 10)],0x10000003d64296ec10000003ac201344100000036bffa3d8100000036bffa3d81000000301bcb0c4100000029779bdb0100000022d36ca9c10000001c2f3d7881000000159916a9a10000000ee6df1601000000124953ccc10000000c3abef28100000001826feec1000000001d953e010000003ca3df5bc1000000360e7ac981000000360e7ac9810000002f7916374100000028e3b1a501000000224e4d12c10000001bb8e8808100000015318c50a10000000e8e1f5c0100000011ff5eb1c10000000bff94768100000001474572c1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,2],⟨[0],[1]⟩⟩,[(6842,.nested 8 10),(42622,.nested 9 10),(50536,.late 1 11)],0x10000003e3456dc010000003ea004f6010000003aa12f130100000037dd987f0100000033998b11010000002c91e70f01000000258a430d010000001e829f0b01000000177afb0901000000107357070100000012763201810000000c633e610100000002640f0301000000003d5720010000003d114ea601000000393124530100000032482be1010000002b5f336f0100000024763afd010000001d8d428b0100000016a44a19010000000fbb51a70100000011dcd831810000000be890210100000001e960c301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,3],⟨[0],[1]⟩⟩,[(5641,.nested 8 10),(43415,.nested 9 10),(50943,.late 1 11)],0x10000003e918980810000003c31e9ebe10000003aee5c278100000038309bb78100000033ddfe42810000002ccda05d8100000025bd4278810000001eace49381000000179c86ae81000000108c28c981000000133fdc97c10000000cf93b9881000000026b6cff81000000006bf99a010000003866828b81000000318c2173810000002ab1c05b8100000023d75f43810000001cfcfe2b8100000016229d13810000000f483bfb810000001231ec96c10000000c21486481000000019379cb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,5],⟨[0],[1]⟩⟩,[(5659,.nested 8 10),(43384,.nested 9 10),(50956,.late 1 11)],0x10000003e988b05210000003ad9e3f781000000383749ec010000003af4dac08100000033e43572410000002cd390240100000025c2ead5c10000001eb245878100000017a1a039410000001090faeb010000001340414d010000000cf9fdb001000000026fb04e81000000006d767601000000386413fc81000000318a29e9410000002ab03fd60100000023d655c2c10000001cfc6baf810000001622819c410000000f48978901000000122e9926010000000c1f10c4010000000194c36281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,7],⟨[0],[1]⟩⟩,[(5668,.nested 8 10),(43399,.nested 9 10),(50933,.late 1 11)],0x10000003ddf8636810000003ad09ddfa1000000382e51c781000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,15],⟨[0],[1]⟩⟩,[(7375,.nested 8 10),(41255,.nested 9 10),(51370,.late 1 11)],0x10000003dbf94b9010000003aa9f4c3410000003801df9b010000003801df9b0100000032442a7d010000002de2498f8100000026c8c041010000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df78100000024073905010000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,31],⟨[0],[1]⟩⟩,[(43783,.nested 9 10),(9710,.late 1 9),(46507,.late 1 11)],0x100000040d36bbc010000003d734a8ba10000003a8b0a21010000003a8b0a21010000003442a886010000002dfa46eb0100000028eb0e6141000000216983b50100000019e7f908c100000012666e5c8100000013df13dec10000000d73575c810000000363590401000000009bde5801000000262da5d5410000001efa0a550100000017c66ed4c10000001092d3548100000012596802c10000000c3b9aac81000000022b9c5401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,63],⟨[0],[1]⟩⟩,[(41651,.nested 9 10),(11570,.late 1 9),(46779,.late 1 11)],0x100000042d878d8c10000003f57921ce10000003c531801c10000003c531801c100000035cdb72ac10000002f485653c100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,127],⟨[0],[1]⟩⟩,[(41379,.nested 9 10),(11494,.late 1 9),(47126,.late 1 11)],0x1000000421749e4010000003e9238c1810000003b8a2830010000003b8a28300100000034fd067c010000002e6fe4c80100000027e2c314010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,255],⟨[0],[1]⟩⟩,[(202,.vote 9 10),(33266,.late 1 9),(33266,.late 1 10),(33266,.late 1 11)],0x10000006ea32b338100000068a5243941000000637becd181000000637becd1810000005854ae6f810000004d2d700d81000000420631ab8100000036def349810000002bb7b4e781000000217e6663010000001a0ee77701000000129f688b010000001296bd4e01000000076f7eec010000001296bd4e01000000076f7eec01000000076f7eec01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,383],⟨[0],[1]⟩⟩,[(2025,.height 10),(50000,.late 1 10),(47975,.late 1 11)],0x1000000737be760010000006d99e60261000000684ee18001000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,511],⟨[0],[1]⟩⟩,[(5268,.height 10),(50000,.late 1 10),(44732,.late 1 11)],0x1000000743aa380010000006e8a7b8781000000690d9da001000000690d9da0010000005de097c00100000052b391e00100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,767],⟨[0],[1]⟩⟩,[(9680,.height 10),(50000,.late 1 9),(40320,.late 1 11)],0x10000006fc23ac0010000006a55e44201000000649534e001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,255,1023],⟨[0],[1]⟩⟩,[(8987,.height 7),(6750,.height 10),(8987,.nested 0 1),(75275,.late 1 11)],0x10000006ab22989810000006b32afc561000000630916a0010000006106d91e0100000058dd36d4010000004eb15708010000004485773c010000003a59977001000000302db7a40100000024ab042c0100000026ad41ae010000001b804321010000001b804321010000001255821601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,383],⟨[0],[1]⟩⟩,[(7763,.height 9),(50000,.late 1 8),(42237,.late 1 10)],0x1000000684ee1800100000062c51380210000005d21dba0010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,127,511],⟨[0],[1]⟩⟩,[(3815,.height 7),(10259,.nested 0 1),(85926,.late 1 10)],0x100000060c99a6801000000615c5e5cc1000000599fdf97810000005754d945810000004f985ce0810000004590da29810000003b895772810000003181d4bb81000000277a5204810000001ccf1676010000001da96240010000001334b9a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,1],⟨[0],[]⟩⟩,[(50305,.height 9),(49695,.nested 8 9)],0x10000003f3b0f54410000003c742acdc10000003838603e010000003838603e010000003135b127c10000002a33021181000000233052fb410000001c2da3e501000000152af4cec10000000e2845b8810000000022e78c010000003e7b15d2410000003789da82010000003789da820100000030989f31c100000029a763e18100000022b62891410000001bc4ed410100000014d3b1f0c10000000de276a081000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,2],⟨[0],[1]⟩⟩,[(49078,.nested 8 9),(50922,.late 1 10)],0x10000003c8b3dc9410000003cea15fcc100000038e8e6ac01000000362ad5ab0100000031d8fa4d810000002ac90def0100000023b92190810000001ca9353201000000159948d3810000000e895c7501000000006983b8010000003aa5c188c100000036d95414010000002ffe2991810000002922ff0f010000002247d48c810000001b6caa0a0100000014917f87810000000db6550501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,3],⟨[0],[1]⟩⟩,[(48493,.nested 8 9),(51507,.late 1 10)],0x10000003d499fe2610000003adf517d210000003990455a0100000036da92ae810000003273cb7b410000002b57519c81000000243ad7bdc10000001d1e5ddf010000001601e400410000000ee56a218100000000ac7664010000003631f566010000002f6bb6b94100000028a5780c8100000021df395fc10000001b18fab3010000001452bc06410000000d8c7d5981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,5],⟨[0],[1]⟩⟩,[(48496,.nested 8 9),(51504,.late 1 10)],0x10000003d48a5f201000000398387460100000036d9abf801000000398f69a0010000003273003c010000002b5696d801000000243a2d74010000001d1dc4100100000016015aac010000000ee4f1480100000000ac1e80010000003632d120010000002f6c76fc0100000028a61cd80100000021dfc2b4010000001b1968900100000014530e6c010000000d8cb44801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,7,15,31,63,127,255,7],⟨[0],[1]⟩⟩,[(48527,.nested 8 9),(51473,.late 1 10)],0x10000003c910372810000003979ce2d2100000036d05bef8100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,15],⟨[0],[1]⟩⟩,[(48594,.nested 8 9),(51406,.late 1 10)],0x10000003b1f65dd810000003809383e410000003560a913810000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,31],⟨[0],[1]⟩⟩,[(47312,.nested 8 9),(52688,.late 1 10)],0x10000003b7bf76001000000385215020100000035988cf00100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,63],⟨[0],[1]⟩⟩,[(47458,.nested 8 9),(52542,.late 1 10)],0x100000039f665268100000036cec14d410000003417280c810000003417280c810000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,127],⟨[0],[1]⟩⟩,[(45283,.nested 8 9),(54717,.late 1 10)],0x10000003bacca27810000003863b78da1000000358f52e081000000358f52e0810000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,255],⟨[0],[1]⟩⟩,[(10764,.vote 8 9),(44618,.late 1 9),(44618,.late 1 10)],0x1000000608c08b0010000005b305bcc810000005692f8b4010000005692f8b4010000004c99e8b80100000042a0d8bc0100000038a7c8c0010000002eaeb8c40100000024b5a8c8010000001abc98cc0100000009f90ffc0100000009f90ffc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,15,31,63,127,255,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,7,15,31,63,63,127,255,0,0,0] [0,1,1,3,15,15,31,31,15,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.all validated49)) (Vetted.join (Vetted.all validated50) (Vetted.all validated51)))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H4_R1.H3 := by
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
