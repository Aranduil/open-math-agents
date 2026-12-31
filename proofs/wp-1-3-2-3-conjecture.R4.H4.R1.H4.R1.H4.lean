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
def tree0 : Cover.Plan := .split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,1,1,3,15,15,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,159],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,223],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,31,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,15,15,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,95],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,15,31,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,31,127,255],true⟩ [⟨[],[0]⟩]]],.leaf ⟨[0,1,1,3,15,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,15,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,31,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,63,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,15,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,31,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,15,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,31,63,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,63],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,1,3,15,31,63,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,255],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,383],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,127,511],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,1,3,15,31,63,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,63,255],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,1,3,15,31,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,3,15,31,63,127,255],true⟩ [⟨[],[0]⟩]]]]]],.leaf ⟨[0,1,1,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,1,7],true⟩ [⟨[],[0]⟩]],.split [.split [.leaf ⟨[0,1,3,0,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,0,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,0,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,0,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,0,8],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,0,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,0,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,0,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,3],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,1,3,0,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,7,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,3,0,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,0,15],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,1,3,1,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,1,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,1,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,1,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,7,31],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,1,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,1,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,0],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,16],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,0,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,3,3,1],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,3,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,0],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,32],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,33],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,35],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,0,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,3,3,7,1],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,35],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,3,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,7],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,7,11,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,7,11,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,75],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,11,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,15,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,7,23,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,7,23,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,87],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,119],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,23,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,7,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,7,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,23],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,7,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,159],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,223],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,31,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,3,7,7,31,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,31,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,3,7,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,7,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,3,7,11],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,15,23,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,15,23,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,87],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,23,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,3,7,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,15,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,23,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,23,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,23,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,23],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,31,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,63,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,3,7,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,31,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,31,63,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,63],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,3,7,31,63,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,255],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,383],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,127,511],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,3,7,31,63,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,63,255],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,3,7,31,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,7,31,63,127,255],true⟩ [⟨[],[0]⟩]]]]],.leaf ⟨[0,1,3,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,3,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,0],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,16],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,0,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,1,3,7,1],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,3,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,3,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,7,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,7],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,15,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,47],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,15,15,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,63,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,7,15,15,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,15,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,7,15,23],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,15,31,47,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,175],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,47,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,7,15,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,31,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,7,15,47],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,15,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,47],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,15,63,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,63],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,7,15,63,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,255],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,383],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,127,511],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,7,15,63,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,63,255],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,7,15,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,15,63,127,255],true⟩ [⟨[],[0]⟩]]]],.leaf ⟨[0,1,3,7,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,7,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,7,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,15,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,15,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,159],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,223],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,31,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,15,15,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,95],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,15,31,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,31,127,255],true⟩ [⟨[],[0]⟩]]],.leaf ⟨[0,1,3,7,15,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,15,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,31,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,31,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,31,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,63,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,15,31,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,31,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,15,31,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,31,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,31,63,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,63],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,1,3,7,15,31,63,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,255],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,383],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,127,511],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,1,3,7,15,31,63,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,63,255],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,1,3,7,15,31,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,1,3,7,15,31,63,127,255],true⟩ [⟨[],[0]⟩]]]]]]]]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,1,1,3,15,15,31,31,15,0,0,0,0] [] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,1,1,3,15,15,31,31,15],⟨[],[0]⟩⟩,[(34849,.height 9),(8787,.gap 6 8),(24482,.nested 7 8),(31882,.nested 8 9)],0x100000023841f9e410000001f9f15eb410000001bba0c38410000001bba0c384100000017d502854100000017d502854100000014d40281c100000010e03004810000000ec33f2ec10000000ba4ad96c100000005f3d10bc100000002ab1ae0c10000000ca9ca1241000000082aa2a3010000000348b62b0100000000a9c5ea01000000124e11ca010000000e91fae0c10000000c92316c0100000009c882c901000000044b6242c10000000178b5fd010000000ac4ae730100000006d716cf0100000001f6cbd201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,31],⟨[],[0]⟩⟩,[(15948,.height 6),(15948,.height 7),(5465,.height 8),(24334,.height 9),(19889,.vote 7 8),(10030,.vote 8 9),(8386,.nested 8 9)],0x10000003fc4402dc100000038df2480c100000031fa08d3c100000031fa08d3c10000002b14ed26c10000002b14ed26c1000000242fd179c10000001df7cc1a4100000019ef468a81000000150e6cbb0100000011b8e1a6810000000a97c8eb41000000100a7bc40100000008e961340100000008e961340100000003908d480100000011d2b018810000000ab199320100000008e9580c41000000039085f50100000008e961340100000003908d480100000003908d4801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,47],⟨[],[0]⟩⟩,[(20193,.height 7),(20193,.height 8),(20193,.height 9),(27552,.vote 7 8),(11871,.vote 8 9)],0x10000003f30569401000000386b28bb0100000031a5fae20100000031a5fae2010000002ae0cd09010000002ae0cd0901000000241b9f30010000001d567157010000002090c36d010000001a8c28e5010000000fcc15a5010000000d461472810000000f0b8254010000000b48a1bf0100000006c52dd901000000048373e601000000120dcf98010000000d8a5bb201000000048373e601000000048373e601000000000000000,0xa,4⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,63],⟨[],[0]⟩⟩,[(9838,.height 7),(28644,.height 8),(20286,.height 9),(25613,.vote 7 8),(7262,.vote 8 9),(8358,.nested 7 8)],0x10000003dd6764441000000374518944100000030b3bae44100000030b3bae4410000002a225d34410000002a225d34410000002390ff84410000001d3b69c8c10000001f70b905c1000000191b234a410000000fdeb5b6010000000c8d9639010000000f1d345b810000000b55e65a4100000006cd294e010000000488c634010000000d9a4b49010000000488c634010000000488bee101000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,95],⟨[],[0]⟩⟩,[(6871,.height 8),(36774,.height 9),(56307,.vote 6 7),(47,.both 6 7)],0x1000000324c4293610000002d6b910c61000000288adf8561000000288adf856100000023aa2dfe6100000023aa2dfe610000001ec995c49100000019ea8862210000001508001c310000001028c01f610000000b5335b5210000000b4a8c7801000000148a776f210000000c51d89661000000083dffccc1000000083839a401000000018eef92c10000000189296a010000000002e31461000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,127],⟨[],[0]⟩⟩,[(2,.height 8),(29944,.height 9),(57672,.vote 6 7),(12382,.vote 8 9)],0x100000024d030c60100000021776db8010000001e1eaaaa010000001e1eaaaa010000001ac5e79c010000001ac5e79c01000000176d248e0100000014145f0f0100000011006fa2010000000da7ac94010000000da7ac94010000000a71485a0100000010bb8608010000000a0a1d38010000000a0a1d380100000006b168d00100000000001d4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,159],⟨[],[0]⟩⟩,[(33333,.height 6),(33333,.height 7),(33333,.height 9)],0x10000005f9d656101000000547066d401000000494368470100000049436847010000003e1669ba010000003e1669ba0100000032e96b2d0100000028fa500501000000204918420100000018d5c3e40100000018d5c3e4010000000b2cfe8d010000002186fba70100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb4178001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,223],⟨[],[0]⟩⟩,[(50000,.height 6),(50000,.height 9)],0x10000005efeb1f00100000053d1ac100100000048a4a6300100000048a4a630010000003d77a050010000003d77a05001000000324a9a70010000002cb41780010000001bf08eb001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,31,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a0010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,47],⟨[],[0]⟩⟩,[(22762,.height 7),(22762,.height 8),(54476,.vote 5 6)],0x10000002b3ed7be0100000026286402010000002111f046010000002111f046010000001bfb7c8a010000001bfb7c8a0100000016e508ce0100000010f581c80100000010f581c8010000000cb821560100000007a1ad9a01000000051673bc0100000007a1ad9a01000000051673bc01000000000000000,0x10000,4⟩,
  ⟨⟨[0,1,1,3,15,15,31,63],⟨[],[0]⟩⟩,[(3290,.height 7),(22913,.height 8),(63986,.vote 5 6),(9811,.slope 7 8)],0x100000017cd3c2a0100000014df8fa90100000011f1e3280100000011f1e328010000000f0436a7010000000f0436a7010000000c168a2601000000063b312401000000063b312401000000034d84a30100000004648dbe0100000002edb3d40100000002eda52e01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,1,3,15,15,31,95],⟨[],[0]⟩⟩,[(44460,.height 8),(55488,.vote 6 7),(52,.gap 6 7)],0x100000031aba514010000002cb3a2500100000027bb9f8c0100000027bb9f8c0100000022c39cc80100000022c39cc8010000001dcb9a040100000018d5141c0100000013db947c010000000ee50e940100000009f5f8f80100000009f00588010000000002f9b801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000327bffb381000000327bffb3810000002b5edb8b010000002b5edb8b010000002441b762810000001d24933a010000001d24933a0100000016076f118100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e4010000002f63f407810000002f63f40781000000289ed12b01000000289ed12b0100000021d9ae4e810000001b148b72010000001b148b7201000000144f689581000000144f6895810000000d8a45b901000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,1,1,3,15,15,31,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa01000000311676c541000000311676c5410000002a164fe0810000002a164fe081000000231628fbc10000001c160217010000001c160217010000001515db32410000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000030b629734100000030b629734100000029c0b5d08100000029c0b5d08100000022cb422dc10000001bd5ce8b010000001bd5ce8b0100000014e05ae84100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,1],⟨[],[0]⟩⟩,[(51515,.height 9),(48485,.nested 8 9)],0x10000003df99fbb4100000039928f4a010000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,3],⟨[],[0]⟩⟩,[(51464,.height 9),(48536,.nested 8 9)],0x10000003c1a555e010000003659efc60100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c148010000001d15c1480100000015fa339e0100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001b1f2168010000001457590e010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,5],⟨[],[0]⟩⟩,[(51438,.height 9),(48562,.nested 8 9)],0x10000003b2a27c581000000356a809b810000002efd2d9ac1000000326188cc810000002b4689f501000000288fda9a01000000242b8b1d810000001d108c46010000001d108c460100000015f58d6e8100000015f58d6e810000000eda8e970100000000a490e8010000002f7cfcb88100000028b446550100000021eb8ff1810000001b22d98e010000001b22d98e01000000145a232a81000000145a232a810000000d916cc701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,7],⟨[],[0]⟩⟩,[(51387,.height 9),(48613,.nested 8 9)],0x10000003aa51bb68100000034e6ea15810000002eeec4f1e10000002f9c9f79c10000002b3a22e8810000002882b8c90100000024203c37c10000001d065587010000001d0655870100000015ec6ed64100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c10000001b2a253b010000001b2a253b01000000145f9bec41000000145f9bec410000000d95129d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,11],⟨[],[0]⟩⟩,[(52732,.height 9),(47268,.nested 8 9)],0x10000003bfbc4a901000000361717f501000000306ac44d810000002fc1b9280100000029dd0c74010000002c81390a01000000254a760b010000001e13b30c010000001e13b30c0100000016dcf00d0100000016dcf00d010000000fa62d0e010000000138a71001000000279e9cca0100000021042d53010000001a69bddc010000001a69bddc0100000013cf4e650100000013cf4e65010000000d34deee01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,15],⟨[],[0]⟩⟩,[(52688,.height 9),(47312,.nested 8 9)],0x10000003b7bf7600100000035988cf0010000002fb52280010000002fb522800100000029d1b8100100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,31],⟨[],[0]⟩⟩,[(52490,.height 9),(47510,.nested 8 9)],0x10000003972e5d20100000033952594010000002db76556010000002db765560100000027d9a5180100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,47],⟨[],[0]⟩⟩,[(86047,.height 8),(13953,.height 9)],0x100000067b39a86010000005c8694a60100000051598ec60100000051598ec601000000462c88e601000000462c88e6010000003aff8306010000002fd27d26010000002fd27d260100000024a577460100000024a57746010000001978716601000000031e65a60100000026774c34010000001cd9792701000000133ba61a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,63],⟨[],[0]⟩⟩,[(86301,.height 8),(13699,.height 9)],0x100000067a511d2010000005c780bf201000000514b061201000000514b061201000000461e003201000000461e0032010000003af0fa52010000002fc3f472010000002fc3f472010000002496ee92010000002496ee92010000001969e8b201000000030fdcf2010000001cef463501000000134a2ece01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,95],⟨[],[0]⟩⟩,[(87097,.height 8),(12903,.height 9)],0x1000000677785aa010000005c4a7fca01000000511d79ea01000000511d79ea0100000045f0740a0100000045f0740a010000003ac36e2a010000002f96684a010000002f96684a010000002469626a010000002469626a01000000193c5c8a0100000002e250ca010000001d339871010000001377baf601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de0100000050dc5bfe0100000050dc5bfe0100000045af561e0100000045af561e010000003a82503e010000002f554a5e010000002f554a5e010000002428447e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,31,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,15,47],⟨[],[0]⟩⟩,[(9778,.height 5),(53094,.height 7),(24752,.nested 5 6),(12376,.successor 6)],0x1000000385e59ec01000000315791a4010000002a50c95c010000002a50c95c01000000234a011401000000234a0114010000001e565798010000000da6da9e0100000016c0c1b2010000000919e714010000000919e71401000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,1,1,3,15,15,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 5 6)],0x100000037f6dbc80100000031befc40010000002b871cb8010000002b871cb801000000254f3d3001000000254f3d30010000001f175da80100000012a79e980100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,31,0],⟨[],[0]⟩⟩,[(51473,.height 7),(48527,.nested 6 7)],0x1000000326acc03c10000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,0],⟨[0],[]⟩⟩,[(51473,.height 6),(48527,.nested 5 6)],0x10000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,1],⟨[],[0]⟩⟩,[(51406,.height 7),(48594,.nested 6 7)],0x10000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,3],⟨[],[0]⟩⟩,[(52677,.height 7),(47323,.nested 6 7)],0x10000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,5],⟨[],[0]⟩⟩,[(52626,.height 7),(47374,.nested 6 7)],0x10000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,7],⟨[],[0]⟩⟩,[(52490,.height 7),(47510,.nested 6 7)],0x10000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,11],⟨[],[0]⟩⟩,[(48417,.height 7),(30064,.vote 6 7),(21519,.nested 6 7)],0x10000002d4acda74100000027e194f441000000229203552100000022450e19810000001cdbd566810000001e0faa5501000000180c872ac1000000120964008100000006031dac010000000c065151010000000904bcfcc1000000060328a881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,15],⟨[],[0]⟩⟩,[(54717,.height 7),(45283,.nested 6 7)],0x10000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,0],⟨[],[0]⟩⟩,[(51410,.height 8),(41902,.nested 6 8),(6688,.nested 7 8)],0x100000034d86b25810000002dbe061d0100000026a3a1148100000026a3a114810000001f893c0c010000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e8100000023ceee9e810000001d0537e2010000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,0],⟨[0],[]⟩⟩,[(32815,.height 7),(35296,.nested 5 6),(31889,.nested 6 7)],0x10000001dc5400a010000001936514c410000001936514c4100000014a7628e8100000014a7628e81000000101873d0c10000000c85f9fb01000000016f32af810000000a4689f8010000000034fc74010000002130c249c10000001cbc51c6010000001847e142410000001847e1424100000013d370be8100000013d370be810000000f5f003ac10000000be7049f01000000010539c78100000009dc911001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,1],⟨[],[0]⟩⟩,[(51354,.height 8),(42015,.nested 6 8),(6631,.nested 7 8)],0x10000003208a81d010000002da759ab81000000268e284101000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de650100000023d4de65010000001d0926f6810000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,3],⟨[],[0]⟩⟩,[(34074,.height 8),(33622,.nested 6 7),(32304,.nested 7 8)],0x10000002135001a810000001d6622ac810000001acb586e8100000018fd3ba68100000016156c9c8100000016156c9c81000000115f80ca810000000d9a10b101000000024d419c010000000a2f64ad01000000006547bc01000000190395a08100000014804dac8100000014804dac810000000ffd05b8810000000c6a397d010000000182b224010000000964d53501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,5],⟨[],[0]⟩⟩,[(35639,.height 8),(32209,.nested 6 7),(32152,.nested 7 8)],0x100000022ae04d3c10000001eb260fec10000001a43c120c10000001c82ad4dc100000017a11166c100000015d52142c100000012bf757fc10000000ec43a09810000000334415a010000000a8ed29b8100000000c7871a0100000019244760c100000014a66f06c1000000102896acc10000000c911ec38100000001c8ad2e0100000008ffc46781000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,1,1,3,15,31,31,7],⟨[],[0]⟩⟩,[(35577,.height 8),(32233,.nested 6 7),(32190,.nested 7 8)],0x100000022505ed4010000001e568119010000001a3643c2410000001aa96295810000001795c2810100000015c947340100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,11],⟨[],[0]⟩⟩,[(35564,.height 8),(32224,.nested 6 7),(32212,.nested 7 8)],0x100000022016e16810000001e07ef92810000001a34d7610100000019c1a4698100000015c825e5810000001794f1c38100000012b50d50810000000ebba4c581000000032ee40f810000000a8072300100000000bfcd900100000014b28eaa01000000103290ff010000000c990f3c0100000001cc1c16010000000900d71001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,15],⟨[],[0]⟩⟩,[(35484,.height 8),(32258,.nested 6 7),(32258,.nested 7 8)],0x1000000219e2dc3410000001da6f92f4100000019afc49b4100000019afc49b4100000015b890074100000015b890074100000012a8159cc10000000eb0e108c100000003278f3ac10000000a7475570100000000b897dc01000000103916eb010000000c9e2e450100000001cd7453010000000903459f01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,31],⟨[],[0]⟩⟩,[(18742,.height 6),(18742,.height 7),(18742,.height 8),(27685,.vote 6 7),(16089,.vote 7 8)],0x1000000388dbfb60100000032451c30010000002bfc78aa010000002bfc78aa0100000025b3d5240100000025b3d524010000001f6b319e0100000019228e18010000000c91470c010000000a79108a0100000004306d04010000000c91470c0100000004306d040100000004306d0401000000000000000,0x2,3⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,0],⟨[],[0]⟩⟩,[(50296,.height 9),(4841,.nested 7 9),(44863,.nested 8 9)],0x100000039b1ee4b8100000032af70a5810000002bacf2ff810000002bacf2ff8100000024aa75598100000024aa7559810000001da7f7b38100000016a57a0d810000000fa2fc67810000001321f6c8c10000000ccc99d081000000019e011b810000000021dfe00100000038e6af0b8100000031f52155810000002b03939f810000002b03939f81000000241205e981000000241205e9810000001d20783381000000162eea7d810000000f3d5cc78100000012cd4718c10000000c88da1081000000015a415b81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,0],⟨[0],[]⟩⟩,[(47579,.height 8),(5067,.wait 6 7 6),(47355,.nested 7 8)],0x10000002feda6ad410000002949b214010000002949b2140100000022a5bd7ac100000022a5bd7ac10000001c01c8e181000000156b6d5ee10000000eb9dfaf010000001245c798c10000000c32cad0810000000156c44f41000000000cd140010000003644b3c6810000002fa727cd4100000029099bd40100000029099bd401000000226c0fdac1000000226c0fdac10000001bce83e181000000153e90fee10000000e936bef010000001225bc78c10000000c19285081000000013d21cf41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,1],⟨[],[0]⟩⟩,[(50933,.height 9),(5668,.nested 7 9),(43399,.nested 8 9)],0x1000000382e51c78100000033dc11b4c10000002ccbe8e9810000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd810000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,3],⟨[],[0]⟩⟩,[(47333,.height 9),(7848,.wait 7 8 7),(44819,.nested 8 9)],0x1000000335eacc6810000002e147787810000002a75afab8100000027f48b970100000023eae8624100000023eae862410000001d6021190100000016ea697ac1000000104a928681000000118e969fc10000000be457ce81000000030ae49e01000000008fda2c0100000027a66ccf810000002163929c410000002163929c410000001b20b8690100000014f2ede0c10000000e9b0402810000001026f531c10000000ac4a3768100000001eb304601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,5],⟨[],[0]⟩⟩,[(47327,.height 9),(7796,.wait 7 8 7),(44876,.nested 8 9)],0x1000000327e79ae010000002d347061010000002749e9df810000002a6c5be60100000023e1583001000000215f635e010000001d56547a0100000016e03cb58100000010404d0e01000000119027a0010000000be42f860100000003006dbf01000000008c3f520100000027af1f4c01000000216a3b3f010000001b2557320100000014f55f16810000000e9b8f180100000010318953010000000acbb0e20100000001e7ef1b01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,7],⟨[],[0]⟩⟩,[(47263,.height 9),(7821,.wait 7 8 7),(44916,.nested 8 9)],0x100000031fbae22810000002cb37995810000002735b9c20100000027d65b958100000023cf6aaf81000000214ce361810000001d45f27b8100000016d17765e1000000103302138100000011836c59010000000bd9b6dc0100000002f6176ec100000000864be20100000021731536810000001b2cc2f38100000014fb6dcee10000000ea01e6d810000001033aea4010000000acd1f180100000001e97faac1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,11],⟨[],[0]⟩⟩,[(47703,.height 9),(9115,.wait 7 8 7),(43183,.nested 8 9)],0x100000032e93d94d10000002d94725fd100000028732192b100000027d8b25b110000002283e7261100000024eda404910000001e63fa605100000017f2c6d8b10000001150a717d100000011914719c10000000c0c65b681000000040c6796110000000102a2f001000000209521d1c10000001a8cc9a581000000149ce795e10000000e7c194d010000000f0aafc1c10000000a071fd681000000023a7cbb41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,15],⟨[],[0]⟩⟩,[(47639,.height 9),(9126,.wait 7 8 7),(43235,.nested 8 9)],0x1000000326d5fd0610000002d1a695b6100000027c772e66100000027c772e66100000022747c716100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,31],⟨[],[0]⟩⟩,[(47423,.height 9),(9163,.wait 7 8 7),(43414,.nested 8 9)],0x100000030f018a4d10000002ba35037d1000000265687cad1000000265687cad10000002109bf5dd10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,63],⟨[],[0]⟩⟩,[(16152,.height 7),(16152,.height 8),(16152,.height 9),(29309,.vote 7 8),(22235,.vote 8 9)],0x1000000345942a8010000002eeeec5001000000298495f801000000298495f801000000241a3fa001000000241a3fa0010000001eafe94801000000194592f00100000015a95960010000000e70e640010000000ad4acb00100000009068fe801000000039c3990010000000ad4acb001000000039c399001000000039c399001000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,1,1,3,15,31,31,63,95],⟨[],[0]⟩⟩,[(39222,.height 8),(39222,.height 9),(21556,.vote 6 7)],0x10000005348dba6010000004a848ea20100000041c0419e0100000041c0419e0100000038fbf49a0100000038fbf49a010000003037a7960100000027735a92010000001d3900b8010000001d3900b80100000015eac08a010000000d2673860100000008c44d04010000000d2673860100000008c44d0401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,127],⟨[],[0]⟩⟩,[(36937,.height 8),(36937,.height 9),(26127,.vote 6 7)],0x10000004e6ebeb101000000462d315b010000003deba405010000003deba4050100000035aa16af0100000035aa16af010000002d688959010000002526fc03010000001b852c74010000001ce56ead0100000014a3e157010000000c6254010100000008418d560100000008418d5601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,1,3,15,31,31,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,95],⟨[],[0]⟩⟩,[(42251,.height 6),(50596,.height 8),(4769,.nested 6 7),(2384,.successor 7)],0x10000005767376b810000004d06d7ae8100000042a677f18100000042a677f181000000384618348100000038461834810000002de5b8778100000023eba9f741000000102a030e010000001af0ccbfe10000000ac6b678010000000ac6ba2181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,31,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 6 7)],0x100000053488ebe810000004a6a056b81000000418b7c1881000000418b7c188100000038acf2c58100000038acf2c5810000002fce69728100000026efe01f810000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,0],⟨[],[0]⟩⟩,[(51515,.height 8),(48485,.nested 7 8)],0x100000039928f4a010000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,0],⟨[0],[]⟩⟩,[(51515,.height 7),(48485,.nested 6 7)],0x10000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,1],⟨[],[0]⟩⟩,[(51473,.height 8),(48527,.nested 7 8)],0x100000036d05bef81000000326acc03c10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,3],⟨[],[0]⟩⟩,[(51387,.height 8),(48613,.nested 7 8)],0x100000034e6ea15810000002f28b874810000002b3a22e8810000002882b8c90100000024203c37c100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,5],⟨[],[0]⟩⟩,[(52753,.height 8),(47247,.nested 7 8)],0x100000035ad01c1010000002fc7bb3e0100000029397ccf610000002c86546981000000254f1e0f4100000022ab3e60c10000001e17e7b50100000016e0b15ac10000000fa97b0081000000013b0e4c01000000279a1b398100000021006c05410000001a66bcd10100000013cd0d9cc10000000d335e6881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,7],⟨[],[0]⟩⟩,[(52677,.height 8),(47323,.nested 7 8)],0x10000003524430a410000002f41292b410000002925a576e100000029cee2f701000000253e44184100000022994e17c10000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,11],⟨[],[0]⟩⟩,[(52632,.height 8),(47368,.nested 7 8)],0x100000034a50ef4010000002ec33eac010000002919e5f50100000028707f4201000000228eaefa01000000253449c6010000001dffac180100000016cb0e6a010000000f9670bc01000000012d35600100000021160ef6010000001a780bf80100000013da08fa010000000d3c05fc01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,15],⟨[],[0]⟩⟩,[(52542,.height 8),(47458,.nested 7 8)],0x10000003417280c810000002e37eaf2810000002858add8810000002858add881000000227970be81000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,1,1,3,15,31,63,31],⟨[],[0]⟩⟩,[(54717,.height 8),(45283,.nested 7 8)],0x1000000358f52e0810000002f71db9981000000295464528100000029546452810000002336ed0b810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,0],⟨[],[0]⟩⟩,[(51445,.height 9),(41796,.nested 7 9),(6759,.nested 8 9)],0x10000003c042d10a100000034e907c5610000002dcde27a210000002dcde27a2100000026b2bd2ee100000026b2bd2ee10000001f9797e3a1000000187c72986100000011614d4d21000000032b02b6a10000000cf837960100000000a55dfc010000003827236681000000315ead19410000002a9636cc010000002a9636cc0100000023cdc07ec100000023cdc07ec10000001d054a3181000000163cd3e4410000000f745d970100000001e370fc810000000bad7b9e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,0],⟨[0],[]⟩⟩,[(32148,.height 8),(35933,.nested 6 7),(31920,.nested 7 8)],0x100000021629913c10000001ce686d3c10000001ce686d3c1000000186a7493c1000000186a7493c100000013ee6253c10000000f725013c10000000bf7411d8100000000fd160a010000000a24389181000000000d0bd80100000025906443c1000000211ad7efc10000001ca54b9bc10000001ca54b9bc1000000182fbf47c1000000182fbf47c100000013ba32f3c10000000f44a69fc10000000bd01d958100000000e2fe5a010000000a0a20e181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,1],⟨[],[0]⟩⟩,[(51410,.height 9),(41902,.nested 7 9),(6688,.nested 8 9)],0x1000000393bba490100000034d86b25810000002dbe061d010000002dbe061d0100000026a3a1148100000026a3a114810000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b010000002a98a55b0100000023ceee9e8100000023ceee9e810000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,3],⟨[],[0]⟩⟩,[(51339,.height 9),(42057,.nested 7 9),(6603,.nested 8 9)],0x10000003749a34c81000000318cd13b810000002da00dfe810000002ae7f7c081000000268730ce81000000268730ce810000001f6e539e810000001855766e81000000113c993e81000000030adede810000000cf2bcff8100000000994b2a010000002aa1962c8100000023d55e918100000023d55e91810000001d0926f681000000163cef5b810000000f70b7c08100000001d8488a810000000bc026ab81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,5],⟨[],[0]⟩⟩,[(34119,.height 9),(33603,.nested 7 8),(32277,.nested 8 9)],0x10000002561abd0c1000000219184cbc10000001d4def4ce10000001f8f17ae410000001ad813b581000000190a59ce0100000016210fbcc1000000116a0bc4010000000da360b9810000000254a6eb810000000a364626810000000069666c010000001d8017924100000018fdc6cf81000000147b760cc10000000ff9254a010000000c672d75810000000181da13810000000963794e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,7],⟨[],[0]⟩⟩,[(35533,.height 9),(32308,.nested 7 8),(32159,.nested 8 9)],0x1000000271d106be1000000232474f4e10000001f058358010000001f7885c9a10000001c65ef35e10000001a99e56f6100000017874edba100000012a8ae81610000000eb123de210000000325b7bba10000000a88f8ce0100000000c10fd40100000019211310c100000014a2faa0810000001024e230410000000c8ddf770100000001c38328810000000906d92601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,11],⟨[],[0]⟩⟩,[(35558,.height 9),(32277,.nested 7 8),(32165,.nested 8 9)],0x100000026da25af2100000022e0d31d210000001f0dd885c10000001e9ad095e10000001aa17e03e10000001c6d9dc361000000178e3b51a100000012aed8dfe10000000eb65361e10000000329d496e10000000a88edd18100000000c2262601000000192420ed0100000014a5d18e410000001027822f810000000c900fc48100000001c5b71f810000000904a18581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,15],⟨[],[0]⟩⟩,[(35749,.height 9),(31982,.nested 7 8),(32268,.nested 8 9)],0x100000026dde1308100000022df17b1810000001ee04e32810000001ee04e32810000001ae184b3810000001ae184b38100000017c987ad8100000012e3f1b5810000000ee31c8801000000034e6f03010000000a7de6550100000000c72f360100000014cab0a4810000001048b247810000000cab74b50100000001ddf6660100000008ef87e901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,31],⟨[],[0]⟩⟩,[(71138,.height 7),(17480,.height 9),(11382,.nested 8 9)],0x1000000558baa16410000004ba448784100000041bce6da4100000041bce6da4100000037d5853c4100000037d5853c410000002dee239e4100000024582b10c10000001a1f60624100000005adcb054100000012a068e401000000015cee2c010000001fcd156e810000001642c1d601000000032e1aa5010000000fe68c8c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,63],⟨[],[0]⟩⟩,[(41951,.height 7),(29024,.height 8),(29024,.height 9)],0x10000006494f2f5010000005967f468010000004e3af5db010000004e3af5db01000000430df74e01000000430df74e0100000037e0f8c1010000002cb3fa34010000002186fba7010000001037eaa00100000013d4871081000000067cc4400100000013d4871081000000067cc440010000000960749a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,0],⟨[],[0]⟩⟩,[(50376,.height 10),(4908,.nested 8 10),(44716,.nested 9 10)],0x100000040daf9540100000039d6c43a0100000032d28f200100000032d28f20010000002bce5a06010000002bce5a060100000024ca24ec010000001dc5efd20100000016c1bab8010000000fbd859e01000000132914af010000000cd465aa0100000001b51b6a01000000002b07a0010000003fc347c40100000038d4967a0100000031e5e5300100000031e5e530010000002af733e6010000002af733e6010000002408829c010000001d19d15201000000162b2008010000000f3c6ebe0100000012bd819f010000000c7e566a01000000015f0c2a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,0],⟨[0],[]⟩⟩,[(47611,.height 9),(5101,.wait 7 8 7),(47287,.nested 8 9)],0x100000036a2cb59810000002ffe68e3410000002ffe68e341000000295a066d01000000295a066d0100000022b5a3f6c10000001c11418081000000157a8f7ca10000000ec87c94010000001249def5c10000000c376d5681000000016456c2c100000000128a18010000003cceac33c100000036338ec9810000002f98715f410000002f98715f4100000028fd53f50100000028fd53f5010000002262368ac10000001bc71920810000001539ac28a10000000e90de4c01000000121b85b9c10000000c12592681000000013f4292c1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,1],⟨[],[0]⟩⟩,[(50938,.height 10),(5626,.nested 8 10),(43436,.nested 9 10)],0x10000003f3da800810000003aeb3a270100000033daf5e48100000033daf5e4810000002ccab1a2010000002ccab1a20100000025ba6d5f810000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f5081000000318c8f50810000002ab1f74a010000002ab1f74a0100000023d75f43810000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,1,1,3,15,31,63,63,127,3],⟨[],[0]⟩⟩,[(50940,.height 10),(5685,.nested 8 10),(43375,.nested 9 10)],0x10000003d6ee0528100000037bd789e8100000033dff04e8100000031222138810000002ccfa10f810000002ccfa10f8100000025bf51d0810000001eaf029181000000179eb35281000000108e641381000000133a919cc10000000cf5921881000000026dc59581000000006b93100100000031904776810000002ab5c1bf810000002ab5c1bf8100000023db3c08810000001d00b651810000001626309a810000000f4baae381000000122da1f4c10000000c1e6bf88100000001969f7581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,5],⟨[],[0]⟩⟩,[(9717,.height 8),(46616,.height 10),(43667,.nested 9 10)],0x10000004240739c410000003bf4c06541000000350ce2d9210000003819b682c10000003095aea1810000002e25054d010000002911a6c041000000218d9edf010000001a0996fdc100000012858f1c8100000013f2d194c10000000d84cb2281000000037d7f5a0100000000a8be3e010000003479a02dc10000002d49f76b81000000261a4ea9410000001eeaa5e70100000017bafd24c1000000108b546281000000124cf5f9c10000000c334ea681000000022c02de01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,7],⟨[],[0]⟩⟩,[(9722,.height 8),(46572,.height 10),(43706,.nested 9 10)],0x100000041c66371010000003b7bcddf0100000034fd1e49c100000035996c5381000000308772d5010000002e163aae010000002904412f8100000021810f8a0100000019fddde481000000127aac3f0100000013eb2132810000000d7e159b01000000037448f40100000000a3fe6c010000002d537ab90100000026224849810000001ef115da0100000017bfe36a81000000108eb0fb0100000012512524810000000c3618c301000000022c4c1c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,11],⟨[],[0]⟩⟩,[(9704,.height 8),(46552,.height 10),(43743,.nested 9 10)],0x1000000414dfe84c10000003b047f44c100000034ef2552a10000003452b569010000002e09362901000000307af5cf8100000028f896bc41000000217637a90100000019f3d895c1000000127179828100000013e6f207c10000000d7a352c81000000036cbb5c0100000000a0bb76010000002d574c818100000026254b29410000001ef349d10100000017c14878c1000000108f47208100000012551d60c10000000c38be4081000000022b447001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,15],⟨[],[0]⟩⟩,[(9710,.height 8),(46507,.height 10),(43783,.nested 9 10)],0x100000040d36bbc010000003a8b0a21010000003442a886010000003442a886010000002dfa46eb010000002dfa46eb0100000028eb0e6141000000216983b50100000019e7f908c100000012666e5c8100000013df13dec10000000d73575c810000000363590401000000009bde5801000000262da5d5410000001efa0a550100000017c66ed4c10000001092d3548100000012596802c10000000c3b9aac81000000022b9c5401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,31],⟨[],[0]⟩⟩,[(11570,.height 8),(46779,.height 10),(41651,.nested 9 10)],0x100000042d878d8c10000003c531801c100000035cdb72ac100000035cdb72ac10000002f485653c10000002f485653c100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,63],⟨[],[0]⟩⟩,[(11494,.height 8),(47126,.height 10),(41379,.nested 9 10)],0x1000000421749e4010000003b8a28300100000034fd067c0100000034fd067c010000002e6fe4c8010000002e6fe4c80100000027e2c314010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,127],⟨[],[0]⟩⟩,[(33333,.height 8),(33333,.height 9),(33333,.height 10)],0x10000006ed386f64100000063a6886941000000587989dc41000000587989dc410000004d4c8b4f410000004d4c8b4f41000000421f8cc24100000036f28e35410000002bc58fa8410000002186fba7010000001a13a7490100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,191],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000737be76001000000684ee180010000005d21dba0010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,255],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000743aa38001000000690d9da0010000005de097c0010000005de097c00100000052b391e00100000052b391e00100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,383],⟨[],[0]⟩⟩,[(50000,.height 8),(50000,.height 10)],0x10000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,127,511],⟨[],[0]⟩⟩,[(100000,.height 10)],0x10000007aef40a0010000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000684ee180010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,1,1,3,15,31,63,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000327bffb381000000327bffb3810000002b5edb8b010000002b5edb8b010000002441b762810000001d24933a0100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e4010000002f63f407810000002f63f40781000000289ed12b01000000289ed12b0100000021d9ae4e810000001b148b7201000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa01000000311676c541000000311676c5410000002a164fe0810000002a164fe081000000231628fbc10000001c160217010000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000030b629734100000030b629734100000029c0b5d08100000029c0b5d08100000022cb422dc10000001bd5ce8b0100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,1],⟨[],[0]⟩⟩,[(51515,.height 9),(48485,.nested 8 9)],0x10000003df99fbb4100000039928f4a010000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,3],⟨[],[0]⟩⟩,[(51464,.height 9),(48536,.nested 8 9)],0x10000003c1a555e010000003659efc60100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c1480100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,5],⟨[],[0]⟩⟩,[(51438,.height 9),(48562,.nested 8 9)],0x10000003b2a27c581000000356a809b810000002efd2d9ac1000000326188cc810000002b4689f501000000288fda9a01000000242b8b1d810000001d108c460100000015f58d6e810000000eda8e970100000000a490e8010000002f7cfcb88100000028b446550100000021eb8ff1810000001b22d98e01000000145a232a810000000d916cc701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,7],⟨[],[0]⟩⟩,[(51387,.height 9),(48613,.nested 8 9)],0x10000003aa51bb68100000034e6ea15810000002eeec4f1e10000002f9c9f79c10000002b3a22e8810000002882b8c90100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,11],⟨[],[0]⟩⟩,[(52732,.height 9),(47268,.nested 8 9)],0x10000003bfbc4a901000000361717f501000000306ac44d810000002fc1b9280100000029dd0c74010000002c81390a01000000254a760b010000001e13b30c0100000016dcf00d010000000fa62d0e010000000138a71001000000279e9cca0100000021042d53010000001a69bddc0100000013cf4e65010000000d34deee01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,15],⟨[],[0]⟩⟩,[(52688,.height 9),(47312,.nested 8 9)],0x10000003b7bf7600100000035988cf0010000002fb52280010000002fb522800100000029d1b8100100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,31],⟨[],[0]⟩⟩,[(52542,.height 9),(47458,.nested 8 9)],0x100000039f66526810000003417280c810000002e37eaf2810000002e37eaf2810000002858add8810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,63],⟨[],[0]⟩⟩,[(54717,.height 9),(45283,.nested 8 9)],0x10000003bacca2781000000358f52e0810000002f71db99810000002f71db9981000000295464528100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de0100000050dc5bfe0100000050dc5bfe0100000045af561e0100000045af561e010000003a82503e010000002f554a5e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,3,15,31,63,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,1,5],⟨[],[0]⟩⟩,[(36850,.height 4),(31564,.vote 2 3),(21057,.nested 2 3),(10529,.successor 3)],0x100000016f1ea88c100000014977a4a8100000008d334ef010000000eb54462e100000005e219860100000005e21d2f81000000000000000,0x4,4⟩,
  ⟨⟨[0,1,1,7],⟨[],[0]⟩⟩,[(24861,.height 4),(75139,.vote 2 3)],0x100000010abac6a010000000de46503010000000855d635010000000855d63501000000058e8ece01000000000000000,0x40,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,1,3,0,0],⟨[],[0]⟩⟩,[(33558,.height 5),(34261,.nested 3 4),(32181,.nested 4 5)],0x100000018603fa98100000012c4ea98010000000d2995868100000001f2eb6381000000141173fd010000000f20c9b7410000000a301f7181000000004ecae601000000172514118100000011b12473010000000c3d34d48100000001555597810000001325134b010000000e5bce7841000000099289a581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,0],⟨[0],[]⟩⟩,[(21718,.height 4),(37908,.vote 2 3),(20437,.vote 3 4),(7121,.nested 2 3),(12817,.nested 3 4)],0x10000000eebcf18010000000befd8248100000005f7ea3d8100000007f551f48100000006a1c1dac100000004f950eee100000001fd51be0100000009f27f138100000007f530ff0100000005f7e2ea8100000001fd46c18100000003faaacf0100000002fc001b4100000001fd556781000000000000000,0xe0,6⟩,
  ⟨⟨[0,1,3,0,1],⟨[],[0]⟩⟩,[(28517,.height 5),(18242,.vote 4 5),(27522,.nested 3 4),(25719,.both 4 5)],0x10000001334f564410000000f403a5bc10000000adf54b3e1000000021d8964210000001219b1f8c10000000e2776aef100000009c910c5c1000000010c44f3610000000b954907f100000007ba85d9c10000000004ff7d610000000b88ca4e8100000007b086df01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,0,3],⟨[],[0]⟩⟩,[(27863,.height 5),(17177,.vote 4 5),(28426,.nested 3 4),(26533,.both 4 5)],0x10000001233930db10000000e134b46210000000a2acf01a1000000017aa86c61000000116e1103310000000d4f6bffb10000000968927f4100000000bbb1722100000007f7baab41000000000345882100000007f12f9b01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,0,7],⟨[],[0]⟩⟩,[(9351,.height 4),(9351,.height 5),(56277,.vote 3 4),(25022,.vote 4 5)],0x10000000ea17ac6010000000c8a693c010000000a7357b2010000000645349e010000000539abd901000000042e23140100000003229a4f010000000217118a010000000217118a01000000000000000,0x1800,5⟩,
  ⟨⟨[0,1,3,0,8],⟨[],[0]⟩⟩,[(40847,.height 5),(49727,.nested 3 4),(9426,.successor 4)],0x10000001faa318c0100000018a8323dc100000011a632ef8100000003a23453010000002d49a74fb100000024019933410000001a255866210000000705ec8e010000001bc981210100000014d720d8c10000000de4c09081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,9],⟨[],[0]⟩⟩,[(40658,.height 5),(49727,.nested 3 4),(9615,.successor 4)],0x10000001f9f60fe01000000189d61afc1000000119b626181000000039763c5010000002e4bad8a8100000023e12789410000001a0a4f032100000006f04b720100000014d720d8c10000000de4c09081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,11],⟨[],[0]⟩⟩,[(38980,.height 5),(49733,.nested 3 4),(11287,.successor 4)],0x10000001f3e553e01000000183c76e541000000113a988c810000000336dbdb010000002d31059de1000000232620d021000000191b3c026100000006309b2e010000000de52e6d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,15],⟨[],[0]⟩⟩,[(31313,.height 5),(49758,.nested 3 4),(18929,.successor 4)],0x10000001d83550a0100000016820005810000000f80ab0101000000017e00f80100000022b97c02010000001a63b0c981000000120de5910100000002c49e4001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,1],⟨[0],[]⟩⟩,[(16529,.height 4),(44264,.vote 2 3),(23176,.vote 3 4),(5178,.nested 2 3),(10854,.both 3 4)],0x10000000ad9ee5a0100000008ae5911c100000004572e8141000000061745dcc100000004d28df321000000039deaf47100000001725ff3c100000005c99e84e1000000045739368100000001726e99c1000000022b8a048100000001725c0301000000000000000,0x3c0,7⟩,
  ⟨⟨[0,1,3,0,3],⟨[0],[]⟩⟩,[(12242,.height 4),(53313,.vote 2 3),(25852,.vote 3 4),(2776,.nested 2 3),(5818,.both 3 4)],0x1000000085de1ff4100000006ebc7e74100000003d6a3b2c1000000050c2a32b100000003f11860b100000002e2428fd100000001880d924100000002539f308100000000c6888e4100000000c68e1401000000000000000,0x1f00,8⟩,
  ⟨⟨[0,1,3,0,7,1],⟨[0],[]⟩⟩,[(15329,.height 5),(34782,.vote 2 3),(18081,.vote 3 4),(16998,.vote 4 5),(5536,.wait 3 4 3),(9273,.nested 4 5)],0x10000000e3647e8410000000c2e884a81000000081f090f01000000079a676b4100000006c48cb701000000056a0b4541000000040f89d3810000000362441a01000000015a86f001000000081ee8b04100000006c46c8a81000000040f743f0100000002b4f7e7010000000207b9ed41000000015a7bf381000000015a7c5801000000000000000,0x1800,4⟩,
  ⟨⟨[0,1,3,0,7,3],⟨[0],[]⟩⟩,[(11983,.height 5),(43204,.vote 2 3),(24014,.vote 3 4),(9221,.vote 4 5),(4328,.wait 3 4 3),(7250,.nested 4 5)],0x10000000ab46213810000000985c9b90100000006592c6e0100000005bd97d20100000004e294ed01000000043b6d2d81000000032c8f230100000002a5215501000000010ed30e01000000054a7d8101000000032cb3440100000001965d8a81000000010ee90701000000010ee13601000000000000000,0x4d2000,5⟩,
  ⟨⟨[0,1,3,0,7,7],⟨[0],[]⟩⟩,[(7594,.height 5),(49559,.vote 2 3),(25340,.vote 3 4),(10121,.vote 4 5),(2841,.both 3 4),(4545,.nested 4 5)],0x100000006b490d4d100000005d55351810000000416d84ae1000000037cdeaf1100000002f4e2ac11000000026ce6a911000000020b66302100000001b4389c4100000000ae771601000000020b7308e100000000ae78042100000000ae8300a1000000000000000,0x3b6a0740400,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,1,3,0,7,8],⟨[0],[]⟩⟩,[(305,.height 4),(31242,.height 5),(49695,.nested 2 3),(18758,.successor 3)],0x10000001690205ac10000000f8d714481000000019986de010000002469c1a1010000001c0aa0e1c100000013ab80228100000002ed3ea40100000001769f520100000002ca5718010000001bf08eb00100000014f6997cc10000000dfca44981000000001173c601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,7,9],⟨[0],[]⟩⟩,[(301,.height 4),(30922,.height 5),(49699,.nested 2 3),(19078,.successor 3)],0x1000000167d19bfc10000000f7a80a281000000018687960100000023fb8cbd010000001baeb42ac10000001361db988100000002c82a74010000000164153a0100000002a5b8180100000014f69229c10000000dfc95a3810000000011392e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,7,11],⟨[0],[]⟩⟩,[(289,.height 4),(30070,.height 5),(49711,.nested 2 3),(19930,.successor 3)],0x1000000164a33f6c10000000f47dcc4810000000153b7c60100000022d60241010000001ab9d42dc1000000129da61a81000000026549f4010000000132a4fa0100000002443728010000000dfc69b1810000000010896601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,7,15],⟨[0],[]⟩⟩,[(28369,.height 5),(49603,.nested 2 3),(21763,.successor 3),(265,.slope 4 5)],0x100000015bbc0adc10000000ebead238100000000c4860f010000001f52044e0100000017a7137cc10000000ffc22ab81000000016340d30100000000c4860f01000000016ad5be01000000000f29d601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,7,23],⟨[0],[]⟩⟩,[(13269,.height 5),(45939,.vote 2 3),(19673,.vote 3 4),(4446,.nested 2 3),(11115,.wait 3 4 3),(5558,.successor 4)],0x10000000b343770a1000000097af560810000000608714041000000052bc44701000000044f239081000000037282da010000000295e5cd01000000044f1c009100000001b93a1a0100000001b942b341000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,0,7,31],⟨[0],[]⟩⟩,[(29309,.height 5),(49869,.nested 2 3),(20822,.successor 3)],0x10000001606274f410000000f073408810000000110cc6d01000000218eb5310100000019a470374100000011ba2b3d8100000002d871ef010000000101ce890100000001e5a14a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,8],⟨[0],[]⟩⟩,[(32891,.height 4),(49781,.nested 2 3),(17328,.successor 3)],0x100000016d8d6db410000000fd8002e8100000001d652d5010000002640cb91010000001d8f3a154100000014dda89981000000037a85a2010000001bd13aab0100000014dcec00410000000de89d5581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,9],⟨[0],[]⟩⟩,[(32524,.height 4),(49783,.nested 2 3),(17693,.successor 3)],0x100000016c389f9c10000000fc2be498100000001c126e90100000025c36cd7010000001d26ba5fc1000000148a07e8810000000350a2fa0100000014dd22eec10000000de8c1f481000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,11],⟨[0],[]⟩⟩,[(31445,.height 4),(49791,.nested 2 3),(18764,.successor 3)],0x1000000168498b1c10000000f83f8f3810000000182b9770100000024537f63010000001bf406bfc100000013948e1c8100000002d59cd6010000000de9547081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,0,15],⟨[0],[]⟩⟩,[(31345,.height 4),(49808,.nested 2 3),(18847,.successor 3)],0x1000000167c522a010000000f7c0fce01000000017b8b160100000022d0f1de010000001a7619ec01000000121b41fa0100000002cb242c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,1,0],⟨[],[0]⟩⟩,[(31321,.height 5),(7553,.vote 4 5),(32152,.nested 3 4),(28974,.nested 4 5)],0x100000014fe847701000000119525b3810000000c5fd6cc0100000001f538fd010000000ec946c3010000000a0848780100000000864be20100000012e554ef010000000fbf1c1c810000000accf3260100000000e8a139010000000d79890e0100000008fbb0b401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,1,0],⟨[0],[]⟩⟩,[(18929,.height 4),(37863,.vote 2 3),(25831,.vote 3 4),(6206,.nested 2 3),(11171,.nested 3 4)],0x10000000d014b31c10000000a6770d2010000000533bc128100000005c7ab2a810000000455c14a4100000001bbea94010000000852b4348100000006ef962bc10000000533b1160100000001bbe6ea810000000299d4e18100000001bbe34101000000000000000,0xe0,6⟩,
  ⟨⟨[0,1,3,1,1],⟨[],[0]⟩⟩,[(27951,.height 5),(31115,.vote 3 4),(15274,.vote 4 5),(9164,.nested 3 4),(16496,.nested 4 5)],0x1000000159c3ee20100000013341882010000000f5ce0680100000007ae7034010000000888de2c010000000666a6a101000000028f75da010000000a3dfc070100000007ae7eda01000000028f84800100000003d730c701000000028f75da01000000000000000,0x10,4⟩,
  ⟨⟨[0,1,3,1,3],⟨[],[0]⟩⟩,[(17753,.height 5),(42362,.vote 3 4),(23613,.vote 4 5),(5256,.nested 3 4),(11016,.both 4 5)],0x10000000d57ebb6810000000b98c320010000000977403f0100000004d7918301000000055741314100000003f1b40ec100000001afd303010000000467c736010000000177eb7d010000000177f03c01000000000000000,0x1c00,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,1,3,1,7,0],⟨[],[0]⟩⟩,[(23414,.height 6),(26562,.nested 3 4),(27728,.wait 4 5 4),(22296,.nested 5 6)],0x1000000107612d3010000000e411e4e8100000009fb5deb01000000016fdd24010000000bde29c68100000008042ee3010000000050391c0100000001577ce801000000003ff8f4010000000f6e0eef010000000d5916e481000000093352fb0100000000e7cb28010000000b320b468100000007780cdd01000000000820140100000000d78b0001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,1,7,0],⟨[0],[]⟩⟩,[(17349,.height 5),(26827,.vote 2 3),(10511,.vote 3 4),(28550,.vote 4 5),(6266,.wait 3 4 3),(10496,.nested 4 5)],0x10000001015b10ec10000000dc9719f010000000930f2bf8100000007a8c6020100000006209cf101000000049873e00100000003d4621a61000000018821be010000000a97a6270100000009311937c100000007a8eaa70100000004988d8581000000031060c801000000024c489601000000018830640100000001882cbd81000000000000000,0x7000,5⟩,
  ⟨⟨[0,1,3,1,7,1],⟨[],[0]⟩⟩,[(23202,.height 6),(279,.vote 4 5),(26639,.nested 3 4),(27670,.wait 4 5 4),(22211,.nested 5 6)],0x10000000eff9635810000000e0f6e524100000009cff52981000000015102d8010000000bca98028100000007f2dfbc0100000000436f2f010000000140eaf8810000000038b49a010000000d4398ecc100000009207a110100000000da3c59810000000b34c891c100000007796a984100000000055d4a8100000000cf81c481000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,1,7,3],⟨[],[0]⟩⟩,[(20552,.height 6),(28325,.vote 3 4),(13362,.vote 4 5),(17906,.vote 5 6),(7423,.wait 4 5 4),(12433,.nested 5 6)],0x10000001494205441000000125c0cac610000001026ea33210000000ae35e13410000000860ec578100000007423a2d410000000571ad0181000000048973bd5100000001d092aa010000000912c47d010000000571a6154100000002b8cb844100000001d087ad8100000001d096ba41000000000000000,0x10,3⟩,
  ⟨⟨[0,1,3,1,7,7],⟨[],[0]⟩⟩,[(8538,.height 6),(47827,.vote 3 4),(23824,.vote 4 5),(12493,.vote 5 6),(2815,.both 4 5),(4504,.nested 5 6)],0x10000000898295b8100000007a9ce93b100000006af9cff8100000004bb39d721000000039be8483100000002f82bc731000000027a91be6100000001f8ad6ef100000000e6d3cc010000000206be732100000000acea266100000000acea2661000000000000000,0x1ec180000000,6⟩,
  ⟨⟨[0,1,3,1,7,9],⟨[],[0]⟩⟩,[(213,.height 5),(35617,.height 6),(49787,.nested 3 4),(14383,.successor 4)],0x1000000187b83a481000000177a03d7c100000010794e2081000000028412d00100000020c30e7ca1000000176f6ca94100000004d7652801000000026bb2940100000004bf04ec0100000014f5f107c10000000dfb535f81000000000c301e01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,1,7,11],⟨[],[0]⟩⟩,[(203,.height 5),(34389,.height 6),(49797,.nested 3 4),(15611,.successor 4)],0x100000017ecd5c3810000001731f5cc410000001031770381000000023c1714010000001f85821141000000167193eb810000000449b7a0010000000224dbd00100000004327c5c010000000dfb2ec081000000000b9da201000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,1,7,15],⟨[],[0]⟩⟩,[(17,.height 5),(30030,.height 6),(49754,.nested 3 4),(20046,.successor 4),(153,.slope 5 6)],0x100000015d6c0e901000000161c7db1810000000f1f734f0100000001255e8a01000000194663ad810000001134eab10100000002301a3b010000000122effb01000000023288ca010000000009ba3c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,1,7,23],⟨[],[0]⟩⟩,[(18929,.height 6),(26410,.vote 3 4),(24534,.vote 4 5),(6343,.nested 3 4),(15856,.wait 4 5 4),(7928,.successor 5)],0x100000011c13d93810000000ffb9913c10000000d861d4d81000000089b25c1010000000625c521c100000004eb01e88100000003b03931010000000625a7b40100000002757b76010000000275711a01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,1,7,31],⟨[],[0]⟩⟩,[(42836,.height 6),(57164,.vote 3 4)],0x1000000264c61e0010000002182d5a4010000001cb9496801000000132630f00100000017efbd2c01000000132630f0010000000e5ca4b4010000000e5ca4b4010000000993187801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,1,9],⟨[],[0]⟩⟩,[(4977,.height 3),(53463,.height 5),(27707,.nested 3 4),(13853,.successor 4)],0x10000002a92fed281000000265d86e9c10000001d83016bc10000000d47b244010000001d83162c4100000016224f41a100000008da809c010000000d47d164c100000008da8b9881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,1,11],⟨[],[0]⟩⟩,[(7834,.height 3),(53244,.height 5),(25948,.nested 3 4),(12974,.successor 4)],0x10000002c41549801000000279aa895010000001e00ce9f010000000d8066de010000001f80d6638100000016809922810000000900449401000000090035ee01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,1,15],⟨[],[0]⟩⟩,[(31496,.height 5),(49869,.nested 3 4),(18635,.successor 4)],0x10000001687106881000000167bcc7f410000000f7cd93881000000017ef2ab010000001aa6301a41000000123ec6fe8100000002dfe98e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,0],⟨[],[0]⟩⟩,[(32604,.height 5),(10232,.vote 3 4),(27233,.vote 4 5),(10690,.nested 3 4),(19242,.nested 4 5)],0x100000018b67e850100000014880e898100000010a614878100000008f5c4970100000007777c35c100000002fc946c010000000e09a8ce810000000b5983090100000008f5d33d0100000002fc9bbf0100000002fc9bbf01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,1,3,3,0,1],⟨[0],[]⟩⟩,[(19009,.height 5),(15266,.vote 2 3),(26473,.vote 3 4),(11632,.vote 4 5),(4896,.nested 2 3),(8813,.nested 3 4),(13911,.both 4 5)],0x100000010247a72c10000000dae1ab6a1000000083547de6100000006d70b5fa1000000041aa576210000000a08041ca100000008583c879100000006d703bcf1000000036b861111000000036b817d31000000015e37276100000009fc82419100000008353e1921000000041aa26841000000036b817d31000000015e3727610000000532c137c1000000041a98a301000000015e341981000000015e307001000000000000000,0xc680,6⟩,
  ⟨⟨[0,1,3,3,0,3],⟨[0],[]⟩⟩,[(17915,.height 5),(15994,.vote 2 3),(28309,.vote 3 4),(11752,.vote 4 5),(4614,.nested 2 3),(8306,.nested 3 4),(13110,.both 4 5)],0x10000000eff86df410000000ce4913d4100000007bc5dffc10000000672419b5100000003de2f9f41000000099ac7f49100000007e8436211000000067250cdf100000003393255f10000000339200671000000014a14c1c100000007bc3e364100000003de1fba8100000003390db6f1000000014a061bc100000003de2be301000000014a138301000000014a04dd01000000000000000,0x31a00,6⟩,
  ⟨⟨[0,1,3,3,0,7],⟨[0],[]⟩⟩,[(8720,.height 4),(4845,.height 5),(22234,.vote 2 3),(41116,.vote 3 4),(19209,.vote 4 5),(3876,.nested 3 4)],0x10000000b5ebf5e0100000009beed2c01000000067f48c80100000003ca423b01000000033fa46401000000067f661401000000056a2a66010000000454eeb80100000002b5153301000000019fd9850100000001153bae01000000033f95be0100000001152d080100000001153bae01000000000000000,0x1c380000,7⟩,
  ⟨⟨[0,1,3,3,0,11],⟨[0],[]⟩⟩,[(10372,.height 4),(6324,.height 5),(21294,.vote 2 3),(40258,.vote 3 4),(12644,.vote 4 5),(5060,.nested 2 3),(4048,.nested 3 4)],0x10000000d256487010000000b4ef4660100000007114f9801000000071161e781000000043d9628010000000759c7d701000000061414ef0100000004f2932a01000000021ecb14010000000388ba1b810000000169dcb8010000000388ba1b810000000169dcb8010000000169eb5e01000000000000000,0x4d600,6⟩,
  ⟨⟨[0,1,3,3,0,15],⟨[0],[]⟩⟩,[(6121,.height 4),(6121,.height 5),(17152,.vote 2 3),(50515,.vote 3 4),(20090,.vote 4 5)],0x10000000af1f8b0010000000993b99a0100000006d73b6e0100000004c9dccd01000000041abd420100000004c9dccd01000000041abd4201000000036b9db701000000020d5ea101000000020d5ea101000000015e3f1601000000015e3f1601000000000000000,0x60c8000,6⟩,
  ⟨⟨[0,1,3,3,0,16],⟨[0],[]⟩⟩,[(32308,.height 5),(41475,.nested 2 4),(8295,.nested 3 4),(17921,.successor 4)],0x10000001924961d0100000012238a5681000000042172c9810000000d66aabb8100000001b5e12b010000002928c94c21000000209941cda10000001809ba4f2100000006eaab52210000001204fc128100000003373b12010000001e20f5d281000000172d0bdd01000000103921e78100000002514dfc810000000b9685ee81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,0,17],⟨[0],[]⟩⟩,[(32073,.height 5),(41477,.nested 2 4),(8295,.nested 3 4),(18155,.successor 4)],0x10000001916c82d810000001215c010810000000413afd6810000000d590c678100000001a84a2a0100000028d1daa8a1000000204fabe9a100000017cd7d2aa100000006c91faca100000011cf747581000000031c64f401000000172d42cb81000000103946868100000002514dfc810000000b96aa8d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,0,19],⟨[0],[]⟩⟩,[(31405,.height 5),(41480,.nested 2 4),(8296,.nested 3 4),(18819,.successor 4)],0x100000018ef92560100000011eea0320100000003ecbbea010000000d323d1a010000000181b91e0100000027dacef2010000001f7e97700100000017225fee010000000669f0ea0100000011373bf40100000002d02d3c010000001039a214010000000251604c010000000b96e17c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,0,23],⟨[0],[]⟩⟩,[(30023,.height 5),(10709,.nested 2 4),(39077,.nested 3 4),(20191,.successor 4)],0x1000000194a700e010000001249b4d8810000000c3548058100000004483e6d810000000131c940010000002680fb73810000001e73334a0100000016656b20810000000f50301d810000000649dacd8100000002329770010000000aeb013d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,0,27],⟨[0],[]⟩⟩,[(30023,.height 5),(39077,.nested 2 4),(10709,.nested 3 4),(20191,.successor 4)],0x1000000194a700e010000001249b4d88100000004483e6d810000000c354805810000000131c940010000002680fb73810000001e73334a0100000016656b20810000000649dacd810000000f50301d8100000002329770010000000aeb013d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,0,31],⟨[0],[]⟩⟩,[(30212,.height 5),(12753,.nested 2 4),(37044,.nested 3 4),(19991,.successor 4)],0x100000019c332aaa100000012c2b3e1e10000000bac7b450100000004e30dc681000000013ba81b0100000026288238610000001e0f343aa100000015f5e63ce10000000dc6de6b0100000006fd70ec810000000248d9ae01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,1],⟨[],[0]⟩⟩,[(19936,.height 5),(21497,.vote 3 4),(46971,.vote 4 5),(4142,.nested 3 4),(7455,.nested 4 5)],0x1000000102e5159810000000e29443cc10000000bd732540100000006bc8d988100000004ef08cac100000002ca2b26010000000465ad37c10000000378b0e2010000000128374c810000000128424901000000000000000,0x100,4⟩,
  ⟨⟨[0,1,3,3,3,0],⟨[],[0]⟩⟩,[(25439,.height 6),(25213,.nested 3 4),(25213,.nested 4 5),(24136,.nested 5 6)],0x1000000135a43ee610000000fd5d0cb610000000dba0a6be100000003dfca9ee10000000a22552b8100000001b0c222010000000abc66168100000001fdca978100000007a07da581000000004a8eea01000000120ac0d1610000000eab9523610000000cb51638e100000003256555e10000000942a86d81000000011ba44e0100000009dcb958810000000168acc381000000070b5fd181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,3,0],⟨[0],[]⟩⟩,[(19771,.height 5),(16503,.vote 2 3),(13887,.vote 3 4),(21764,.vote 4 5),(5358,.nested 2 3),(9644,.nested 3 4),(13073,.nested 4 5)],0x1000000112035c9c10000000ef85ac38100000008fb6ec901000000077c3948a1000000047dbeb781000000077c22654100000003be15c68100000003be1eee41000000017f433c010000000c370e1f810000000a63873bc100000008fb4dd381000000047da5150100000003be1132a1000000017f383f81000000047da51501000000017f349601000000017f3be901000000000000000,0x900,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,1,3,3,3,1],⟨[],[0]⟩⟩,[(29686,.height 6),(9804,.vote 3 4),(4321,.vote 4 5),(14034,.vote 5 6),(8045,.nested 3 4),(14481,.nested 4 5),(19630,.nested 5 6)],0x1000000193b5c310100000016767109810000001339d503810000000bf68918210000000b3d192ba100000006be4163010000000b3d192ba1000000059e8a4be1000000059e8a4be1000000023f68b0010000000e9882a1810000000c7b9af3810000000658036021000000059e9373a1000000023f70030100000006be450c81000000023f6c5981000000023f6c5981000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,3,3,3],⟨[],[0]⟩⟩,[(24811,.height 6),(18394,.vote 3 4),(13319,.vote 4 5),(8244,.vote 5 6),(6724,.nested 3 4),(12103,.nested 4 5),(16406,.nested 5 6)],0x1000000174b1d9e010000001485446d0100000012bb6cc8c10000000b458e64810000000964a76e4100000005a2c907010000000964a76e4100000004b253b72100000004b2584b0100000001e0f01e010000000b4583680100000005a2be0a8100000004b24f234100000001e0e8cb0100000005a2c9070100000001e0ec748100000001e0f01e01000000000000000,0xe,3⟩,
  ⟨⟨[0,1,3,3,3,7],⟨[],[0]⟩⟩,[(11808,.height 6),(29269,.vote 3 4),(31422,.vote 4 5),(17525,.vote 5 6),(3222,.nested 4 5),(6753,.both 5 6)],0x10000000bd8dd55710000000a8708f571000000095a7395c1000000066c4cd52100000003c7c54a710000000361bf64e1000000040036935100000002ad21e64100000001c0131ed1000000013da689a100000002b359384100000000e67251a100000000e6749501000000000000000,0x9900000,6⟩,
  ⟨⟨[0,1,3,3,3,11],⟨[],[0]⟩⟩,[(9986,.height 5),(28188,.height 6),(36819,.vote 3 4),(12725,.nested 3 4),(6362,.successor 4),(5920,.slope 5 6)],0x10000001b04fdd12100000016c0d31721000000138db136e10000000abf7971010000000e58424441000000073bf0ae010000000c716b878100000005552a6c0100000008e363b1e1000000038e260c0100000008e363b1e1000000038e260c01000000038e29b581000000000000000,0x1880,5⟩,
  ⟨⟨[0,1,3,3,3,15],⟨[],[0]⟩⟩,[(21504,.height 6),(76354,.vote 3 4),(2142,.wait 5 6 5)],0x1000000116fb26d810000000f08766d810000000ca6fa01c100000007cd02d94100000007cd02d94100000005600745010000000ad1c19e01000000067dda9201000000067dda92010000000453e70c010000000086101c81000000000000000,0x100000,5⟩,
  ⟨⟨[0,1,3,3,3,19],⟨[],[0]⟩⟩,[(20013,.height 3),(39564,.height 6),(6076,.gap 3 5),(20872,.nested 4 5),(13474,.successor 5)],0x10000002b4d04e48100000024a481e9810000002012c73a81000000137045c80100000013702fcf0100000008bf529a010000001a3de1d5010000000e943456010000000e9422068100000005d4e1bc010000000e9422068100000005d4e1bc0100000005d4d31601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,3,23],⟨[],[0]⟩⟩,[(62,.height 4),(53841,.height 6),(30731,.nested 4 5),(15366,.successor 5)],0x10000002bdf531dc100000025d925c0c10000002266667a010000001caaa7adc100000011332f93810000000ce66499010000001caa9696c1000000157ff250a10000000ce655f30100000008998ea2010000000899999e81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,3,27],⟨[],[0]⟩⟩,[(16261,.height 3),(50000,.height 6),(22493,.gap 3 5),(11246,.successor 5)],0x10000003033b12e8100000028cbf31f8100000022a5f53a810000001152f8c8810000001cdfac11010000000cfe39ac010000001cdfbd28010000000cfe48520100000015a7cdde0100000008a9858c0100000008a9858c01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,3,31],⟨[],[0]⟩⟩,[(57576,.height 6),(28282,.gap 3 5),(14141,.successor 5)],0x10000002d0ad68801000000269b93500100000021c0e3df01000000136abdc4010000001b51a0a7010000000e900e53010000001b51a0a7010000000e900e530100000014e25d6f0100000009b55ee201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0],⟨[],[0]⟩⟩,[(47275,.height 6),(7840,.wait 4 5 4),(44885,.nested 5 6)],0x100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,1],⟨[0],[]⟩⟩,[(21943,.height 6),(30514,.vote 4 5),(2862,.vote 4 6),(11582,.vote 5 6),(6299,.wait 3 4 3),(10551,.nested 4 5),(16247,.both 5 6)],0x100000012dc9d78c10000000fe9edabc10000000d1723ed710000000b8ce61801000000093d860f6100000007b34457b1000000049ec5fe210000000d4e515ce10000000b542f9251000000095dcfbd510000000768ec32b100000005c5ea4a51000000045470755100000003d99f5941000000018a41ff610000000bee747b9100000009c0e5ae4100000007b33cefa10000000628ff1a31000000049ec0114100000003d99f5941000000018a41ff61000000068a8d7dc100000005221fb02100000003d997f131000000024f5a1bc1000000018a3c1281000000018a3d7b41000000000000000,0x39a000,6⟩,
  ⟨⟨[0,1,3,3,7,0,3],⟨[0],[]⟩⟩,[(21198,.height 6),(32756,.vote 4 5),(14072,.vote 5 6),(6085,.wait 3 4 3),(10193,.nested 4 5),(15696,.both 5 6)],0x100000011f6a4a9410000000f5f9665e10000000ca554ced10000000b287de14100000008ed2fc38100000007704741f100000004769388010000000c11478b110000000a0755fd51000000082eba87f100000006b1d6f26100000004f58727c100000003b824476100000003b81b8b71000000017cd6f601000000096c3a8de100000007706471d100000005f38d84410000000476aae18100000003b82ddaf1000000017ce59c0100000004f589b9e100000003b8266bd1000000023b4f7e41000000017cdfa981000000017cd8acc1000000000000000,0x41da000,6⟩,
  ⟨⟨[0,1,3,3,7,0,7],⟨[0],[]⟩⟩,[(19533,.height 6),(37957,.vote 4 5),(13099,.vote 5 6),(5778,.both 3 4),(9244,.nested 4 5),(14389,.both 5 6)],0x1000000107341cde10000000df03002710000000bc88519610000000a10c4d14100000008514463e100000006ee706c810000000428a186610000000b74ddb33100000009971a923100000007c57de9d1000000063cf64ef10000000485320781000000037726bd310000000377390cb10000000162dba02100000006ee8468f10000000428b1838100000003774b5c310000000162ea462100000003773ab9a10000000162dcf7410000000162eb9d41000000000000000,0x473400000,6⟩,
  ⟨⟨[0,1,3,3,7,0,11],⟨[0],[]⟩⟩,[(17019,.height 6),(2635,.vote 3 4),(46521,.vote 4 5),(15880,.vote 5 6),(766,.wait 3 4 3),(5779,.nested 4 5),(11399,.both 5 6)],0x10000000e947cc6510000000c6e520ea10000000a440ad6710000000ad364540100000008a91d4961000000050d52731100000004548f34210000000943cef35100000007d45884110000000666f05511000000051b1d9c4100000004cfb98151000000039bcb44d1000000022a47f531000000017185116100000005c612973100000004548e15410000000171851161000000022a45ebc1000000017183f281000000000000000,0xed380000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,1,3,3,7,0,15],⟨[0],[]⟩⟩,[(11199,.height 5),(6221,.height 6),(6874,.vote 3 4),(51668,.vote 4 5),(19061,.vote 5 6),(4977,.nested 4 5)],0x10000000f233dc4810000000d0d40b7c10000000b3beeb5610000000a6ded96410000000857f0898100000004ddf26701000000042bf67001000000095c3e1c4100000007f844598100000006944a96c100000005673ff04100000004ddea29a10000000379f066e10000000215f3e5010000000163f7ee01000000042c08bf8100000001640694010000000163fb9781000000000000000,0x1ed38000000000,7⟩,
  ⟨⟨[0,1,3,3,7,0,23],⟨[0],[]⟩⟩,[(9631,.height 5),(5562,.height 6),(5190,.vote 3 4),(51004,.vote 4 5),(19460,.vote 5 6),(5085,.wait 3 4 3),(4068,.nested 4 5)],0x10000000ce7fe5bc10000000b25de3a2100000009e24216710000000775b4470100000006376a580100000006375edcf100000003bad67a01000000074c9e8061000000061c018b6100000004f90a0ac10000000459e8bcc1000000027c85380100000001dd63ea01000000031ba60771000000013e429c01000000031bb856f1000000013e514201000000013e4236c1000000000000000,0x38000000000,6⟩,
  ⟨⟨[0,1,3,3,7,0,31],⟨[0],[]⟩⟩,[(6316,.height 5),(6316,.height 6),(5498,.vote 3 4),(57894,.vote 4 5),(23977,.vote 5 6)],0x10000000be888ce010000000a7f214601000000096460050100000008786d3001000000070f05a80100000004f0ea5c01000000043c369801000000058e36ea0100000004d98326010000000424cf6201000000038782d40100000002d2cf1001000000021e1b4c01000000021e1b4c0100000001696788010000000169678801000000000000000,0xed38000000000000,6⟩,
  ⟨⟨[0,1,3,3,7,0,32],⟨[0],[]⟩⟩,[(29056,.height 6),(6408,.nested 3 5),(43251,.nested 4 5),(21286,.successor 5)],0x10000001f04bd97010000001801416cc100000010fdc5428100000013605594c10000000d4204688100000002f6ccee0100000001056210010000002b6fe6f24100000023a1a80b010000001bd36923c100000014052a3c810000001677d617c10000000f8ec22e810000000468ac6e0100000001bc9a5c01000000247a0e9a410000001d8a1ce101000000169a2b27c10000000faa396e8100000012205431c10000000c158d768100000001ca55fc01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,33],⟨[0],[]⟩⟩,[(28900,.height 6),(6408,.nested 3 5),(43252,.nested 4 5),(21440,.successor 5)],0x10000001efb53ec0100000017f7e4930100000010f4753a01000000135724ad010000000d38e0520100000002ed96880100000000fc579c010000002b2d8fea010000002368265d010000001ba2bcd00100000013dd534301000000164b9905010000000f6b5a7601000000045280290100000001aadd58010000001d8a418001000000169a469f010000000faa4bbe0100000012206fa9010000000c159fc60100000001ca55fc01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,35],⟨[0],[]⟩⟩,[(32265,.height 6),(9030,.nested 3 5),(40633,.nested 4 5),(18072,.successor 5)],0x100000020768e710100000019732f92c1000000126fd0b48100000012fdedee410000000d3d7f2e81000000046912f80100000001bca1af0100000031bd44cc0100000029371dd0c100000020b0f6d581000000182acfda4100000018f5c5dc4100000011b28eff81000000071e81e3c1000000032c21460100000017562345c100000010660ced81000000110772ad410000000b5a4c73810000000285e03d01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,39],⟨[0],[]⟩⟩,[(31173,.height 6),(8757,.nested 3 5),(40913,.nested 4 5),(19158,.successor 5)],0x10000002022be2481000000191f7e6701000000121c3ea98100000012dbcc23410000000d11b920810000000415bf2e81000000017d931b010000002fd2c3a4e1000000278aacb9610000001f4295cde100000016fa7ee26100000017dc3f8c4100000010cd555b81000000066a510b6100000002af80fa0100000010530652810000000b6e5367810000000272597581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,43],⟨[0],[]⟩⟩,[(30649,.height 6),(11399,.nested 3 5),(38280,.nested 4 5),(19672,.successor 5)],0x100000020bef4608100000019bbed664100000012b8e66c0100000011a0e44b010000000c3586470100000004b2d87781000000015eca3f010000002fb30da9c1000000278856e2810000001f5da01b410000001732e95401000000162d4559010000000f9a37880100000006dd7bc58100000002741be601000000100aff9a010000000ab1ffbc01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,47],⟨[0],[]⟩⟩,[(33796,.height 6),(10433,.nested 3 5),(39248,.nested 4 5),(16523,.successor 5)],0x1000000212d5c89810000001a2a608bc10000001327648e0100000012bc4e01010000000d2e6efb0100000005216c92810000000212b0ef01000000350f5b7a410000002c30711b81000000235186bcc10000001a729c5e0100000019f24ee881000000128881818100000008b4c7a08100000003dc5e76010000000af73c5801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,55],⟨[0],[]⟩⟩,[(27557,.height 6),(7429,.nested 3 5),(42260,.nested 4 5),(22755,.successor 5)],0x10000001eef69628100000017ec9203c100000010e9baa50100000012988368010000000c9f5a900100000002e40be78100000000ad08e001000000290a72e10100000021900b99410000001a15a45181000000129b3d09c100000013db8d29010000000d6ad4680100000003efab8fe10000000112c5cc0100000002135d0d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,0,63],⟨[0],[]⟩⟩,[(28568,.height 6),(10068,.nested 3 5),(39624,.nested 4 5),(21741,.successor 5)],0x10000001fe528c30100000018e261df0100000011df9afb0100000011b6c752010000000c1c0fb90100000003da0d330100000000e6a087010000002ba0515b0100000023ebdf11010000001c376cc701000000146819628100000013a87b6e010000000d5c186f01000000051a15e9010000000186a4e201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,1],⟨[],[0]⟩⟩,[(37344,.height 6),(26578,.vote 5 6),(13487,.wait 4 5 4),(22592,.nested 5 6)],0x10000001d16d3e641000000198bff764100000014e22e6061000000107ca889510000000d308cf90100000009e467e601000000083e4bd9d1000000034c1dc0010000000e019756410000000afdd52061000000083e5e295100000004f2429901000000034c2c6601000000034c1eee41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,3,0],⟨[],[0]⟩⟩,[(30383,.height 7),(5821,.wait 4 5 4),(33654,.nested 5 6),(30142,.nested 6 7)],0x10000001a3a9d5cf100000015fdc1f97100000012c13bfed10000000d840b32710000000e96e4d0010000000a0fdd63010000000309a999b10000000101ce89010000000fe622b4610000000b1c0ee6810000000c4989918100000008359f23010000000187e74ac1000000000dca460100000019f5a9fef100000015bfb3be71000000128a12e6d10000000d53c73d710000000e66a0db0100000009e67e910100000002e72feab100000000e639fd010000000fb5debf610000000af2b014810000000c270fe281000000081a0a9701000000016c52bec1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,3,0],⟨[0],[]⟩⟩,[(24104,.height 6),(20225,.vote 4 5),(3582,.vote 4 6),(16466,.vote 5 6),(7285,.wait 3 4 3),(12202,.nested 4 5),(16136,.nested 5 6)],0x100000015217d18c1000000126747a3a10000000f236a51310000000d5b73a3810000000aaf912d0100000008e7afd8f10000000557cc40010000000ae48d9ed1000000089d67bba100000006bcafc681000000050d84bf410000000473daf8f100000001c7eec0010000000f5edc36c10000000d1dcab8c10000000b478ca3a100000008e7a6b131000000071fb003810000000557c4ed010000000473daf8f100000001c7eec00100000005efc063a10000000473d1d13100000002abdb238100000001c7e76d0100000001c7f3a0c1000000000000000,0x3500,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,1,3,3,7,3,1],⟨[],[0]⟩⟩,[(31024,.height 7),(6833,.wait 4 5 4),(32370,.nested 5 6),(29773,.nested 6 7)],0x100000019ecc64a11000000174a1fb7d100000013f76ec1710000000eb1029c510000000ef63e9a410000000a85a7320100000004242a521100000001a4786181000000106e2350e10000000bb25e2a810000000bf9666e810000000813760501000000023ad3ddc1000000004795320100000016080056d100000012d919f9710000000db6786d510000000dfbb46b4100000009aee79c01000000037135551100000001154dfd810000000f739921e10000000adb9e94810000000b4671718100000007844ba10100000001aba979c1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,3,3],⟨[],[0]⟩⟩,[(29880,.height 7),(4315,.vote 6 7),(6575,.wait 4 5 4),(31148,.nested 5 6),(28082,.nested 6 7)],0x10000001843659bd100000014ec85f3d1000000134ef0c4710000000e3ec6a3d10000000e7743e3810000000a34db9a01000000041e72629100000001b00b070100000010465af9a10000000ba75478810000000bdaafe20100000008096b380100000002694776410000000066e1e40100000011b36934710000000cd6b005d10000000d0f2d4581000000090035ee01000000031d3da89100000000e2473f010000000ede445ba10000000a72aecc810000000ad97b2801000000073ba77001000000019b83ae41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,3,7],⟨[],[0]⟩⟩,[(24091,.height 6),(9673,.height 7),(29329,.vote 5 6),(13479,.vote 6 7),(9011,.both 4 5),(14417,.nested 5 6)],0x10000001d3d4b8f2100000019774ca321000000162b5eec510000001260d40a91000000101168a7b10000000cf90cd8610000000acf8fa391000000067c89a8010000000c891e491100000009bab596e1000000076b4912c10000000567b3c1710000000567c17d1100000002297e56010000000acf99dd91000000067c91d6610000000567d3cc9100000002298cfc010000000567b96791000000022977de61000000022982dae1000000000000000,0xa0,4⟩,
  ⟨⟨[0,1,3,3,7,3,11],⟨[],[0]⟩⟩,[(21103,.height 6),(13843,.height 7),(43173,.vote 5 6),(10445,.vote 6 7),(50,.successor 4),(10027,.nested 5 6),(1359,.both 6 7)],0x10000001ded54c6710000001a0584a0710000001669b643e10000001235e45471000000150317850100000010cf466a6100000009ce4075910000000867a435210000000c23d5ea110000000956a51e010000000956a282d10000000700fa22110000000433cc713100000002cd31da610000000b34e908b10000000867b0db4100000002cd4080610000000433c7c7c100000002cd2fda81000000000000000,0xac00,5⟩,
  ⟨⟨[0,1,3,3,7,3,15],⟨[],[0]⟩⟩,[(17052,.height 6),(15301,.height 7),(43769,.vote 5 6),(10642,.vote 6 7),(137,.successor 4),(9362,.nested 5 6),(3737,.both 6 7)],0x10000001bd90cb991000000183b6c469100000014ec89516100000011002b6091000000138e2a93a10000000fb17f362100000009276f7ef100000007d8b985e10000000b7f0849f100000008b7f163410000000917e0ebb10000000689ff248100000003ec52f451000000029d932ca100000007d8c5b041000000029d932ca1000000029d9f5701000000000000000,0x4600,5⟩,
  ⟨⟨[0,1,3,3,7,3,23],⟨[],[0]⟩⟩,[(6027,.height 6),(17772,.height 7),(11983,.vote 4 5),(32989,.vote 5 6),(7637,.vote 6 7),(8241,.wait 4 5 4),(6593,.nested 5 6),(8758,.wait 6 7 6)],0x10000001717044661000000146e1f3161000000122200c441000000101e3994410000000c16a94a810000000a12e21a810000000a12e40951000000060b53ba81000000080f2d4d81000000070d46f6c100000004079786410000000305b12f81000000050976a5310000000203c9040100000005096d7f510000000203c1b2810000000203c919c1000000000000000,0x80,4⟩,
  ⟨⟨[0,1,3,3,7,3,31],⟨[],[0]⟩⟩,[(19200,.height 7),(54089,.vote 5 6),(17541,.vote 6 7),(9170,.wait 6 7 6)],0x100000012c4885501000000109f3755010000000e92823ac10000000c549555010000000d738c50c10000000b359f6b0100000007d8bb898100000006b9c59f81000000059acd9201000000047bd7a801000000047bd7a801000000035ce1be01000000035ce1be01000000023debd401000000023dedf781000000000000000,0x12000000,4⟩,
  ⟨⟨[0,1,3,3,7,3,35],⟨[],[0]⟩⟩,[(35042,.height 7),(10824,.gap 4 6),(38965,.nested 5 6),(15169,.successor 6)],0x10000001dfa64c6810000001a0fd5808100000018edf65941000000123ab6f48100000012c96dfd410000000d4bdbf08100000004d4382b010000000250b7d70100000021e143d5c100000019358e4a610000001a9f33c5c100000013292b926100000008939edb8100000004712466010000001660e068410000000fb9b3d58100000010547db0410000000ae2fe7581000000026b5ab001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,3,39],⟨[],[0]⟩⟩,[(33768,.height 7),(10619,.gap 4 6),(39176,.nested 5 6),(16436,.successor 6)],0x10000001d39bf26010000001973a2ee01000000189bf8f80100000011e76a7e010000001295825d010000000d10c3c401000000047e4d8a010000000207469201000000210e138101000000187559460100000019ef343b01000000128649e10100000007cf36188100000003dfbeb8010000000fb15580010000000af215fc01000000025f9fc201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,3,43],⟨[],[0]⟩⟩,[(29174,.height 5),(51602,.height 7),(12816,.nested 5 6),(6408,.successor 6)],0x1000000437d2538010000003a7620200100000032821b6c01000000286815f0010000002bc617c40100000021ac12480100000014340af8010000000f27083a010000002bc617c40100000021ac12480100000021ac12480100000019410db6010000000f27083a010000000a1a057c010000000f27083a010000000a1a057c01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,3,47],⟨[],[0]⟩⟩,[(30516,.height 5),(51499,.height 7),(11990,.nested 5 6),(5995,.successor 6)],0x1000000442e6a14010000003b03f2470100000032dac1838100000028af02ad010000002cc07b9e8100000021e728038100000014578500010000000f41a3c0010000002cc07b9e8100000021e728038100000023991beec1000000196d5d18410000000f41a3c0010000000a2bc280010000000a2bbb2d01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,3,55],⟨[],[0]⟩⟩,[(31037,.height 7),(12251,.gap 4 6),(37571,.nested 5 6),(19140,.successor 6)],0x10000001bf28bb881000000187a91f1810000001832ec44c1000000118a9e63810000001146170dc10000000bfc4a2d81000000043a02a1010000000168b06d010000001d477547c1000000153ab9ac4100000015106f41c10000000e7c6a3f8100000006bf33160100000002a8c0760100000002bd020201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,3,63],⟨[],[0]⟩⟩,[(79187,.height 7),(13875,.nested 5 6),(6938,.successor 6)],0x1000000496213d701000000408884ee0100000038d8b355410000002e3003a1c10000002f7ad1e9410000002524d5c7a1000000204c503b8100000018393d17010000002f7abbf0410000002524c37821000000261cde2dc10000001c1999478100000018392e710100000010261ef601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,0],⟨[],[0]⟩⟩,[(33655,.height 7),(6835,.gap 4 6),(27582,.nested 5 6),(31928,.nested 6 7)],0x10000001c7251ae8100000017cb132f810000001323d4b0810000000f41de58010000000e70501a810000000b51e6cb010000000468d10d0100000001fff392010000000beb7b3301000000087a753501000000024cbdc6010000000062d1da010000001a84386c81000000160e62da8100000011988d48810000000de7ffdd010000000d16719f810000000a29713d010000000371c46c01000000013a4fde010000000ac305a50100000007b4d1810100000001871a1201000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,1,3,3,7,7,0],⟨[0],[]⟩⟩,[(21278,.height 6),(13950,.vote 4 5),(33383,.vote 5 6),(6624,.both 3 4),(10598,.nested 4 5),(14167,.nested 5 6)],0x10000001253406cc10000000f9b150b810000000d82838a810000000b3827d4c100000009894d980100000007f27220a100000004c4ab74810000000726f5b68100000003f930f3c100000003f93a1b810000000196e50a010000000d26e082010000000b2c39bfc1000000093f80e38100000007f261e78100000005a80631c100000004c49e7a0100000003f93587a10000000196e1608100000003f92e76410000000196dbb9010000000196e30c01000000000000000,0x220000,4⟩,
  ⟨⟨[0,1,3,3,7,7,1],⟨[],[0]⟩⟩,[(33565,.height 7),(6846,.gap 4 6),(27630,.nested 5 6),(31959,.nested 6 7)],0x10000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,3],⟨[],[0]⟩⟩,[(7060,.height 4),(29168,.height 7),(15479,.vote 5 6),(14863,.vote 6 7),(3717,.both 4 5),(11596,.nested 5 6),(18117,.nested 6 7)],0x10000002041da9ba10000001c355ccfa100000018b245347100000014fec4889100000011d0f845d10000000ed1fc3f210000000c599b06010000000768fca9810000000b1d7e4461000000062cdf5c21000000062ccd0ca1000000027857e2010000000ed0e5ac710000000c5990f191000000092bc4aed10000000768f49921000000062cbf510100000002784ce581000000062cd0b3d100000002785ace2100000002784c2821000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,3,7,7,7],⟨[],[0]⟩⟩,[(20151,.height 7),(18288,.vote 4 5),(19810,.vote 5 6),(12023,.vote 6 7),(6273,.both 4 5),(10037,.nested 5 6),(13417,.nested 6 7)],0x100000012ef60b1a100000010aeda5ca10000000e7b84f9710000000f0d4ef86100000009e0166bd10000000907fb6a210000000786a2aae10000000483fb65810000000786a9a4d100000003c35438e100000003c34fa5010000000181529401000000090804a861000000048403ae2100000003c35438e10000000181563d81000000048401efe1000000018157332100000001815389a1000000000000000,0x8800,5⟩,
  ⟨⟨[0,1,3,3,7,7,11,0],⟨[],[0]⟩⟩,[(34568,.height 8),(28962,.gap 5 7),(3333,.both 6 7),(33137,.nested 7 8)],0x10000001de88bf281000000191e88b1c100000014548571010000000f918471510000001295b89e810000000dc9ffe65100000005ef796db1000000046ae7bcb10000000cb85641d10000000b82831b8100000003e306fe5100000002bbfda3a10000000cbc0123b100000008fe1acac100000001664514a1000000071cfbe0010000000051e1ea010000001c26316b8100000017851f1fc100000012e40cd4010000000e49fcc95100000011586b76010000000cb5a3b2d100000004f9d3afb1000000039e32f3b10000000b99bf8ed10000000aa9abab410000000316523551000000021839cfa10000000ba7a4f0310000000812af8c4100000000ccbbc0210000000679380c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,11,0],⟨[0],[]⟩⟩,[(23008,.height 7),(10406,.vote 4 5),(6602,.vote 5 6),(25529,.vote 6 7),(459,.successor 3),(5953,.nested 4 5),(12477,.both 5 6),(15567,.nested 6 7)],0x10000001749d08a01000000145556b3c1000000118b6a3ed100000011f0d43b410000000f5328c9610000000b456b0cb1000000096c2225710000000a888cbe410000000850d1e56100000006a70fb65100000004fd43a1a100000009e80e1d110000000850e9dfb1000000042872a5e100000004287622e100000001a9c706010000001110d6c3810000000ee41e9f410000000cc4884c010000000acf7f5a110000000bef7d492100000009fa7b3aa100000005d22968f100000004fd331061000000058b37ac410000000428605661000000027e9e275100000001a9b595a1000000061d81bd7100000004fd5a79c100000001a9c7e52100000001a9caaf81000000000000000,0x20000,4⟩,
  ⟨⟨[0,1,3,3,7,7,11,1],⟨[],[0]⟩⟩,[(34528,.height 8),(28895,.gap 5 7),(3429,.both 6 7),(33147,.nested 7 8)],0x10000001c0803560100000019193eae4100000014504e16010000000f8e936cd100000012974711010000000dcce16f1100000005ee465e31000000046a72c4f10000000ca854c4510000000b75e4524100000003daa911d100000002b5ba74a10000000cbe32e0b100000009011a04c1000000016a1090a100000007136d9601000000004f057e01000000178e23384100000012ecb55f010000000e527d74d10000001161cce0810000000cbee9fd91000000050135e43100000003a4e509f10000000b93c18b510000000aa4c18b4100000003151b56d10000000217af78a10000000bb03b6f31000000081aa5524100000000d2a15c210000000675629a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,11,3],⟨[],[0]⟩⟩,[(26042,.height 8),(2327,.vote 7 8),(21766,.nested 5 6),(25345,.both 6 7),(24520,.nested 7 8)],0x10000001609013781000000131fefe98100000010e64011810000000e1ec803d10000001099db04d10000000d9d16fd51000000054bed0f31000000045fa415110000000a71d277d10000000a4e63f44100000002d65a38d1000000024853c1a10000000bb88e9ef10000000988dd8c4100000001e5908da100000006c3013501000000005716ec010000000f5e58eb810000000cc26c53d10000000f3d7f54d10000000c6c46c3510000000446a84b310000000385eac7110000000941023dd100000009491f304100000001fca0ead1000000019a25e9a10000000a87be64f1000000088398c841000000013762b5a10000000614d35d01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,11,7],⟨[],[0]⟩⟩,[(17361,.height 6),(9645,.height 7),(9645,.height 8),(22600,.vote 5 6),(15949,.vote 6 7),(17084,.vote 7 8),(7716,.nested 5 6)],0x100000023c96562010000001fb0cd71010000001b9835800100000017b6cdfa010000001970515201000000158ee9cc010000000f173d42010000000cef5914010000000da74fce010000000ac774e601000000089f90b8010000000677ac8a010000000d94ea55010000000ac774e6010000000563ba73010000000563ba73010000000227e42e010000000e034b2b010000000cef591401000000078b9ea1010000000677ac8a01000000072fa344010000000563ba7301000000033bd645010000000227e42e010000000677ac8a010000000227e42e010000000227e42e01000000000000000,0x220,4⟩,
  ⟨⟨[0,1,3,3,7,7,11,11],⟨[],[0]⟩⟩,[(11229,.height 5),(4087,.height 6),(25144,.height 8),(13787,.vote 3 4),(11713,.vote 5 6),(6210,.vote 7 8),(7261,.nested 3 4),(6653,.both 6 7),(13915,.nested 7 8)],0x100000021d82cc5410000001d529ae1410000001900f847010000001351c82b110000001a9b9415c100000013dd8810d10000000c560763d10000000c55f240210000000c560774b10000000c55f259710000000750ea32b10000000750e1028100000012229b91d10000000c8ca45bd10000000646522de100000006465243010000000282874e010000001222abf3410000000c8cb2025100000006465fd47100000006465fe98100000002829239a10000000bf57aea31000000078795c8410000000282873d210000000282874e01000000000000000,0x121000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,1,3,3,7,7,11,15],⟨[],[0]⟩⟩,[(17298,.height 6),(9610,.height 7),(9610,.height 8),(25662,.vote 5 6),(20679,.vote 6 7),(9453,.vote 7 8),(7688,.nested 5 6)],0x100000023a826a4010000001f935cd2010000001b7e93000100000017a0c65401000000194b35cf01000000156d6923010000000f093864010000000ce354e8010000000d9aa0bc010000000abd716c0100000008978df0010000000671aa74010000000d884c5a010000000abd716c01000000055eb8b601000000055eb8b6010000000225e37c010000000ce354e8010000000671aa7401000000055eb8b6010000000225e37c010000000671aa74010000000225e37c010000000225e37c01000000000000000,0x142,4⟩,
  ⟨⟨[0,1,3,3,7,7,11,23],⟨[],[0]⟩⟩,[(11042,.height 7),(5820,.height 8),(508,.vote 4 5),(33067,.vote 5 6),(25929,.vote 6 7),(18013,.vote 7 8),(199,.successor 4),(5422,.both 6 7)],0x100000012c994f08100000010e727f6810000000f0a6c81810000000d2db4d5e10000000d91ea88c10000000bb52f13c1000000091b10152100000007ce1cdc4100000005da886461000000048d8d98c1000000053405706100000003e70aa4c1000000066a66998100000005342a8ee10000000340983b7100000001f388dc01000000014d05e801000000048d7b692100000003e70b244100000001f376ac61000000014cfed4c1000000014d0d7ac1000000000000000,0x1120000000000,5⟩,
  ⟨⟨[0,1,3,3,7,7,11,31],⟨[],[0]⟩⟩,[(12040,.height 7),(6462,.height 8),(33306,.vote 5 6),(27789,.vote 6 7),(14383,.vote 7 8),(6020,.both 6 7)],0x1000000144d28c101000000123bd00f01000000102a775d010000000e25c76a410000000f114ef2810000000cfff6408100000009e9c487c100000008aaa1df810000000666a2bf41000000050e2e988100000005adc1a54100000004554d7e81000000071f8e2d0100000005c71a0641000000039c6e1d21000000022aa34e010000000171c2340100000004555b43810000000171c916810000000171c91681000000000000000,0x44800000,5⟩,
  ⟨⟨[0,1,3,3,7,7,11,39],⟨[],[0]⟩⟩,[(24486,.height 7),(34280,.height 8),(11851,.vote 5 6),(19589,.nested 5 6),(9794,.successor 6)],0x1000000362ebb97c10000002f9d6c8dc1000000290c1d83c1000000256608c24100000021914ad0010000001e19ecfae100000017b75b9401000000123e4461010000001e1a1199e100000018a0f8e041000000123e5578010000000daec01a0100000015583065c10000001327c01b81000000083597d0010000000daec4ade1000000057919a401000000123e5af6410000000daec4ade10000000835a67601000000057919a40100000005791d4d81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,11,47],⟨[],[0]⟩⟩,[(24778,.height 7),(34689,.height 8),(10799,.vote 5 6),(19822,.nested 5 6),(9911,.successor 6)],0x100000036d4400781000000302ee2b681000000298985658100000025d850bd8100000021f7dc23010000001e75e94241000000185e5b88010000001276074801000000208993374100000018ec18718100000013625472010000000dd885760100000015996d728100000013624d1f01000000084eb67a010000000dd87c4e410000000589cefc010000000dd87c4e410000000589cefc010000000589c7a901000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,11,55],⟨[],[0]⟩⟩,[(18241,.height 7),(25192,.height 8),(53091,.vote 5 6),(3476,.slope 7 8)],0x100000026d4f05f0100000021fa4f94010000001d1faec90100000019e34d5b0100000018450dfe0100000014a11e8d8100000013e69fa2010000000f8855e50100000013e69fa2010000000f8855e5010000000ee29b23010000000b29f285810000000e8fcc68010000000c227fac010000000747e634010000000747e6340100000004da9978010000000747fc2d0100000004daa81e01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,11,63],⟨[],[0]⟩⟩,[(18422,.height 7),(26044,.height 8),(51724,.vote 5 6),(3811,.slope 7 8)],0x100000027c175b00100000022c946fa010000001dd11844010000001a80f9200100000018d8e98e01000000151ec6858100000015038922010000000fdae2b50100000015038922010000000fdae2b50100000010540dfe810000000b5bdf48810000000ee88c22010000000c6c74c7010000000774461101000000077446110100000004f82eb60100000004f82eb601000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,11,75],⟨[],[0]⟩⟩,[(28076,.height 5),(9800,.height 6),(44474,.height 8),(626,.successor 4),(17024,.both 6 7)],0x100000042f490920100000039c0832801000000309e5eb401000000277c34dc010000002d7b00fc010000002458dc88010000001aef2c7e01000000175c7e68010000001aef374601000000175c8e94010000000e622c36010000000b3ee40e010000002af7b4f38100000021bcbc5601000000144520b30100000014452e2d0100000009f0d29c0100000015af276e010000000fb0405a0100000006467ac0010000000646858801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,11,79],⟨[],[0]⟩⟩,[(28267,.height 5),(10655,.height 6),(44070,.height 8),(603,.successor 4),(16406,.both 6 7)],0x1000000435d93b1b10000003a172821b100000030e1fd12b100000027acd0d9910000002db93d8f1100000024841280110000001b09eaaaa1000000176a5092010000001b09ecfee1000000176a5410610000000e67063ae10000000b3e4b5fc10000002cb43277c100000021bae59da10000001435ef1e310000001435f2078100000009d9b4a4010000000fcb9d8bb10000000651710dc10000000651736201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,11,95],⟨[],[0]⟩⟩,[(14009,.height 6),(62724,.height 8),(23267,.wait 6 7 6)],0x100000044a31e61a10000003c0fc51aa1000000337c6bd3a10000002b278340410000002f827e3a21000000272d95a6c100000025e0bf5a4100000020dd83dde10000001983ef4b01000000158a01b181000000143d2b65010000000fd44bb20100000031dd566f4100000026eec142e10000001c8ca871110000001507a4e4010000000e0518980100000008d1d48f41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,11,111],⟨[],[0]⟩⟩,[(50000,.height 5),(50000,.height 8)],0x100000053d1ac100100000048a4a630010000003d77a05001000000324a9a700100000037e11d60010000002cb41780010000001bf08eb001000000165a0bc0010000002cb41780010000002540be4001000000165a0bc00100000010c388d001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,11,127],⟨[],[0]⟩⟩,[(89707,.height 8),(10293,.gap 5 7)],0x100000059f1382d410000004feaae7c4100000045e424cb410000003b31d2a9810000003cdf47c3610000003220b075010000002de8e91e010000002539f04e81000000315c5dab01000000281a26c40100000024a6b237010000001bc6a4b50100000036276319810000002afa5d39810000001e139d13010000002060957101000000140d136201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,15,0],⟨[],[0]⟩⟩,[(34960,.height 8),(27667,.gap 5 7),(4142,.both 6 7),(33231,.nested 7 8)],0x10000001ee4f595810000001a0f0f1e41000000153928a701000000106bf7f3210000001318d2aca10000000e5457bc2100000006aebf7de100000005031204010000000d01f330a10000000b7fef391100000004432816210000000304077541000000094a2e73b100000001b9b3a0f100000006f4fc9e010000000062ef26010000001cc4d244810000001820636041000000137bf47c010000000ee03b5b210000001197ae1a710000000d04aabcf10000000585f20be1000000040bbc25010000000ba7ae2ba10000000a88995a11000000034bd23721000000023e292941000000082bf9078100000000fe6d5ac1000000062f1e5201000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,1,3,3,7,7,15,0],⟨[0],[]⟩⟩,[(26617,.height 7),(4701,.vote 4 5),(28823,.vote 6 7),(530,.successor 3),(6886,.nested 4 5),(14433,.both 5 6),(18009,.nested 6 7)],0x10000001923f63c9100000015b8cbe0d1000000126cd2d301000000123524f1c10000000f37eeaa210000000c2f8cb0f1000000099ed53f710000000c2f858a01000000099ecf49a100000007b2428a1100000005c5b9012100000009722dc87100000004cf5f2e0100000004cf59384100000001ec8dc001000000129b5ca20100000010174f50410000000da26bd4810000000b5ecf09110000000b7934d1c10000000972456a210000000669e370f100000004cf72df710000000669dc4a0100000004cf6ce9a100000002e2e02a1100000001ec9d8121000000059914c0c100000001ec8b31a100000001ec866d01000000000000000,0x2000,4⟩,
  ⟨⟨[0,1,3,3,7,7,15,1],⟨[],[0]⟩⟩,[(34837,.height 8),(27840,.gap 5 7),(4109,.both 6 7),(33215,.nested 7 8)],0x10000001cd14ae00100000019da2b8c410000001507e74201000000103e46f75100000012ffac4c310000000e3eb0011100000006887663b100000004e59ccc710000000cdf7663d10000000b7162640100000004260c3d5100000002ee7d69a10000000941be6e8100000001af83bd6100000006f2a40801000000005ccfc401000000180a1cb84100000013664050010000000ecb07e7510000001192ef73f10000000d005b0ad100000005720717b100000003fd9562710000000b9a9f35d10000000a895afa01000000033e04d3510000000234dde1a10000000831d15a4100000000fc666d210000000639048001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,15,3],⟨[],[0]⟩⟩,[(34707,.height 8),(27945,.gap 5 7),(4111,.both 6 7),(33236,.nested 7 8)],0x10000001baf39ec0100000017ce40430100000014daff89010000001014f2043100000012e66a50810000000e2901dee1000000066642add100000004ca6670f10000000cbbaeb3310000000b5d8753f10000000409853d3100000002d898e061000000093495e4c100000001a4dd946100000006e75e4a0100000000542bda0100000013603a34010000000ec4429c310000001195bae8810000000d026863e10000000569bf1fd100000003f7f8cff10000000b951538310000000a8b19b2f10000000337179c310000000230412c6100000008381256c100000000fc85e061000000063f069601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,15,7],⟨[],[0]⟩⟩,[(3209,.height 5),(31670,.height 8),(7215,.vote 5 6),(14610,.vote 7 8),(580,.successor 4),(6103,.nested 5 6),(15781,.both 6 7),(20832,.nested 7 8)],0x10000002228e254e10000001e42fce7e10000001a6daf86e1000000176a79e30100000016331ffc410000001360d8d6a10000000f57be4ef10000000c1cd59ad10000000f57baef810000000c1cd2cb4100000009b0b4541100000007448488210000000c1c4db071000000060e61a5a1000000060e5ed621000000026c27c4010000000e88a1f6510000000c1c618aa100000008134702f1000000060e7230d1000000081343a381000000060e6f614100000003a250ea11000000026c3500210000000743ff6d41000000026c265a21000000026c241a81000000000000000,0x8,3⟩,
  ⟨⟨[0,1,3,3,7,7,15,11],⟨[],[0]⟩⟩,[(10729,.height 5),(4425,.height 6),(23664,.height 8),(22014,.vote 5 6),(11616,.vote 6 7),(8745,.vote 7 8),(5872,.both 6 7),(12935,.nested 7 8)],0x100000024e3272741000000208c8fa1410000001c35f81b4100000017ebb9a8410000001b7c91450100000017143e94210000000f25d876410000000df00519210000000e3b646b010000000bfd8b61a100000008c5e25a410000000731b79e810000000bfd887d0100000005fec43e8100000005fecbb7010000000265eb160100000011cace2bc10000000e6359a5810000000731a8010100000005febfaaa10000000265e172810000000731b54e010000000265e51c010000000265eb1601000000000000000,0x42,4⟩,
  ⟨⟨[0,1,3,3,7,7,15,15],⟨[],[0]⟩⟩,[(18390,.height 6),(18390,.height 8),(23422,.vote 5 6),(13548,.vote 6 7),(9904,.vote 7 8),(8173,.nested 5 6),(8173,.nested 7 8)],0x100000023da4a55810000001fbe0191810000001ba1b8cd8100000017bfe53f410000001a6283942100000016bb253ba10000000f12694bc10000000db07878610000000dee0ec4410000000b6afff6c100000008ad8171c100000006d9d245810000000b6b0db26100000005b58db70100000005b57ffb6100000002489f16010000000db38e920100000006d9c7490100000005b5723fc1000000024894198100000006d9d2458100000002489f16010000000248941981000000000000000,0x92,4⟩,
  ⟨⟨[0,1,3,3,7,7,15,23],⟨[],[0]⟩⟩,[(8897,.height 7),(4791,.height 8),(6632,.vote 4 5),(36247,.vote 5 6),(24226,.vote 6 7),(14617,.vote 7 8),(116,.successor 4),(84,.both 4 5),(4390,.both 6 7)],0x10000001062d0f6210000000edb330e210000000d5713fa610000000c3ad2a1910000000af7d9c5410000000988987741000000076f66afa1000000065f86d34100000004bfd877a100000003b22b6dc10000000441e8356100000003320127c10000000438e9e9e100000002a7c14db10000000196c2f781000000011224aa0100000003afe65ca1000000032918d54100000001948c8c61000000010db7d3c1000000010da92dc1000000000000000,0x1004420000000000000,5⟩,
  ⟨⟨[0,1,3,3,7,7,15,31],⟨[],[0]⟩⟩,[(14236,.height 8),(30992,.vote 5 6),(25471,.vote 6 7),(17377,.vote 7 8),(4165,.both 6 7),(7759,.both 7 8)],0x1000000105a61ca010000000ec31636010000000d2bcaa2010000000b9d4133110000000ca0e753910000000b2b70f0e1000000085d25c0f100000007b92f664100000005b5b7777100000004aea84eb1000000051d0a4ed100000004264c0d4100000004bbd760810000000337dc75a1000000023c3dcc3100000001933fbc6100000002ff70312100000000ffcc948100000000ffd70821000000000000000,0x9000000000000,5⟩,
  ⟨⟨[0,1,3,3,7,7,15,39],⟨[],[0]⟩⟩,[(25509,.height 7),(35712,.height 8),(8168,.vote 5 6),(20407,.nested 5 6),(10204,.successor 6)],0x1000000397905534100000032a17954410000002bc9ed554100000026f6224bc1000000247d99e3e10000001f5bf48e2100000018b50b6d0100000013016ae0010000001f5be991a100000019a841ffc100000013015eab010000000e41052b8100000013f4af7c81000000088d6d2a010000000e410097a100000005b394580100000013016f25c10000000e4112e721000000088d747d0100000005b3a2fe0100000005b39f5481000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,15,47],⟨[],[0]⟩⟩,[(26075,.height 7),(36505,.height 8),(6130,.vote 5 6),(20860,.nested 5 6),(10430,.successor 6)],0x10000003abf98b80100000033c12b1c010000002cc2bd800100000027d37e6301000000254cf34001000000200e210b0100000019a4e73c01000000136d695c01000000223da34bc10000001a3a1b090100000014661507010000000e920f0501000000146615070100000008be0903010000000e920f050100000005d40602010000000e920f050100000005d406020100000005d4060201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,15,55],⟨[],[0]⟩⟩,[(23875,.height 7),(24646,.height 8),(51093,.vote 5 6),(385,.slope 7 8)],0x10000002d021552010000002795e2e7010000002229b07c010000001cebc3c5010000001c78158301000000170be318010000001763fb95810000001200f976010000001763fb95810000001200f9760100000011ee98df010000000d72f47c010000000d8e905b010000000822569d010000000822569d01000000056c39be01000000082240a401000000056c2b1801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,1,3,3,7,7,15,63],⟨[],[0]⟩⟩,[(24068,.height 7),(25252,.height 8),(50089,.vote 5 6),(592,.slope 7 8)],0x10000002dbfc4e401000000283cb66c0100000022b9a7f4010000001d65a280010000001cf00bf601000000176cfd7e01000000181ec6300100000012434b0001000000181ec6300100000012434b000100000013205acc010000000d9d4c54010000000dc7a42c01000000084495b401000000084495b40100000005830e780100000005830e7801000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,15,79],⟨[],[0]⟩⟩,[(24395,.height 5),(50684,.height 8),(1368,.gap 5 7),(23553,.wait 6 7 6)],0x10000003e42d78ed100000035ded089d10000002d7ac984d10000002555f7afb10000002a99b3abd10000002274e1d6b100000019d1a2f6c100000016e8801da100000019d1ada30100000016e89020010000000e4d563f010000000b6c4066010000002244b12fa1000000155bdd0931000000155bea60810000000b542968010000000e655fe5b100000005c22105c100000005c22bb201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,15,95],⟨[],[0]⟩⟩,[(4723,.height 6),(66007,.height 8),(29269,.wait 6 7 6)],0x100000040b87ded6100000038d0e3ef6100000030e949f16100000029503c18c10000002d59c58de100000025c0b7b541000000241e056dc10000001fbbb1422100000018e3efd20100000015546b6e8100000013b1b927010000000f96a40101000000275d9be5210000001cb4dabdf100000016216d1f010000000ec0f36a01000000083621fac1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,15,111],⟨[],[0]⟩⟩,[(45850,.height 5),(50319,.height 8),(2554,.nested 5 6),(1277,.successor 6)],0x1000000515b672f81000000469bfc64810000003bdc9199810000003153f4590100000036617743810000002bd8da03010000001b6783ae0100000015ec6958010000002bd8da0301000000248a0fe48100000015ec69580100000010714f0201000000248a0fe48100000010714f02010000001b678cd5c10000000af634ac010000000af63bff01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,15,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 5 6)],0x100000053488ebe810000004a6a056b81000000418b7c188100000038acf2c58100000038acf2c5810000002fce6972810000002c58ae9f01000000237a254c010000002c58ae9f01000000237a254c01000000237a254c010000001a9b9bf90100000026efe01f810000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,23,0],⟨[],[0]⟩⟩,[(32590,.height 8),(31001,.wait 4 5 4),(4981,.wait 6 7 6),(31428,.nested 7 8)],0x10000001ad8c7f8410000001653954b41000000122194ab21000000113b6e1d410000000870cb3761000000076fe8a6c100000017030e47910000000ae1dc35810000000dcc7115c10000000538ab800100000013b53119b1000000082fdef8010000000acb40854100000001bcbad8c100000008194347c100000000427d7c010000001949d7104100000014e5e3214100000010d5213f210000001010396f410000000766d5476100000006873174c1000000161a5715910000000a1a63c1810000000ce3b9e3c1000000049271ca01000000130ef763b100000007aae400010000000a03c811410000000137bfe0c10000000794484fc1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,0],⟨[0],[]⟩⟩,[(28191,.height 7),(31101,.vote 6 7),(9129,.both 3 4),(4229,.successor 4),(8959,.wait 5 6 5),(18391,.nested 6 7)],0x10000001a45fa545100000016af14c46100000014145461c10000000fe02f08810000000ddf8152b1000000106db60a110000000af3cf58710000000ddf8f1b4100000008c31af5610000000af3dad4e10000000692530c8100000009db5d7f510000000579dae4d10000000579e661410000000230c2b0010000001288f655310000000ff73fb2f10000000d78bb7b010000000c0c42e621000000083585a081000000074d3942b100000009db6dfa110000000579e8a071000000074d470b410000000349343d610000000579f41ce10000000230cdac810000000579da8e110000000230b93a410000000230c26aa1000000000000000,0xa000,4⟩,
  ⟨⟨[0,1,3,3,7,7,23,1],⟨[],[0]⟩⟩,[(32512,.height 8),(31094,.wait 4 5 4),(5008,.wait 6 7 6),(31385,.nested 7 8)],0x100000018ed1f2541000000162b6dcc0100000011fc371681000000111b7b5bc1000000085001e6810000000754650fc10000001701c565810000000ada9c79810000000db50efa410000000527692a4100000013b1af658100000008273eb7810000000ace71bc8100000001ba6a1001000000081b13fa8100000000407cca0100000014c8bf750100000010b9c724810000000ff949cec1000000074e0ebe810000000672b04cc1000000162010a2810000000a19261b810000000cd35a374100000004863131410000001310776c8100000007a64523810000000a0cfb5e810000000139707c01000000079a1a6681000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,23,3],⟨[],[0]⟩⟩,[(5445,.height 4),(16223,.height 6),(36643,.height 8),(11230,.vote 7 8),(10040,.both 4 5),(20420,.nested 7 8)],0x100000034048d86410000002d8043014100000027a32374c100000021d04bab810000001d64092c810000001859fe4b810000001e508c578100000014bac4b7010000001859fcfa010000000f8b47690100000014bac39dc10000000cf5209201000000105149e3810000000910b801010000000910b6e7c100000003a0499a0100000019a026ed0100000014fbb3654100000010ef30fc010000000d79217d81000000136faf89810000000baa0cb6010000000d79202c01000000067a8f68010000000baa0b9cc100000005b48d5e010000000910b6e7c100000003a0499a0100000003a048b901000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,7],⟨[],[0]⟩⟩,[(15009,.height 6),(32198,.height 8),(15145,.vote 7 8),(13982,.both 4 5),(6477,.successor 5),(17189,.nested 7 8)],0x10000002c7015342100000027297acf2100000022004758810000001ec09ba21100000017a420fd81000000153f35b7a100000019293e5b6100000010c62091e1000000153f4497c10000000d6b4a5b0100000010c62cf7510000000a107adb810000000f18c1ab2100000008630dff0100000008631a6471000000035ad26601000000127390bed10000000b2ebe85a10000000f18c7296100000008631292e10000000b2ecd65c100000005083c5c0100000008631ef851000000035ad60f8100000008631a6471000000035ad26601000000035adc50c1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,11],⟨[],[0]⟩⟩,[(8338,.height 6),(8338,.height 7),(8338,.height 8),(47366,.vote 4 5),(27620,.vote 7 8)],0x100000017ead64a01000000151f2e480100000012538646010000000f601c0b010000000e9950ee010000000bcda8ec010000000a4012b2010000000951855c010000000b2ea0080100000007746ab0010000000685dd5a010000000597500401000000063658e80100000004a8c2ae0100000002cba8020100000001dd1aac010000000813739401000000063658e80100000004a8c2ae0100000002cba8020100000001dd1aac0100000001dd1aac01000000000000000,0x100000000,5⟩,
  ⟨⟨[0,1,3,3,7,7,23,15],⟨[],[0]⟩⟩,[(8793,.height 6),(8793,.height 7),(8793,.height 8),(46539,.vote 4 5),(27080,.vote 7 8)],0x10000001938f4f50100000016463f6401000000135389d3010000001036e69d810000000f654267010000000c728cd6010000000acf44690100000009d3b28e010000000bcad6440100000007dc8ed80100000006e0fcfd0100000005e56b2201000000068d21b40100000004e9d9470100000002f2b5910100000001f723b601000000068d21b40100000004e9d9470100000002f2b5910100000001f723b60100000001f723b601000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,1,3,3,7,7,23,23],⟨[],[0]⟩⟩,[(20246,.height 6),(20246,.height 7),(20246,.height 8),(17410,.vote 4 5),(21852,.both 4 5)],0x10000003180ce76410000002ab7141041000000241b4d41010000001e4febe7a10000001887c8c041000000145d32c50100000020ef0bdaa1000000145d2f32010000001514ff56810000000b503873810000001570e20c410000000b5036aa010000001570e20c410000000b5036aa010000000c35f65fe100000004867c44010000001570e20c410000000b5036aa010000000c35f65fe100000004867c44010000000c35f65fe100000004867c4401000000053e48d581000000000000000,0x4000,4⟩,
  ⟨⟨[0,1,3,3,7,7,23,31],⟨[],[0]⟩⟩,[(13100,.height 6),(13100,.height 7),(13100,.height 8),(38604,.vote 4 5),(7958,.vote 7 8),(14139,.both 4 5)],0x1000000215d5c93510000001cf8fac75100000018b2546e4100000014f284dc810000001134d226d10000000e82b0eec100000016015a04810000000e82aa97010000000ef99b8ea100000008a780b2e10000000e9b8feb3100000008a77d87010000000db7e1c9310000000751f8540100000007c8e2f3e100000002ed9688010000000751f8540100000002ed96880100000002ed968801000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,23,39],⟨[],[0]⟩⟩,[(23605,.height 7),(35408,.height 8),(5579,.vote 4 5),(23605,.gap 4 6),(11803,.successor 6)],0x100000033e1e875010000002d4988560100000026b1283701000000240dc64401000000198067f90100000016dd0fca010000001d04eea40100000011965cfb010000001d04ca050100000011964be40100000017be19a7010000000d30b8eb0100000011965cfb0100000007ea1733010000000d30b8eb010000000546b05e01000000127769490100000007ea088d010000000d30b8eb010000000546b05e010000000546b05e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,47],⟨[],[0]⟩⟩,[(21070,.height 7),(21070,.height 8),(21181,.vote 4 5),(36679,.vote 5 6)],0x10000002afe2f020100000026488c6e010000002192e9da010000001dda0a4e0100000019e6fe2e0100000015315b9a0100000012d68a50010000000fb2c8980100000015315b9a010000000fb2c898010000000fb2c898010000000bc6167201000000096b452801000000071073de01000000071073de0100000004b5a29401000000071073de0100000004b5a29401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,23,55],⟨[],[0]⟩⟩,[(34314,.height 7),(34314,.height 8),(31372,.wait 4 5 4)],0x10000003c81098e8100000034d59312810000002d7e4d85010000002954666d010000001d7efeb00100000019551798010000002a2f185d410000001990e0480100000023d44ebf0100000013d4ffea010000002283a46b81000000132ca836010000001990ef85810000000b8131ba01000000132cb4e94100000007ab767c01000000132cb4e94100000007ab767c0100000007ab80a501000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,63],⟨[],[0]⟩⟩,[(28197,.height 7),(28197,.height 8),(15408,.vote 4 5),(28197,.both 4 5)],0x10000003115d5a4c10000002ac863a6c100000024b63cf3d1000000224165d60100000017a4c261b100000014b954adc1000000233e2f30a1000000150226a4010000001dc044b96100000010383391210000001ce6db50d10000000fc19cfb01000000150feeb52100000009742afd010000001038339121000000064d71fe01000000064d71fe01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,87],⟨[],[0]⟩⟩,[(4681,.height 4),(27333,.height 6),(37109,.height 8),(21102,.both 4 5),(9775,.successor 5)],0x10000003a37f95b21000000327e5962210000002af119408100000025bfd57c510000001d1bad54210000001987bfc48100000022b1f2057100000015d258fb010000001987ce5f410000000d4fbc53c100000015d26ee3210000000a41c2d3010000001ec5326f2100000012014043010000001201528471000000084b64de010000000f46169c71000000061c01be01000000061c1058c1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,95],⟨[],[0]⟩⟩,[(64220,.height 8),(5109,.vote 4 5),(30671,.wait 6 7 6)],0x10000003caa9f6721000000357d4613210000002e4fecbf21000000270bf3bdd100000028473d4b21000000216c334d410000002322f3dbc10000001d90e0f4610000001875916d01000000126ce1f9010000001423a287810000000ead09c2010000002590638d610000001b50e871d100000015880bfc010000000e5ab2a801000000077fa0e641000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,119],⟨[],[0]⟩⟩,[(50000,.height 4),(50000,.height 8)],0x10000004e3b292001000000430e23400100000037e11d6001000000324a9a7001000000218711a0010000001bf08eb0010000002cb4178001000000165a0bc0010000002cb4178001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,23,127],⟨[],[0]⟩⟩,[(82188,.height 8),(17812,.vote 4 5)],0x100000055da2064010000004caab58001000000437b4a9c010000003b17b75001000000371c8158010000002ded1674010000002ded16740100000024bdab900100000031e84c6c0100000024bdab900100000024bdab90010000001b8e40ac0100000024bdab90010000001b8e40ac010000001b8e40ac01000000125ed5c801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,0],⟨[],[0]⟩⟩,[(47809,.height 8),(6326,.wait 6 7 6),(45865,.nested 7 8)],0x100000030f6d2ecc10000002a56f2070100000023b71121410000001d2dd2f2810000001d0bdee001000000167cf80381000000167cf803810000000fcc1d1481000000181acc1f01000000122fe83b41000000122fe83b410000000c45045781000000026a673681000000006f3c90010000002e9305d4c1000000282ac3370100000021c28099410000001b70e0b2810000001b4eeca00100000014f7a40b8100000014f7a40b810000000e7e67648100000016cd166f010000001119d0d3410000001119d0d3410000000b668b3781000000018bee1681000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,0],⟨[0],[]⟩⟩,[(31899,.height 7),(36972,.vote 6 7),(8210,.wait 5 6 5),(19393,.nested 6 7),(3526,.slope 5 6)],0x10000001d0a19b15100000018eec0cb9100000014d2404a7100000015113d2901000000110beca101000000110beca1010000000cfdbfdec10000000df9e8d3010000000b2e54f5410000000b2e54f5410000000862c1178100000006fd01316100000002cb995c01000000132b73cb110000001075e793510000000dc05b5b910000000b09a788710000000b48a4670100000008a9208d0100000008a9208d010000000600c078c100000005971cbf010000000431558f410000000431558f4100000002cb8e5f8100000002cb9acb81000000000000000,0x1000,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,1],⟨[],[0]⟩⟩,[(47763,.height 8),(6367,.wait 6 7 6),(45870,.nested 7 8)],0x10000002e5ab58cc10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,3],⟨[],[0]⟩⟩,[(47372,.height 8),(7655,.wait 6 7 6),(44973,.nested 7 8)],0x10000002d3e63aa4100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,1,3,3,7,7,31,7],⟨[],[0]⟩⟩,[(47638,.height 8),(9082,.wait 6 7 6),(43280,.nested 7 8)],0x10000002cbd44e9e1000000276a55c7e1000000221766a5e10000001e81b6d4e10000001be5d7db6100000017e0d8362100000017e0d83621000000113ff99761000000170c006401000000118757c401000000118757c4010000000c02af240100000003fe3c59e100000000f95de4010000001ac92ab08100000014a4fb03c100000014a4fb03c10000000e80cb5701000000141fe6b8010000000f17ed0a010000000f17ed0a010000000a0ff35c0100000002386bfd81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,11],⟨[],[0]⟩⟩,[(29420,.height 8),(45430,.vote 7 8),(7200,.wait 6 7 6),(15685,.nested 7 8),(2265,.slope 6 7)],0x10000001c9c4d36a1000000195296b2a10000001608e02ea10000001284c8494100000013fe8ebb810000001057fa9bc10000000f52350f010000000cb574b4610000000ca5df91a10000000b133cec410000000a32dcbcc10000000868220b8100000006abb2e6010000000311ec4a01000000093fd3b881000000072235bdc10000000508a5fb6100000003666e3341000000024449778100000002443c6e01000000000000000,0x60000,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,15],⟨[],[0]⟩⟩,[(27898,.height 8),(3201,.vote 6 7),(57309,.vote 7 8),(4334,.wait 6 7 6),(7259,.nested 7 8)],0x10000001da16422c10000001a833914c100000017650e06c10000001433a47dd1000000149938468100000011ba9a5b010000001141748fc10000000e89aaa5010000000f738a1a610000000d1f3fa6c10000000cb76866410000000a4928228100000006bb7bcb01000000049cf91a0100000003b5482cc1000000032dad35810000000196d0e5c1000000010f35ee81000000010f415881000000000000000,0x60000,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,23],⟨[],[0]⟩⟩,[(12832,.height 6),(12832,.height 7),(12832,.height 8),(39171,.vote 4 5),(8481,.vote 7 8),(13850,.both 4 5)],0x100000020cc08f2e10000001c7ea7d2e1000000184e66920100000014a23ad2f100000010f81a83e10000000e5419b101000000160ad01ea10000000e541a6c810000000ec8998b410000000897988ec10000000ecbc39a41000000089798ec81000000072ba1e00100000002de40c0010000000d700ddea1000000072ba1e00100000007a021ba4100000002de40c00100000002de40c001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,0],⟨[],[0]⟩⟩,[(48028,.height 9),(6103,.gap 6 8),(6831,.nested 7 9),(39038,.nested 8 9)],0x100000033d750f8610000002d3124bea1000000268af884e10000001fe4cc4b210000001fe4cc4b21000000193ea01161000000193ea01161000000129873d7a10000001abded5f8100000014c65cdac100000014c65cdac10000000ececc56010000000db2b2d8010000000a8213ab01000000054c1b642100000002dfab4c81000000024ef1bd01000000007b89fa0100000030f2151c610000002a89addfa1000000242146a2e10000001db8df66210000001db8df66210000001750782961000000175078296100000010e810eca100000018cfc577810000001315f9efc10000001315f9efc10000000d5c2e68010000000c456e8b01000000098affb701000000041742732100000001e8975881000000015d376a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,0],⟨[0],[]⟩⟩,[(32594,.height 8),(3510,.gap 5 7),(31446,.nested 6 7),(32450,.nested 7 8)],0x10000001ecd50bf410000001a40b16fc100000015b412204100000015b4122041000000112772d0c1000000112772d0c10000000d7bbed9c100000012d301c5810000000eaace78010000000eaace78010000000b6386830100000002a0a989c100000001514937010000000a73999d0100000008d9ac350100000000d952c40100000000083d600100000023287fcec10000001e9fff2f410000001a177e8fc1000000158efdf041000000158efdf04100000011067d50c100000011067d50c10000000d5ee809c100000012b20c45810000000e8df7a8010000000e8df7a8010000000b4ace6301000000028c1019c10000000140ce77010000000a5ae17d0100000008c931750100000000c8d80401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,1],⟨[],[0]⟩⟩,[(47763,.height 9),(6922,.gap 6 8),(6629,.nested 7 9),(38685,.nested 8 9)],0x100000031503d1d610000002d3dd6dde100000026a337cb61000000200898b8e1000000200898b8e1000000196df9a661000000196df9a66100000012d35a93e10000001a44bbfb81000000147027270100000014702727010000000e9b9252810000000df95daa010000000a5b271181000000059e1c6ee100000002f268a981000000029e442281000000008c2206010000002a3b1bbce100000023e68dad610000001d91ff9de10000001d91ff9de1000000173d718e61000000173d718e6100000010e8e37ee1000000181433e3810000001285b012010000001285b012010000000cf72c40810000000c5b0bfd810000000942e30581000000043fc75fe100000001da249d81000000018c147c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,3],⟨[],[0]⟩⟩,[(34148,.height 9),(5341,.gap 6 8),(28119,.nested 7 8),(32392,.nested 8 9)],0x1000000238ec7e3c10000001fbdcc77c10000001cd48091c1000000181bd59fc1000000181bd59fc100000013632aadc100000013632aadc10000000f739f290100000013a3c86d410000000f83ec22410000000f83ec22410000000c2d2f448100000004700a6a81000000025b37d4010000000b6be4d88100000008a42f948100000001fa929e0100000000647aa8010000001ade1b49c10000001657adabc10000001657adabc100000011d1400dc100000011d1400dc10000000e13f1dd010000001211ddcd410000000e243ed6410000000e243ed6410000000affbf4c810000000374d7c68100000001924284010000000a3e74e08100000007db3a448100000001319d4e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,7],⟨[],[0]⟩⟩,[(34405,.height 9),(5807,.gap 6 8),(27571,.nested 7 8),(32217,.nested 8 9)],0x100000022db6d47210000001f031788210000001b2ac1c9210000001885aad32100000016b8cca5a100000013c6e5fd6100000013c6e5fd610000000fcd5529e100000013ac8d4cc10000000f93ec34010000000f93ec34010000000c407f1d8100000004c56379e10000000284d4e7810000000bb95b2b0100000008ae6da681000000023bd8d281000000007d32c8010000001652464f2100000011d21add6100000011d21add610000000e17236de100000011b7c22cc10000000dddba78010000000dddba78010000000ac8e6c581000000038c6485e1000000018a6f57810000000a4c970a8100000007b4081681000000014c477a01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,1,3,3,7,7,31,31,11],⟨[],[0]⟩⟩,[(15598,.height 6),(15598,.height 7),(28076,.height 9),(8090,.vote 7 8),(20159,.vote 8 9),(12478,.nested 8 9)],0x10000003ba75f216100000035079609610000002e67ccf161000000276d7d1b010000002903949bd1000000220a8b9d510000002141bbd6b10000001b8113de810000001c6031ca0100000018048bb5c100000017520be8c100000012c9c5e141000000116e967c410000000a758ba9010000000fb05c7a0100000008b74fd20100000008b74fd201000000037c8654010000001b117b4bd100000015d6b57751000000110b80e2810000000d8ef8b9c10000000a12760f4100000008b746aa41000000037c7f010100000008b74fd201000000037c865401000000037c865401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,15],⟨[],[0]⟩⟩,[(15358,.height 6),(15358,.height 7),(27644,.height 9),(18140,.vote 7 8),(11214,.vote 8 9),(12286,.nested 8 9)],0x10000003c57edee3100000035d23c86310000002f4c8b1e310000002886d314010000002966ea4bd10000002339193a5100000022736077b10000001cc96147810000001da5104b01000000195a94bec100000018aad411c10000001434685a410000001129ec5c410000000a4c58c9010000000f72902a010000000894fac2010000000894fac201000000036ecab40100000015bd987b010000001129e334810000000dbb1880810000000a4c5176010000000894f19a41000000036ec361010000000894fac201000000036ecab401000000036ecab401000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,23],⟨[],[0]⟩⟩,[(14915,.height 6),(14915,.height 7),(26846,.height 9),(19178,.vote 7 8),(12215,.vote 8 9),(11932,.nested 8 9)],0x10000003a9cbd2821000000344739bc210000002df1b6502100000027766030e100000028010f6d0100000021ab8c01010000002272af02010000001c37aeb2010000001d0d03bb8100000018378cf60100000018e23d400100000013e21a680100000010ab129b010000000a00370a010000000f006888010000000855894d810000000855894d81000000035562cc01000000151d23d20100000010ab373a010000000d55c5c8010000000a0054560100000008559b9d01000000035571720100000008559b9d0100000003557172010000000355717201000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,31],⟨[],[0]⟩⟩,[(14332,.height 6),(14332,.height 7),(25798,.height 9),(20677,.vote 7 8),(13396,.vote 8 9),(11466,.nested 8 9)],0x1000000382d68bc6100000032173d22610000002c0111886100000025b89321410000002671181181000000205aec7781000000205aec77810000001b3ac843810000001bdece02810000001762ad1c810000001762ad1c8100000013388f16010000001004742fc1000000099c478b010000000e6a60540100000008023584010000000802358401000000033415680100000010047d5781000000099c4ede0100000008023eabc100000003341cbb01000000080235840100000003341568010000000334156801000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,39],⟨[],[0]⟩⟩,[(21637,.height 7),(21637,.height 8),(21637,.height 9),(25458,.vote 7 8),(9629,.vote 8 9)],0x100000043239117010000003be272ba0100000034a1545d010000002d603600010000002d60360001000000261f17a301000000261f17a3010000001eddf94601000000281ad10dc100000021dba1930100000021dba193010000001b68dbeb0100000010ed46d9010000000db46df581000000101eee24010000000c17329b0100000007411e5d0100000004d6143e01000000182e653601000000135850f801000000135850f8010000000e823cba0100000004d6143e0100000004d6143e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,47],⟨[],[0]⟩⟩,[(22211,.height 7),(22211,.height 8),(22211,.height 9),(25482,.vote 7 8),(7886,.vote 8 9)],0x100000044cf9367010000003d5d30bc0100000035eace11010000002e786b66010000002e786b6601000000270608bb01000000270608bb010000001f93a6100100000029dd28490100000022160b300100000022e9dd43010000001b777a980100000011603b8f010000000dbbbd4c01000000108c697c010000000c694f1d01000000077262ab0100000004f6ec720100000013dbb1c8010000000ee4c5560100000004f6ec720100000004f6ec7201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,55],⟨[],[0]⟩⟩,[(22235,.height 7),(22235,.height 8),(22235,.height 9),(25694,.vote 7 8),(7601,.vote 8 9)],0x100000044ea86d1010000003d7614ce010000003601a2cb010000002e8d30c8010000002e8d30c8010000002718bec5010000002718bec5010000001fa44cc20100000029cf8b6c0100000022da5436010000002206478b010000001b65e2330100000011650a07010000000db2f119810000001090fd5c010000000c6cbe0501000000077472030100000004f84c020100000013e13008010000000ee8e4060100000004f84c020100000004f84c0201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,63],⟨[],[0]⟩⟩,[(22345,.height 7),(22345,.height 8),(22345,.height 9),(26089,.vote 7 8),(6877,.vote 8 9)],0x1000000454d4dae810000003dcf6aad81000000365187ac810000002ed3a4ab810000002ed3a4ab810000002755c1aa810000002755c1aa810000001fd7dea9810000002a42fca50100000022c519a40100000022c519a4010000001b4736a301000000116ab91b010000000da39b518100000010a5f874010000000c7c7a5701000000077de3010100000004fe9756010000000efbc6020100000004fe97560100000004fe975601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,95],⟨[],[0]⟩⟩,[(22,.height 8),(31907,.height 9),(14881,.vote 4 5),(40438,.vote 6 7),(12732,.vote 8 9),(20,.wait 6 7 6)],0x10000002779c6de0100000023e847e3010000002056c8e8010000001cc5418ac10000001c8842c30100000018f6d1858100000018f6d1858100000015657a0ec100000018207789810000001210eb7e010000001210eb7e010000000e7ffeff010000000b114481010000000b0e23618100000011d34bc0010000000ab174930100000007243c98010000000721bbb20100000000032364c100000000014244010000000001407301000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,127],⟨[],[0]⟩⟩,[(6512,.height 8),(17843,.height 9),(69979,.vote 4 5),(5666,.slope 8 9)],0x10000001ac6530801000000180d85af010000001554b85601000000129beafd010000000fe31da4010000000d2a504b010000000d2a504b010000000a6fa8b3c10000000fe31da4010000000a7182f2010000000a7182f20100000007b8b5990100000007b8b5990100000004ffe8400100000005718c0c010000000415290901000000041529090100000002b8c6060100000002b8d4ac01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,159],⟨[],[0]⟩⟩,[(32607,.height 6),(28976,.height 7),(34060,.height 9),(2905,.nested 7 8),(1452,.successor 8)],0x10000005adb69bc01000000502b0b7b01000000457aad3a010000003a5d771b310000003bec8e9e01000000313c305d01000000313c305d010000002815e0b5e10000002623fadb810000001f188167810000001f18816781000000184b59ee41000000184b5470010000000aeeb5ba0100000020cc26ac4100000012388ee46100000012388a50810000000749d8400100000012387c94e10000000749cd43810000000749c99a01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000003b9aca0001000000306dc42001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,31,223],⟨[],[0]⟩⟩,[(49333,.height 6),(50222,.height 9),(445,.gap 6 8)],0x1000000591557b9810000004df50d208100000042d4c2878100000037b477ee810000003d44a0e4810000003224564b810000003224564b810000002c9434a8810000002173e2bc810000001be3c119810000001be3c1198100000016539f7681000000252745410100000010bd2030010000002544fa3c0100000010d696be010000001bf08eb0010000000b39b9d4010000000b2051ec01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,1,3,3,7,7,31,31,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d6001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a0010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,7,31,39],⟨[],[0]⟩⟩,[(27372,.height 7),(27372,.height 8),(45255,.vote 5 6)],0x1000000340106c4010000002de2c9bc0100000027c48cb40100000021a64fac0100000021a64fac010000001b8812a4010000001a830878010000001464cb70010000001878f420010000001464cb70010000001464cb70010000000f4b989401000000092d5b8c01000000061e3d08010000000c3c7a1001000000092d5b8c01000000092d5b8c01000000061e3d0801000000000000000,0x200,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,47],⟨[],[0]⟩⟩,[(27082,.height 7),(27082,.height 8),(45835,.vote 5 6)],0x10000003373fa5e010000002d665562010000002758b06601000000214b0b6a01000000214b0b6a010000001b3d666e010000001aa26f8801000000142d7b48010000001aa26f8801000000142d7b4801000000152fc172010000000f221c76010000000914777a01000000060da4fc010000000914777a01000000060da4fc01000000000000000,0x200,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,55],⟨[],[0]⟩⟩,[(24469,.height 7),(24469,.height 8),(21949,.vote 4 5),(4642,.vote 7 8),(24469,.both 4 5)],0x10000002b37d7bcc100000025bfb71ec1000000207b0ae6d10000001e5957ca010000001523e0deb1000000129b44f5c10000001e7b9c312100000012bfe66a010000001a9883b4610000000eda70e0210000001a1e406bd10000000e73881401000000083430ed010000000578209e010000000e133a57210000000578209e01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,63],⟨[],[0]⟩⟩,[(16282,.height 7),(23934,.height 8),(55958,.vote 5 6),(3826,.slope 7 8)],0x1000000263401a40100000021b56adc010000001d36d4140100000018b83d4c0100000018b83d4c010000001439a6840100000012ebaa84010000000e44dbd6010000001327fe5d010000000ea96795010000000ea96795010000000a2ad0cd0100000006bde22c01000000047e96c801000000047e96c801000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,7,31,95],⟨[],[0]⟩⟩,[(36379,.height 8),(15281,.vote 4 5),(48324,.vote 6 7),(15,.wait 6 7 6)],0x100000028a6bd11810000002495ed508100000020851d8f810000001c744784d10000001c746efe210000001863a98b410000001863a98b41000000145347a74100000016e22165810000001041f56d010000001041f56d010000000c319389010000000823802e8100000008219f82010000000000f05641000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,31,127],⟨[],[0]⟩⟩,[(41146,.height 8),(58854,.vote 4 5)],0x10000002dfbf70c010000002962c4be0100000024c992700100000020306022010000001b972dd40100000016fdfb860100000016fdfb86010000001264c938010000001b972dd4010000001264c938010000001264c938010000000dcb96ea010000000dcb96ea010000000932649c01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,39],⟨[],[0]⟩⟩,[(23649,.height 4),(39248,.height 7),(3232,.gap 4 6),(21504,.nested 5 6),(12368,.successor 6)],0x1000000322fb5ac010000002b283649010000002420b6e601000000210b8b4f810000001611b820010000001406f40001000000140709f90100000009032100010000001b0978f9010000000f053700010000000f05494f8100000006021600010000000f05494f810000000602160001000000060224a601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,47],⟨[],[0]⟩⟩,[(10768,.height 5),(53018,.height 7),(24142,.nested 5 6),(12071,.successor 6)],0x100000037f8b4318100000030d7c5938100000029b6d6f581000000249bf04f01000000239ccaed010000001e81e44681000000124e0324010000000dba825b010000001e81e4468100000016e16875c10000000dba825b0100000009270192010000000926eb9901000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,55],⟨[],[0]⟩⟩,[(7071,.height 4),(64310,.height 7),(28619,.gap 4 6)],0x100000038a6bd6a8100000030ac835b8100000028b2494c8100000024b5289b8100000018bdd52e8100000014c0b47d810000001edb290f010000000f2a2de4010000002651af4c01000000158fc586010000001bf08eb0010000000e5fd9040100000007fa32bc01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,7,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 5 6)],0x100000037f6dbc80100000031befc40010000002b871cb801000000254f3d3001000000254f3d30010000001f175da80100000018df7e200100000012a79e980100000018df7e200100000012a79e980100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,11],⟨[],[0]⟩⟩,[(22361,.height 6),(74051,.vote 3 4),(1261,.vote 4 5),(2327,.slope 5 6)],0x100000010b68b9e010000000e36cac3010000000bb709e80100000006b7883201000000047a5acc010000000437c7570100000006b7883201000000047a5acc0100000000c7ba5f01000000008526ea01000000000000000,0x318000,5⟩,
  ⟨⟨[0,1,3,3,7,15,0],⟨[],[0]⟩⟩,[(47435,.height 7),(7660,.wait 5 6 5),(44905,.nested 6 7)],0x10000002a75a9df4100000023e75a0b810000001d590a37c100000016e99027c100000016c07322c10000001046b1d18100000011aa3d7b410000000bf7152b810000000300f525010000000090c48c0100000027a1d32341000000215be595810000001b15f807c100000014eee03dc100000014c5c338c10000000e94642d810000001040521d410000000ad58c138100000001df6c0d01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,15,0],⟨[0],[]⟩⟩,[(27156,.height 6),(46608,.vote 5 6),(9808,.wait 4 5 4),(16428,.nested 5 6)],0x10000001630a4039100000012b232f6910000000f2fae5f010000000f615a8a810000000bfd3bb38100000009975bc701000000073186aa0100000005fea6eb010000000265dc70010000000ee4b518910000000c993243910000000a4daf6e9100000007fe190f01000000082fc53a8100000005fe949b810000000398b4af010000000265cdca010000000265dc4c01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,1,3,3,7,15,1],⟨[],[0]⟩⟩,[(47097,.height 7),(8158,.gap 5 6),(44745,.nested 6 7)],0x10000002774dec10100000023717490c10000001cedf54b01000000166a760541000000166a7605410000000fe6f6bf810000001154de03410000000bbac5b78100000002dff8340100000000869520010000002113d580c10000001ad3a0cb0100000014936c154100000014936c15410000000e53375f8100000010046933410000000aad9b778100000001d2cdf401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,15,3],⟨[],[0]⟩⟩,[(9418,.height 5),(38524,.height 7),(23682,.vote 6 7),(7791,.wait 5 6 5),(20584,.nested 6 7)],0x1000000299f536bd10000002443b1b9d10000001f7b4a75d1000000196544206100000019e68a6931000000140c96cb51000000100a0de7010000000c078c42010000000a0652aed1000000040288f80100000011726b11d10000000d5da938610000000ddeef81310000000a06405f510000000603b77b0100000004027a5201000000040285fa41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,15,7],⟨[],[0]⟩⟩,[(15015,.height 7),(45641,.vote 3 4),(25283,.vote 6 7),(194,.successor 4),(5273,.both 5 6),(8593,.nested 6 7)],0x10000000e34388aa10000000c86a365a10000000ade9b26a100000008863c97710000000814e86a9100000006c083a6f1000000057ca827910000000422e9482100000003603661c1000000016f7844010000000437d3cb710000000329d6fcf100000001e5fb7d910000000143f8c0210000000143e670a1000000000000000,0x0,5⟩,
  ⟨⟨[0,1,3,3,7,15,11],⟨[],[0]⟩⟩,[(13914,.height 5),(25045,.height 7),(32044,.vote 3 4),(6734,.vote 6 7),(11131,.nested 3 4),(11131,.nested 6 7)],0x10000001dbdadde2100000019630da12100000015580adc610000000f1fb9cde1000000172e5a42710000000f1fb70ec100000008e76515e100000008e763412100000007c669e601000000031c2a5c010000000dfeb48be100000007c6655221000000031c26b281000000031c2a5c01000000000000000,0x200,4⟩,
  ⟨⟨[0,1,3,3,7,15,15],⟨[],[0]⟩⟩,[(5612,.height 5),(19432,.height 7),(50059,.vote 3 4),(4435,.vote 6 7),(6643,.nested 3 4),(10231,.nested 6 7),(3589,.slope 5 6)],0x100000013527640210000001085f284210000000de8f27a6100000009c2799a910000000d5d2ec10100000008feb393c100000005e26eaae100000005e2742921000000052436af01000000020e7c460100000004236b3e21000000020e69f681000000020e7c4601000000000000000,0x10000,5⟩,
  ⟨⟨[0,1,3,3,7,15,23,0],⟨[],[0]⟩⟩,[(51388,.height 8),(11000,.nested 6 8),(37613,.nested 7 8)],0x100000030c4b7a58100000029aac9a1c10000002290db9e010000001b76ed9a4100000020b812e701000000199e24e341000000145cff9681000000128436df810000001150676f410000000bbfdd6d810000000629238f0100000004505ad801000000009ec96a010000002d5b63de810000002690da8fc10000001fc651410100000018fbc7f2410000001e3ced3f01000000177263f04100000012313ea38100000010a7daa1810000000fc36fe6410000000a824a9981000000049c2c06010000000312c80401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,15,23,0],⟨[0],[]⟩⟩,[(28986,.height 7),(34163,.vote 5 6),(9429,.gap 5 6),(27423,.nested 6 7)],0x10000001d3ba9df01000000193a390dc10000001538c83c810000001538c83c810000001137576b4100000012451b7a410000000e43aaa901000000093475c8c10000000640c906810000000408e2f20100000002ce67220100000000596f82010000001f513565410000001b7c7c550100000017a7c344c100000013d30a348100000013d30a34810000000ffe512441000000110c1533410000000d375c23010000000854df03c1000000058dea028100000003294c2d01000000021b881e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,15,23,1],⟨[],[0]⟩⟩,[(45139,.height 8),(12059,.gap 6 7),(42802,.nested 7 8)],0x100000028668a6e01000000248d3f52810000001e4faa9c01000000181215e5810000001cb3cb2801000000167636718100000011d4812f010000001038a1bb010000000f336f46810000000a4edd5101000000055957c20100000003bd784e010000000085b9660100000021f0a054810000001bf5e8510100000015fb304d810000001a9ce5900100000014a22d8c810000001000784a010000000ea77589010000000de51fc78100000009436a8501000000040b08430100000002b2058201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,15,23,3],⟨[],[0]⟩⟩,[(35273,.height 8),(31652,.gap 6 7),(33075,.nested 7 8)],0x10000001ee70010810000001af5d4e58100000017f13bdcc100000013137e8f8100000013137e8f810000000e35c1424100000011b19695c10000000cc78fd621000000047a46a7c100000003261b86810000000bd723ae01000000080eaee001000000007dc5440100000015bb442ac1000000111c697f81000000111c697f810000000c7d8ed44100000010072100410000000b68465501000000033fd97dc1000000022a90fe810000000a9cb684010000000713245801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,15,23,7],⟨[],[0]⟩⟩,[(27955,.height 8),(46522,.vote 6 7),(84,.gap 6 7),(25439,.nested 7 8)],0x10000001fd9bd7ba10000001cb9f0f2a1000000199a2469a1000000178b462d81000000161f5dc70100000013b585714100000013b7ecad410000000fe22bf1010000000c0a03f8c10000000836aa7881000000009bfba4010000000099946801000000008ff77801000000154b684d8100000011bda34d4100000011c00a89410000000e324589010000000aa2194cc10000000716bb8881000000000735b4010000000004ce7801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,15,23,11],⟨[],[0]⟩⟩,[(12683,.height 6),(12683,.height 7),(12683,.height 8),(25763,.vote 6 7),(27550,.vote 7 8),(8639,.nested 3 4)],0x100000025372372e100000020f68c3fe10000001cf3bf8821000000162a5a47010000001a8296f18100000013d816ee010000001354a0250100000011025ccc010000000b56e8880100000008812e660100000007fdb79d01000000071651550100000002d5ba22010000000f2bae698100000009ec0b770100000008812e6601000000044097330100000002d5ba220100000002d5ba2201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,15,23,15],⟨[],[0]⟩⟩,[(10890,.height 6),(10890,.height 7),(10890,.height 8),(17767,.vote 3 4),(24342,.vote 6 7),(25220,.vote 7 8)],0x1000000229f2d63810000001ef87b29810000001b51c8ef8100000014b09c9e0100000014b09c9e010000001109ea640100000012417b22010000000e9ac8e80100000009bc85f001000000074d6474010000000884f532010000000615d3b601000000026f217c010000000884f53201000000074d64740100000003a6b23a01000000026f217c01000000026f217c01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,15,23,23],⟨[],[0]⟩⟩,[(29363,.height 8),(19262,.vote 6 7),(24634,.vote 7 8),(377,.successor 4),(10256,.both 6 7),(16108,.nested 7 8)],0x10000001dad43a6010000001a652e9d010000001727e2cf0100000013dfcdc60100000013b4a8da01000000108cee290100000013e044e50100000010049d8a0100000009e7345301000000084d54380100000008cd1ff60100000006ac96f98100000002f6750a010000000981ab420100000007213e6c0100000002606a24010000000390a1e80100000002606a2401000000000000000,0x200,4⟩,
  ⟨⟨[0,1,3,3,7,15,23,31],⟨[],[0]⟩⟩,[(6220,.height 6),(11587,.height 8),(48606,.vote 3 4),(18016,.vote 6 7),(9777,.vote 7 8),(5794,.both 7 8)],0x1000000134cf87281000000114f8215810000000f520bb8810000000b571efe810000000b571efe810000000959a8a1810000000a54b7c7410000000857416a41000000055ebbe781000000042b9859c100000004c53510f10000000379b24f910000000163d89141000000042bb7b6810000000163e737410000000163e94801000000000000000,0x200000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,1,3,3,7,15,23,47],⟨[],[0]⟩⟩,[(6,.height 7),(10445,.height 8),(61620,.vote 3 4),(14792,.vote 6 7),(13138,.vote 7 8)],0x10000000dc033e0010000000c953277010000000b6a310e0100000009142e3c0100000009142e3c0100000007e92cd301000000082cb1fb010000000701b0920100000005d6af290100000004abadc00100000004ab55dc0100000003808065010000000255aaee01000000000083d601000000000057e401000000000000000,0x0,5⟩,
  ⟨⟨[0,1,3,3,7,15,23,63],⟨[],[0]⟩⟩,[(318,.height 7),(13466,.height 8),(85545,.vote 3 4),(410,.vote 6 7),(261,.slope 7 8)],0x10000000dd9109f010000000c4eb397010000000ac4568f0100000007af9c7f0100000007af9c7f0100000006253f770100000006253f7701000000049ae26f01000000049ae26f01000000031085670100000005e7313c01000000046d64ed0100000002f3989e010000000021217201000000000000000,0x20000000000,5⟩,
  ⟨⟨[0,1,3,3,7,15,23,87],⟨[],[0]⟩⟩,[(42676,.height 6),(42676,.height 8),(14647,.vote 6 7)],0x10000004c4f85c00100000042c5950801000000393ba450010000002fb1b398010000002fb1b398010000002627c2e0010000002aecbb3c010000002162ca84010000001313e170010000000e4ee914010000001fcbcd100100000017d8d9cc010000000989f0b8010000000e4ee914010000000989f0b801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,15,23,95],⟨[],[0]⟩⟩,[(57764,.height 8),(42236,.gap 6 7)],0x10000003265449c010000002bf0a07001000000257bfc44010000001f075818010000001f075818010000001892b3ec010000001d4b15a00100000016d67174010000000ba96b940100000009ed291c01000000271d9490010000001bf08eb0010000000ce94858010000000970c36801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,15,23,127],⟨[],[0]⟩⟩,[(71937,.height 8),(28063,.vote 6 7)],0x10000004c89b9a701000000447f9754010000003c7575010100000034f1234581000000335fb17f010000002b558f2c010000002e7872b90100000024dcde9f810000002028894c01000000181e66f9010000002028894c01000000181e66f901000000101444a601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,15,31],⟨[],[0]⟩⟩,[(3,.height 6),(13457,.height 7),(65126,.vote 3 4),(21414,.vote 6 7)],0x10000000f0aaded010000000d8995f1010000000c087df50100000009064dfd0100000009064dfd01000000078536010100000007854bfa01000000060433fe010000000483060901000000030204060100000000002bf201000000000000000,0x0,5⟩,
  ⟨⟨[0,1,3,3,7,15,47],⟨[],[0]⟩⟩,[(9050,.height 5),(49309,.height 7),(22413,.vote 5 6),(19228,.wait 5 6 5)],0x1000000306889a58100000029e2df9081000000235d357b810000001d0b254301000000200095a88100000019ae8570010000000f989d60010000000c3bfd8d01000000162e750dc10000000b057bce0100000006b9483d01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,15,63],⟨[],[0]⟩⟩,[(33409,.height 7),(66591,.vote 3 4)],0x1000000219a8d6b010000001ddeb698010000001a22dfc50100000012ab321f0100000012ab321f010000000eef5b4c010000000eef5b4c010000000b338479010000000b338479010000000777ada601000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,23,0],⟨[],[0]⟩⟩,[(47332,.height 7),(7953,.wait 4 5 4),(44715,.nested 6 7)],0x10000002b7cdaabe100000024f2d923a10000001e7e2f694100000017ded613210000001813288e01000000126cb088c100000012230640010000000da9c20681000000031d408dc10000000095bef60100000028901fdde10000002250fdd0a10000001c2733914100000015d2b9b6210000001651ebac0100000010f65321c10000001061c95e010000000c7e441a8100000001f1c2a1c1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,23,0],⟨[0],[]⟩⟩,[(34293,.height 6),(32575,.vote 5 6),(12385,.wait 3 4 3),(20746,.nested 5 6)],0x10000001d19e11f5100000018d19944b10000001505dc252100000010863903010000000d7f0af7810000001299afeff10000000bda335f010000000791e4b3b100000003072a62010000001329b3b6e10000001043c469610000000d7f11bfc10000000bf05cff210000000770b9dd0100000005ed2102810000000b07c5faf100000005cbde9b010000000307262dc1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,23,1],⟨[],[0]⟩⟩,[(33661,.height 7),(34502,.wait 4 5 4),(31836,.nested 6 7)],0x100000018a2550d4100000015c2fdfb410000001178d3468100000010ad2d7c81000000077220c00100000006a67af60100000016aeae64a100000009b5f15e01000000094041be8100000000686d660100000013ed11b0410000000fd71dae810000000f3fae97810000000638d88e0100000005a169770100000015a99ce5a100000008e5169201000000086f66f281000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,23,3],⟨[],[0]⟩⟩,[(10904,.height 4),(43030,.height 7),(14732,.vote 6 7),(8453,.wait 4 5 4),(22881,.nested 6 7)],0x10000002c3b9c059100000026348b9b9100000020e7d2ddb10000001dc86043e1000000177666b3d100000012f5849c4100000018e14a7a510000000f66725b810000000b4266bd710000000480ef5e0100000012f581304100000010459229e100000009f3a0620100000007b32e31410000000d9ef40f510000000664939f810000000480fc6cc1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,23,7],⟨[],[0]⟩⟩,[(5843,.height 6),(37536,.height 7),(11940,.vote 6 7),(18329,.both 4 5),(8491,.successor 5),(17860,.nested 6 7)],0x1000000261292bb1100000021397d72110000001c86f336610000001b974bff910000001287b289c100000011543a7d1100000015caecabf10000000cff27b5810000000afeaff6c10000000465dea8010000000ea90822010000000698e69da10000000afec246410000000465ed4e010000000465e150a1000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,23,11],⟨[],[0]⟩⟩,[(10664,.height 6),(10664,.height 7),(47228,.vote 4 5),(31443,.vote 6 7)],0x10000001573ca7001000000131197800100000010af6490010000000e4d31a0010000000beafeb0010000000988cbc0010000000857b24801000000072698d00100000003934c6801000000026232f00100000004c465e00100000003934c6801000000026232f001000000000000000,0x8000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,1,3,3,7,23,15],⟨[],[0]⟩⟩,[(11624,.height 6),(11624,.height 7),(45480,.vote 4 5),(31273,.vote 6 7)],0x100000017622cf00100000014c90b8001000000122fea10010000000f96c8a0010000000cfda730010000000a6485c0010000000917f5080100000007cb64500100000003e5b22801000000029921700100000003e5b228010000000299217001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,23,23],⟨[],[0]⟩⟩,[(29834,.height 6),(29834,.height 7),(10497,.vote 4 5),(29834,.wait 4 5 4)],0x10000002efddeb2c10000002852c136c100000021f7b409810000001ea2254b81000000140158740100000010abc9b6010000001ef2359a4100000010abc9b6010000001173f27ae100000006ab1d7c010000001173f27ae100000006ab1d7c01000000074b3e1981000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,23,31],⟨[],[0]⟩⟩,[(17484,.height 6),(17484,.height 7),(32694,.vote 4 5),(14856,.vote 6 7),(17484,.wait 4 5 4)],0x10000001d7e3d52810000001995cc0a8100000015dc46790100000013e80dd5010000000dad8c7c010000000bb953d80100000013ac81b0810000000bb953d8010000000a22f2a10100000003e871480100000003e8714801000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,23,55],⟨[],[0]⟩⟩,[(5053,.height 4),(65891,.height 7),(29056,.wait 4 5 4)],0x10000003b18c24d01000000332b08ed010000002b8b495d01000000276d6dc4010000001b13e2fd0100000016f60764010000002759c476010000001617784b010000001cb37f38010000000eba503201000000083baf2e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,23,63],⟨[],[0]⟩⟩,[(37500,.height 7),(62500,.vote 4 5)],0x100000025b7f3d401000000218711a0010000001d562f6c0100000019254d380100000014f46b040100000010c388d00100000010c388d0010000000c92a69c010000000c92a69c010000000861c46801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,31,0],⟨[],[0]⟩⟩,[(51473,.height 7),(48527,.nested 6 7)],0x1000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,0],⟨[0],[]⟩⟩,[(51473,.height 6),(48527,.nested 5 6)],0x10000002b4f0ce98100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,1],⟨[],[0]⟩⟩,[(51406,.height 7),(48594,.nested 6 7)],0x10000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,3],⟨[],[0]⟩⟩,[(52688,.height 7),(47312,.nested 6 7)],0x10000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,7],⟨[],[0]⟩⟩,[(52490,.height 7),(47510,.nested 6 7)],0x10000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,11],⟨[],[0]⟩⟩,[(40006,.height 7),(26429,.vote 6 7),(15784,.nested 3 4),(17781,.nested 6 7)],0x10000002461b207c10000001fe91d55c10000001be16e01c1000000132fdb9ba10000001d3fb9e90100000013df018f410000000f597aa7c10000000ee73ee18100000004f7b986010000000e588d57010000000773b1c04100000004f7cbd581000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,31,15],⟨[],[0]⟩⟩,[(24262,.height 7),(25562,.vote 3 4),(28609,.vote 6 7),(10783,.nested 3 4),(10783,.nested 6 7)],0x100000015b125398100000012fb0107810000001091fd18c10000000b4c44d66100000011795a39010000000c0d13a9c10000000909d109410000000909cf34810000000303464a010000000484e3f0c1000000030342a081000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,31,23],⟨[],[0]⟩⟩,[(17403,.height 6),(17403,.height 7),(30662,.vote 4 5),(17127,.vote 6 7),(17403,.gap 4 5)],0x10000001d2c8eaf010000001948bfed010000001564f12b01000000137309ca010000000d9d53a7010000000bab6c4601000000137309ca010000000bab6c460100000003e3cec20100000009b984e50100000003e3cec201000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,3,7,31,31,0],⟨[],[0]⟩⟩,[(51410,.height 8),(41902,.nested 6 8),(6688,.nested 7 8)],0x100000034d86b25810000002dbe061d0100000026a3a114810000001f893c0c010000001f893c0c01000000186ed70381000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e810000001d0537e2010000001d0537e201000000163b812581000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,1,3,3,7,31,31,0],⟨[0],[]⟩⟩,[(32815,.height 7),(35296,.nested 5 6),(31889,.nested 6 7)],0x10000001dc5400a010000001936514c4100000014a7628e8100000014a7628e81000000101873d0c1000000101873d0c10000000c85f9fb01000000016f32af810000000a4689f8010000000034fc74010000002130c249c10000001cbc51c6010000001847e1424100000013d370be8100000013d370be810000000f5f003ac10000000f5f003ac10000000be7049f01000000010539c78100000009dc911001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,1],⟨[],[0]⟩⟩,[(51354,.height 8),(42015,.nested 6 8),(6631,.nested 7 8)],0x10000003208a81d010000002da759ab81000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c01000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f6810000001d0926f681000000163d6f8801000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,3],⟨[],[0]⟩⟩,[(34101,.height 8),(33597,.nested 6 7),(32302,.nested 7 8)],0x1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,7],⟨[],[0]⟩⟩,[(35577,.height 8),(32233,.nested 6 7),(32190,.nested 7 8)],0x100000022505ed4010000001e568119010000001a5ca35e010000001795c2810100000015c947340100000012b5a71f8100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f41000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,11],⟨[],[0]⟩⟩,[(19345,.height 6),(34821,.height 8),(4048,.vote 6 7),(26309,.vote 6 8),(15476,.nested 7 8)],0x10000003490e0f0010000002e832d4e01000000287579ac0100000022306d5681000000234528d8010000001cc8c3cf010000001beb610101000000164c5ec6010000000acf530f010000000cf8ca12010000000452ee06010000001422e7c3010000000fcff9bd010000000b7d0bb7010000000452ee06010000000452ee0601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,31,31,15],⟨[],[0]⟩⟩,[(19238,.height 6),(7355,.height 7),(28744,.height 8),(22413,.vote 6 7),(12744,.vote 7 8),(9506,.nested 7 8)],0x1000000381734cf2100000031e80084210000002bb8cc3921000000257e463401000000256cbb3c810000001f8184f3010000001f29938581000000193e5d3c010000000ce2e536410000000ac0049a01000000044ccea40100000011332840810000000ce65d4601000000044cc75101000000044ccea401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,23],⟨[],[0]⟩⟩,[(18973,.height 6),(10538,.height 7),(25721,.height 8),(24753,.vote 6 7),(13268,.vote 7 8),(6748,.nested 7 8)],0x10000003817538c8100000031eb204c810000002bbeed0c81000000257f8cdd010000002582a325810000001f566fe5810000001f4e8ba201000000195a809a810000000cb8ee6a010000000a9a1c0301000000043da4ce0100000010f69338010000000cb8ee6a01000000043da4ce01000000043da4ce01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,31],⟨[],[0]⟩⟩,[(18742,.height 6),(18742,.height 7),(18742,.height 8),(27685,.vote 6 7),(16089,.vote 7 8)],0x1000000388dbfb60100000032451c30010000002bfc78aa0100000025b3d5240100000025b3d524010000001f6b319e010000001f6b319e0100000019228e18010000000c91470c010000000a79108a0100000004306d04010000000c91470c0100000004306d040100000004306d0401000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,0],⟨[],[0]⟩⟩,[(50296,.height 9),(4841,.nested 7 9),(44863,.nested 8 9)],0x100000039b1ee4b8100000032af70a5810000002bacf2ff8100000024aa75598100000024aa7559810000001da7f7b3810000001da7f7b38100000016a57a0d810000000fa2fc67810000001321f6c8c10000000ccc99d081000000019e011b810000000021dfe00100000038e6af0b8100000031f52155810000002b03939f81000000241205e981000000241205e9810000001d207833810000001d20783381000000162eea7d810000000f3d5cc78100000012cd4718c10000000c88da1081000000015a415b81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,0],⟨[0],[]⟩⟩,[(47579,.height 8),(5067,.wait 6 7 6),(47355,.nested 7 8)],0x10000002feda6ad410000002949b2140100000022a5bd7ac100000022a5bd7ac10000001c01c8e1810000001c01c8e181000000156b6d5ee10000000eb9dfaf010000001245c798c10000000c32cad0810000000156c44f41000000000cd140010000003644b3c6810000002fa727cd4100000029099bd401000000226c0fdac1000000226c0fdac10000001bce83e1810000001bce83e181000000153e90fee10000000e936bef010000001225bc78c10000000c19285081000000013d21cf41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,1],⟨[],[0]⟩⟩,[(50933,.height 9),(5668,.nested 7 9),(43399,.nested 8 9)],0x1000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab9753010000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,3],⟨[],[0]⟩⟩,[(51370,.height 9),(7375,.nested 7 9),(41255,.nested 8 9)],0x10000003801df9b0100000032442a7d010000002de2498f8100000026c8c0410100000026c8c041010000001faf36f2810000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df781000000240739050100000024073905010000001d3c1412810000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,7],⟨[],[0]⟩⟩,[(47263,.height 9),(7821,.wait 7 8 7),(44916,.nested 8 9)],0x100000031fbae22810000002cb3799581000000276b45088100000023cf6aaf81000000214ce361810000001d45f27b810000001d45f27b8100000016d17765e1000000103302138100000011836c59010000000bd9b6dc0100000002f6176ec100000000864be20100000021731536810000001b2cc2f3810000001b2cc2f38100000014fb6dcee10000000ea01e6d810000001033aea4010000000acd1f180100000001e97faac1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,11],⟨[],[0]⟩⟩,[(47707,.height 9),(9114,.wait 7 8 7),(43179,.nested 8 9)],0x100000032839a41210000002d2eb1c02100000027d9c93f2100000021ea75300100000024ee8ef6a10000001e64cf59610000001bfb2120e100000017f38528e10000001151501ee10000001192142dc10000000c0d157e81000000040ce60ae1000000010318200100000020945951410000001a8c25c401000000149c67a3810000000e7bbea9810000000f0a57ddc10000000a06e53e81000000023a6cb581000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,1,3,3,7,31,31,63,15],⟨[],[0]⟩⟩,[(47609,.height 9),(9131,.wait 7 8 7),(43260,.nested 8 9)],0x100000031fc6373d10000002caa48b8d100000027582dfdd100000021d2815b51000000226d3711d10000001e5087c3d10000001be5b0e9d100000017e182b67100000011417b73d1000000117fb433010000000bfd6b7c0100000004016cee9100000000f8da0e010000001a98e3d08100000014a64bca210000000e82b18e810000000f119310010000000a0bb76001000000023b7d1741000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,23],⟨[],[0]⟩⟩,[(47540,.height 9),(9143,.wait 7 8 7),(43317,.nested 8 9)],0x1000000317e65e6d10000002c2e448ad100000026de232ed100000021c1a51f710000002126bb39910000001bd699dd910000001e4241751100000017d4d5a67100000011365725910000001172c3d2410000000bf263ff8100000003f95a23d100000000f1a45a010000001aa1dbf98100000014ad4257e10000000e879604010000000f16a8f1410000000a0f1b4b81000000023c3d5c41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,31],⟨[],[0]⟩⟩,[(47423,.height 9),(9163,.wait 7 8 7),(43414,.nested 8 9)],0x100000030f018a4d10000002ba35037d1000000265687cad10000002109bf5dd10000002109bf5dd10000001bbcf6f0d10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,63],⟨[],[0]⟩⟩,[(16152,.height 7),(16152,.height 8),(16152,.height 9),(29309,.vote 7 8),(22235,.vote 8 9)],0x1000000345942a8010000002eeeec5001000000298495f801000000241a3fa001000000241a3fa0010000001eafe948010000001eafe94801000000194592f00100000015a95960010000000e70e640010000000ad4acb00100000009068fe801000000039c3990010000000ad4acb001000000039c399001000000039c399001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,95],⟨[],[0]⟩⟩,[(39222,.height 8),(39222,.height 9),(21556,.vote 6 7)],0x10000005348dba6010000004a848ea20100000041c0419e0100000038fbf49a0100000038fbf49a010000003037a796010000003037a7960100000027735a92010000001d3900b8010000001d3900b80100000015eac08a010000000d2673860100000008c44d04010000000d2673860100000008c44d0401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,127],⟨[],[0]⟩⟩,[(36937,.height 8),(36937,.height 9),(26127,.vote 6 7)],0x10000004e6ebeb101000000462d315b010000003deba4050100000035aa16af0100000035aa16af010000002d688959010000002d688959010000002526fc03010000001b852c74010000001ce56ead0100000014a3e157010000000c6254010100000008418d560100000008418d5601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,7,31,31,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,95],⟨[],[0]⟩⟩,[(42251,.height 6),(50596,.height 8),(4769,.nested 6 7),(2384,.successor 7)],0x10000005767376b810000004d06d7ae8100000042a677f181000000384618348100000038461834810000002de5b877810000002de5b8778100000023eba9f741000000102a030e010000001af0ccbfe10000000ac6b678010000000ac6ba2181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,31,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 6 7)],0x100000053488ebe810000004a6a056b81000000418b7c188100000038acf2c58100000038acf2c5810000002fce6972810000002fce69728100000026efe01f810000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,0],⟨[],[0]⟩⟩,[(51515,.height 8),(48485,.nested 7 8)],0x100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff807010000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,0],⟨[0],[]⟩⟩,[(51515,.height 7),(48485,.nested 6 7)],0x10000003275e979410000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff807010000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,1],⟨[],[0]⟩⟩,[(51473,.height 8),(48527,.nested 7 8)],0x100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,3],⟨[],[0]⟩⟩,[(51406,.height 8),(48594,.nested 7 8)],0x10000003560a913810000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,1,3,3,7,31,63,7],⟨[],[0]⟩⟩,[(52677,.height 8),(47323,.nested 7 8)],0x10000003524430a410000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,11],⟨[],[0]⟩⟩,[(52626,.height 8),(47374,.nested 7 8)],0x10000003432316f810000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,15],⟨[],[0]⟩⟩,[(52490,.height 8),(47510,.nested 7 8)],0x100000033952594010000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,23],⟨[],[0]⟩⟩,[(52385,.height 8),(47615,.nested 7 8)],0x1000000330193de410000002d26d4ab41000000274c15784100000021aa19372100000020ffd061810000001b25112e810000001dce348501000000169ee3a6c10000000f6f92c8810000000110f10c010000001a9b61610100000013f48908c10000000d4db0b081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,31],⟨[],[0]⟩⟩,[(54717,.height 8),(45283,.nested 7 8)],0x1000000358f52e0810000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,0],⟨[],[0]⟩⟩,[(51445,.height 9),(41796,.nested 7 9),(6759,.nested 8 9)],0x10000003c042d10a100000034e907c5610000002dcde27a2100000026b2bd2ee100000026b2bd2ee10000001f9797e3a10000001f9797e3a1000000187c72986100000011614d4d21000000032b02b6a10000000cf837960100000000a55dfc010000003827236681000000315ead19410000002a9636cc0100000023cdc07ec100000023cdc07ec10000001d054a31810000001d054a3181000000163cd3e4410000000f745d970100000001e370fc810000000bad7b9e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,0],⟨[0],[]⟩⟩,[(32148,.height 8),(35933,.nested 6 7),(31920,.nested 7 8)],0x100000021629913c10000001ce686d3c1000000186a7493c1000000186a7493c100000013ee6253c100000013ee6253c10000000f725013c10000000bf7411d8100000000fd160a010000000a24389181000000000d0bd80100000025906443c1000000211ad7efc10000001ca54b9bc1000000182fbf47c1000000182fbf47c100000013ba32f3c100000013ba32f3c10000000f44a69fc10000000bd01d958100000000e2fe5a010000000a0a20e181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,1],⟨[],[0]⟩⟩,[(51410,.height 9),(41902,.nested 7 9),(6688,.nested 8 9)],0x1000000393bba490100000034d86b25810000002dbe061d0100000026a3a1148100000026a3a114810000001f893c0c010000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e8100000023ceee9e810000001d0537e2010000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,3],⟨[],[0]⟩⟩,[(51354,.height 9),(42015,.nested 7 9),(6631,.nested 8 9)],0x100000037c5e80b010000003208a81d010000002da759ab81000000268e284101000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de650100000023d4de65010000001d0926f6810000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,7],⟨[],[0]⟩⟩,[(35533,.height 9),(32308,.nested 7 8),(32159,.nested 8 9)],0x1000000271d106be1000000232474f4e10000001f2bd97de10000001c65ef35e10000001a99e56f6100000017874edba100000017874edba100000012a8ae81610000000eb123de210000000325b7bba10000000a88f8ce0100000000c10fd40100000019211310c100000014a2faa08100000014a2faa0810000001024e230410000000c8ddf770100000001c38328810000000906d92601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,11],⟨[],[0]⟩⟩,[(70654,.height 7),(18041,.height 9),(11305,.nested 8 9)],0x10000005613cba2a10000004c2a360da10000004240a078a1000000382e9cda4100000038f8c309210000002ebe5161610000002e1c993be10000002483dfb9a10000001a496e11e100000005d48ac26100000012cdba740100000001816fe0010000003289395241000000290f7f9a810000001f95c5e2c1000000161c0c2b01000000032898bb810000000fcadab401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,15],⟨[],[0]⟩⟩,[(70776,.height 7),(17899,.height 9),(11324,.nested 8 9)],0x100000055eacf63010000004c01cc4a010000004218c931010000003822464881000000384ac5b7010000002eb2c17b010000002e10c3c1010000002478bf85010000001a3ebd8f0100000005cab9a30100000012c248c4010000000178397a0100000029218986010000001fa3a44d010000001625bf14010000000329f4a2010000000fd1d5d001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,23],⟨[],[0]⟩⟩,[(70937,.height 7),(17713,.height 9),(11350,.nested 8 9)],0x100000055bdaf43410000004bd563454100000041ed174741000000381253080100000037e9bbcbc10000002e016fcdc10000002ea3ccbec1000000246a5248410000001a30d7d1c100000005bde2e4c100000012b33c3a01000000016c18020100000029398a8b010000001fb61c15810000001632ada001000000032bd0b5010000000fdb0c3601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,31],⟨[],[0]⟩⟩,[(71138,.height 7),(17480,.height 9),(11382,.nested 8 9)],0x1000000558baa16410000004ba448784100000041bce6da4100000037d5853c4100000037d5853c410000002dee239e410000002dee239e4100000024582b10c10000001a1f60624100000005adcb054100000012a068e401000000015cee2c010000001fcd156e810000001642c1d601000000032e1aa5010000000fe68c8c01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,1,3,3,7,31,63,63,63],⟨[],[0]⟩⟩,[(41951,.height 7),(29024,.height 8),(29024,.height 9)],0x10000006494f2f5010000005967f468010000004e3af5db01000000430df74e01000000430df74e0100000037e0f8c10100000037e0f8c1010000002cb3fa34010000002186fba7010000001037eaa00100000013d4871081000000067cc4400100000013d4871081000000067cc440010000000960749a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,0],⟨[],[0]⟩⟩,[(50376,.height 10),(4908,.nested 8 10),(44716,.nested 9 10)],0x100000040daf9540100000039d6c43a0100000032d28f20010000002bce5a06010000002bce5a060100000024ca24ec0100000024ca24ec010000001dc5efd20100000016c1bab8010000000fbd859e01000000132914af010000000cd465aa0100000001b51b6a01000000002b07a0010000003fc347c40100000038d4967a0100000031e5e530010000002af733e6010000002af733e6010000002408829c010000002408829c010000001d19d15201000000162b2008010000000f3c6ebe0100000012bd819f010000000c7e566a01000000015f0c2a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,0],⟨[0],[]⟩⟩,[(47611,.height 9),(5101,.wait 7 8 7),(47287,.nested 8 9)],0x100000036a2cb59810000002ffe68e341000000295a066d01000000295a066d0100000022b5a3f6c100000022b5a3f6c10000001c11418081000000157a8f7ca10000000ec87c94010000001249def5c10000000c376d5681000000016456c2c100000000128a18010000003cceac33c100000036338ec9810000002f98715f4100000028fd53f50100000028fd53f5010000002262368ac10000002262368ac10000001bc71920810000001539ac28a10000000e90de4c01000000121b85b9c10000000c12592681000000013f4292c1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,1],⟨[],[0]⟩⟩,[(50938,.height 10),(5626,.nested 8 10),(43436,.nested 9 10)],0x10000003f3da800810000003aeb3a270100000033daf5e4810000002ccab1a2010000002ccab1a20100000025ba6d5f8100000025ba6d5f810000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f50810000002ab1f74a010000002ab1f74a0100000023d75f438100000023d75f43810000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,3],⟨[],[0]⟩⟩,[(50933,.height 10),(5668,.nested 8 10),(43399,.nested 9 10)],0x10000003ddf863681000000382e51c78100000033dc11b4c10000002ccbe8e9810000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd810000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,7],⟨[],[0]⟩⟩,[(9722,.height 8),(46572,.height 10),(43706,.nested 9 10)],0x100000041c66371010000003b7bcddf010000003531384d01000000308772d5010000002e163aae010000002904412f810000002904412f8100000021810f8a0100000019fddde481000000127aac3f0100000013eb2132810000000d7e159b01000000037448f40100000000a3fe6c010000002d537ab901000000262248498100000026224849810000001ef115da0100000017bfe36a81000000108eb0fb0100000012512524810000000c3618c301000000022c4c1c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,11],⟨[],[0]⟩⟩,[(9658,.height 8),(46562,.height 10),(43780,.nested 9 10)],0x100000040d7c504010000003a8f4d70010000003446d5dc010000002d61cc7e810000003070a56e0100000028ef0a4701000000267cc32101000000216d6f200100000019ebd3f901000000126a38d20100000013e70d7f010000000d79c3a6010000000367028401000000009f2ff4010000002d54b5aa010000002622b27d010000001ef0af500100000017beac2301000000108ca8f6010000001259159d010000000c3b63be010000000228a29c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,15],⟨[],[0]⟩⟩,[(9688,.height 8),(46490,.height 10),(43822,.nested 9 10)],0x1000000405a58dc810000003a1314e68100000033cbd0f0810000002d504f90c10000002ded07ce0100000028df345281000000266c535d81000000215e7fe20100000019ddcb7181000000125d17010100000013db4041810000000d6fb8d901000000035bae20010000000098aa08010000002630372e810000001efbd7c20100000017c7785581000000109318e901000000125d972d810000000c3e64c901000000022a5a1001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,23],⟨[],[0]⟩⟩,[(11554,.height 8),(46851,.height 10),(41595,.nested 9 10)],0x10000004350defd810000003cc9e3fe810000003642e8ff810000002fed83c9e10000002f58c26dc100000028d1c76ec10000002b24ccdf4100000023744f28010000001bc3d170c1000000141353b981000000145e8943c10000000df89b928100000004b2584b01000000012cc030010000002617b428410000001efd96890100000017e378e9c100000010c95b4a81000000116ea8cbc10000000b9f1b32810000000295200c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,31],⟨[],[0]⟩⟩,[(11570,.height 8),(46779,.height 10),(41651,.nested 9 10)],0x100000042d878d8c10000003c531801c100000035cdb72ac10000002f485653c10000002f485653c100000028c2f57cc100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,63],⟨[],[0]⟩⟩,[(11494,.height 8),(47126,.height 10),(41379,.nested 9 10)],0x1000000421749e4010000003b8a28300100000034fd067c010000002e6fe4c8010000002e6fe4c80100000027e2c3140100000027e2c314010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,127],⟨[],[0]⟩⟩,[(33333,.height 8),(33333,.height 9),(33333,.height 10)],0x10000006ed386f64100000063a6886941000000587989dc410000004d4c8b4f410000004d4c8b4f41000000421f8cc241000000421f8cc24100000036f28e35410000002bc58fa8410000002186fba7010000001a13a7490100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,191],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000737be76001000000684ee180010000005d21dba00100000051f4d5c00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,255],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000743aa38001000000690d9da0010000005de097c00100000052b391e00100000052b391e00100000047868c000100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,1,3,3,7,31,63,63,127,383],⟨[],[0]⟩⟩,[(50000,.height 8),(50000,.height 10)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,127,511],⟨[],[0]⟩⟩,[(100000,.height 10)],0x10000007aef40a0010000006fc23ac001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000327bffb3810000002b5edb8b010000002b5edb8b010000002441b762810000002441b762810000001d24933a0100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e4010000002f63f40781000000289ed12b01000000289ed12b0100000021d9ae4e8100000021d9ae4e810000001b148b7201000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa01000000311676c5410000002a164fe0810000002a164fe081000000231628fbc1000000231628fbc10000001c160217010000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000030b629734100000029c0b5d08100000029c0b5d08100000022cb422dc100000022cb422dc10000001bd5ce8b0100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,1],⟨[],[0]⟩⟩,[(51515,.height 9),(48485,.nested 8 9)],0x10000003df99fbb4100000039928f4a010000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,3],⟨[],[0]⟩⟩,[(51473,.height 9),(48527,.nested 8 9)],0x10000003c9103728100000036d05bef81000000326acc03c10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,7],⟨[],[0]⟩⟩,[(51387,.height 9),(48613,.nested 8 9)],0x10000003aa51bb68100000034e6ea15810000002f28b874810000002b3a22e8810000002882b8c90100000024203c37c100000024203c37c10000001d0655870100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c100000021f4ae89c10000001b2a253b01000000145f9bec410000000d95129d81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,11],⟨[],[0]⟩⟩,[(52753,.height 9),(47247,.nested 8 9)],0x10000003b9248440100000035ad01c1010000002fc7bb3e0100000029397ccf610000002c86546981000000254f1e0f4100000022ab3e60c10000001e17e7b50100000016e0b15ac10000000fa97b0081000000013b0e4c01000000279a1b398100000021006c05410000001a66bcd10100000013cd0d9cc10000000d335e6881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,15],⟨[],[0]⟩⟩,[(52677,.height 9),(47323,.nested 8 9)],0x10000003b075ce9410000003524430a410000002f41292b410000002925a576e100000029cee2f701000000253e44184100000022994e17c10000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,23],⟨[],[0]⟩⟩,[(52632,.height 9),(47368,.nested 8 9)],0x10000003a86df3c0100000034a50ef4010000002ec33eac010000002919e5f50100000028707f4201000000228eaefa01000000253449c6010000001dffac180100000016cb0e6a010000000f9670bc01000000012d35600100000021160ef6010000001a780bf80100000013da08fa010000000d3c05fc01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,31],⟨[],[0]⟩⟩,[(52542,.height 9),(47458,.nested 8 9)],0x100000039f66526810000003417280c810000002e37eaf2810000002858add8810000002858add881000000227970be81000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,63],⟨[],[0]⟩⟩,[(54717,.height 9),(45283,.nested 8 9)],0x10000003bacca2781000000358f52e0810000002f71db9981000000295464528100000029546452810000002336ed0b810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,1,3,3,7,31,63,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de0100000050dc5bfe0100000045af561e0100000045af561e010000003a82503e010000003a82503e010000002f554a5e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,7,31,63,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,3,11],⟨[],[0]⟩⟩,[(44348,.height 5),(17639,.vote 3 4),(25342,.nested 3 4),(12671,.successor 4)],0x10000002091dd68810000001b9d0ef48100000018c80844010000000a9edbd50100000011b3778ac10000000714928e01000000071499e101000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,3,15],⟨[],[0]⟩⟩,[(34823,.height 5),(65177,.vote 3 4)],0x10000001b3e0ee3010000001759c39e0100000013757859010000000bace1cf010000000bace1cf0100000007c8968a01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,0],⟨[],[0]⟩⟩,[(51302,.height 5),(48698,.nested 4 5)],0x1000000240d6363810000001cf54f9e0100000015dd3bd8810000000ec528130100000000950088010000002203e187810000001b364e06010000001468ba84810000000d9b270301000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,0,1],⟨[0],[]⟩⟩,[(13334,.height 4),(10608,.height 5),(46443,.vote 3 4),(20586,.vote 4 5),(6929,.nested 3 4),(2101,.both 4 5)],0x1000000116c4ddbe10000000e84ebf9010000000b9d8a162100000005cec6506100000009a52ea55100000007be69a8a100000006740468f100000004d703a00100000001ef9c522100000009addc936100000007be48d99100000005ceb51fc100000001ef8dac2100000003df338f0100000002e766ab4100000001ef99c781000000000000000,0x700,6⟩,
  ⟨⟨[0,1,3,7,0,3],⟨[0],[]⟩⟩,[(28590,.height 5),(17669,.vote 4 5),(27795,.nested 3 4),(25946,.both 4 5)],0x100000013369870810000000f3dd2dc410000000ad7ee41c1000000020c250cc10000001655e4d0c1000000122838c1810000000e311c356100000009cce0a3010000000104697e410000000bae61a26100000007cab1c70100000000035210410000000ba61479c100000007c40da681000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,0,7],⟨[0],[]⟩⟩,[(14228,.height 4),(7905,.height 5),(50913,.vote 3 4),(20630,.vote 4 5),(6324,.nested 3 4)],0x10000000fe6c724010000000d40509e010000000a99da1801000000054ced0c0100000009b7cd710100000007f3798b01000000062f25a501000000046ad1bf0100000001c453e601000000054cde660100000001c445400100000001c453e601000000000000000,0x1c00,6⟩,
  ⟨⟨[0,1,3,7,0,15],⟨[0],[]⟩⟩,[(7209,.height 4),(7209,.height 5),(60303,.vote 3 4),(25278,.vote 4 5)],0x10000000b47841a0100000009ab038401000000080e82ee0100000004d581c20100000004d581c20100000004074177010000000339012c01000000026ac0e101000000019c809601000000019c809601000000000000000,0x1c000,6⟩,
  ⟨⟨[0,1,3,7,0,16],⟨[0],[]⟩⟩,[(33302,.height 5),(49671,.nested 3 4),(17027,.successor 4)],0x10000001e041406010000001700e119c10000000ffdae2d8100000001f74855010000002f6d498e4100000026ab484f010000001de9470fc1000000152745d08100000003a343520100000022b1ddef410000001bc17e590100000014d11ec2c10000000de0bf2c81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,0,17],⟨[0],[]⟩⟩,[(33151,.height 5),(49672,.nested 3 4),(17177,.successor 4)],0x10000001dfb442a0100000016f816bc010000000ff4e94e0100000001ee8e72010000002f312f34010000002677c164010000001dbe5394010000001504e5c40100000003920a24010000001bc1a2f80100000014d13a3a010000000de0d17c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,0,19],⟨[0],[]⟩⟩,[(32669,.height 5),(49675,.nested 3 4),(17656,.successor 4)],0x10000001ddf2bc80100000016dc0ed4c10000000fd8f1e18100000001d2b7fb010000002e7142834100000025d337cf010000001d352d1ac10000001497226681000000035b0cfe0100000014d18c9fc10000000de1086a81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,0,23],⟨[0],[]⟩⟩,[(31495,.height 5),(49683,.nested 3 4),(18822,.successor 4)],0x10000001d9a9ef4010000001697adf2c10000000f94bcf181000000018edaef010000002c9e0e05410000002442acbf010000001be74b78c1000000138bea328100000002d527a6010000000de19ae681000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,0,31],⟨[0],[]⟩⟩,[(30912,.height 5),(49701,.nested 3 4),(19388,.successor 4)],0x10000001d765085010000001673bb11410000000f71259d81000000016bfab6010000002a717501c100000022364e770100000019fb27ec4100000011c00161810000000293689801000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,1,3,7,1],⟨[],[0]⟩⟩,[(52542,.height 5),(47458,.nested 4 5)],0x1000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,3,0],⟨[],[0]⟩⟩,[(33254,.height 6),(34576,.nested 4 5),(32169,.nested 5 6)],0x10000001ac0b5a741000000162336e281000000127d06a9c10000000ce839590100000001be9eb7810000000f18d017010000000a253c9401000000003e158e0100000019a954a841000000152ae0aa8100000011a3bb38c10000000c2df8af010000000142739b810000000e7d9a340100000009a9117801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,3,0],⟨[0],[]⟩⟩,[(24764,.height 5),(25137,.vote 3 4),(27365,.vote 4 5),(8119,.nested 3 4),(14615,.nested 4 5)],0x100000013f687e6010000001103906a010000000d9c74438100000006ce3bf681000000078fbded4100000005abcee7210000000244bafe010000000cee4840410000000ae39bee01000000091301f10100000006ce4349810000000244c5fa81000000036712fec10000000244b75481000000000000000,0x40,4⟩,
  ⟨⟨[0,1,3,7,3,1],⟨[],[0]⟩⟩,[(33187,.height 6),(34601,.nested 4 5),(32212,.nested 5 6)],0x100000018e147e381000000161230f981000000126dca84410000000cda6b698100000001b3ad34010000000f0bc26a410000000a1a6faf810000000037ca3a01000000153308118100000011aa86b9410000000c330cbb81000000014418c0010000000e8048d94100000009aadb3b81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,3,3],⟨[],[0]⟩⟩,[(32890,.height 6),(17972,.vote 4 5),(18944,.vote 4 6),(10783,.nested 4 5),(19410,.nested 5 6)],0x10000001b992907c100000017ec2b79c1000000151722f4810000001092305dc100000007884b30410000000c0d3848c10000000909ec8081000000030354f0010000000c0d25f9410000000909ddda8100000003034d9d010000000484e3f0c1000000030342a081000000000000000,0x6,4⟩,
  ⟨⟨[0,1,3,7,3,7],⟨[],[0]⟩⟩,[(8644,.height 5),(20190,.height 6),(35069,.vote 4 5),(17329,.vote 5 6),(8663,.nested 4 5),(10105,.both 5 6)],0x1000000181b2b065100000014e238805100000011fc7c3ae10000000e859347a10000000742c213e1000000084e16d151000000060cfdc361000000026b9124a10000000742dfd9c1000000026b9fcaa1000000026ba04481000000000000000,0x80,4⟩,
  ⟨⟨[0,1,3,7,3,15],⟨[],[0]⟩⟩,[(14816,.height 6),(51498,.vote 4 5),(31876,.vote 5 6),(1810,.both 5 6)],0x10000000e9de1f9010000000cf5fe59010000000b51e919a100000009a6371901000000064ed317c100000005d43988a100000004601ebea100000002efd25541000000006f2e6d41000000000000000,0x100000,5⟩,
  ⟨⟨[0,1,3,7,3,19],⟨[],[0]⟩⟩,[(14599,.height 4),(52723,.height 6),(21785,.nested 4 5),(10893,.successor 5)],0x100000035bccdf1810000002e36b4e38100000028841413410000001f2a870d410000000e065adc010000001f2a772ec1000000175fd8ede100000009598824010000000e0651b44100000009598bcd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,3,23],⟨[],[0]⟩⟩,[(38992,.height 6),(49823,.nested 4 5),(11185,.successor 5)],0x10000001e4267d58100000019e6d5e581000000182fa1fbc1000000112fb20581000000032fd21901000000233ccf1661000000192b6f59210000000637211a010000000deb9e6081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,3,31],⟨[],[0]⟩⟩,[(31486,.height 6),(49852,.nested 4 5),(18662,.successor 5)],0x10000001a0cee180100000016881bbe01000000167dc7b3010000000f7e770a01000000017fd5b8010000001aa0213301000000123a62ba0100000002ddcb9001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,0],⟨[],[0]⟩⟩,[(34101,.height 6),(33597,.nested 4 5),(32302,.nested 5 6)],0x10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,0],⟨[0],[]⟩⟩,[(27652,.height 5),(46039,.vote 3 4),(26,.nested 3 4),(26283,.nested 4 5)],0x1000000173fc1e701000000136ca2fec10000000f99b3b20100000007f316aa8100000000520ddc01000000004e55b60100000019b25f1c4100000016066b0f01000000125a7701c10000000eaeb2900100000007566b3e810000000001dc1301000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,7,7,1],⟨[],[0]⟩⟩,[(39788,.height 6),(23685,.vote 4 6),(13045,.nested 4 5),(23481,.nested 5 6)],0x10000001fdb09d1c10000001c10a4cc8100000016f659c9c100000012395ce2c1000000091cae71610000000aef3d398100000003a51812010000000f4ed08d810000000c071193c1000000091ca0b5c100000003a50d158100000003a50d1581000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,3],⟨[],[0]⟩⟩,[(32024,.height 6),(19664,.vote 4 5),(18912,.vote 5 6),(10500,.nested 4 5),(18899,.nested 5 6)],0x10000001c0b821a0100000018774b5201000000156a41a4410000001199f7d50100000008ccfbea8100000007558bdb0100000002ef04be010000000b25b10b4100000008cce99b0100000002eef26e8100000002ef04be01000000000000000,0x2,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,1,3,7,7,7,0],⟨[],[0]⟩⟩,[(33339,.height 7),(30127,.gap 4 6),(4820,.nested 5 6),(31714,.nested 6 7)],0x10000001b19162a41000000167c69f7c100000011dfbdc5410000000d658b41c100000003e73f7ec100000009e99ebcc100000001c413cfc10000000a845648010000000212b842010000000775d8e601000000005cfbb60100000019482b9c4100000014d9fd44c1000000106bceed410000000c201a44c100000002feca37c100000008d53cf401000000010cadbd01000000096d6326010000000158c0d60100000006bbe17a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,7,0],⟨[0],[]⟩⟩,[(23595,.height 6),(6801,.vote 3 4),(13889,.vote 4 5),(22209,.vote 5 6),(6394,.nested 3 4),(11510,.nested 4 5),(15602,.nested 5 6)],0x100000015f8a0c90100000012e5f9ba81000000105361e0010000000ab826710100000008eebe7e81000000055c0f8f0100000008eed9f5c10000000477718ec100000004775f3f4100000001c95cf601000000101c7709810000000dee7e76010000000bc085e2810000000a129c8301000000055c0f8f01000000047756178100000001c955a301000000055c1e350100000001c964490100000001c955a301000000000000000,0x40,4⟩,
  ⟨⟨[0,1,3,7,7,7,1],⟨[],[0]⟩⟩,[(25439,.height 7),(25213,.nested 4 5),(25213,.nested 5 6),(24136,.nested 6 7)],0x10000001585726561000000135a43ee610000000fd5d0cb610000000dba0a6be100000003dfca9ee10000000a22552b8100000001b0c222010000000abc66168100000001fdca978100000007a07da581000000004a8eea01000000120ac0d1610000000eab9523610000000cb51638e100000003256555e10000000942a86d81000000011ba44e0100000009dcb958810000000168acc381000000070b5fd181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,7,3],⟨[],[0]⟩⟩,[(21535,.height 7),(13850,.vote 4 5),(4410,.vote 6 7),(17525,.nested 4 5),(22590,.nested 5 6),(20090,.nested 6 7)],0x100000012c49f8541000000105c8078410000000e84134ec10000000cab2f2081000000047db3bb0100000006fe36ad810000000135b4ab010000000aa77c1581000000030a575f01000000058ada51810000000052aefe010000000d0fffd7c10000000b607328810000000385a6c101000000060629b381000000009056af0100000009af6f1b810000000264f9630100000004e57c5581000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,7,7],⟨[],[0]⟩⟩,[(8948,.height 4),(25378,.height 7),(20298,.vote 4 5),(13532,.vote 5 6),(6766,.vote 6 7),(961,.nested 4 5),(8888,.nested 5 6),(15229,.nested 6 7)],0x1000000205ba8c2a10000001c8595a0a100000018af827ea1000000158cce8d210000000d9c467cc10000000b579bf98100000006ce233e610000000b57ab89e100000005abd37b0100000005abd80ee10000000244bafe010000000d9c44a80100000006ce1b010100000005abca53410000000244b0018100000006ce34a3810000000244bafe010000000244bea781000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,7,15],⟨[],[0]⟩⟩,[(11067,.height 6),(6148,.height 7),(32266,.vote 4 5),(28400,.vote 5 6),(17201,.vote 6 7),(4918,.nested 5 6)],0x10000001200a2ca8100000010141c5d810000000e2795f0810000000c5e3ca401000000083ed5890100000004cf53ba01000000041f6e6e01000000057f181081000000036f715441000000020fafe401000000015fca9801000000041f75c101000000015fd93e01000000015fc34501000000000000000,0xa0000,5⟩,
  ⟨⟨[0,1,3,7,7,7,23],⟨[],[0]⟩⟩,[(19527,.height 6),(27338,.height 7),(29701,.vote 4 5),(15622,.nested 4 5),(7811,.successor 5)],0x10000002668abb241000000212bda2f410000001bef08ac4100000018016d5ec10000000e8c7acc0100000013a41729810000000ae95c19010000000f46bb7601000000068c040f010000000ae96540c1000000045d580a010000000ae96540c1000000045d580a01000000045d5f5d01000000000000000,0x400,4⟩,
  ⟨⟨[0,1,3,7,7,7,31],⟨[],[0]⟩⟩,[(9492,.height 6),(25791,.height 7),(56568,.vote 4 5),(8150,.slope 6 7)],0x10000001c967f280100000018a50abf0100000014b396560100000010c221ed010000000b37fb0d010000000b37fb0d01000000074686a40100000009db90b70100000005ea23a10100000005ea23a10100000003f16d160100000003f17bbc01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,7,7,39],⟨[],[0]⟩⟩,[(28823,.height 4),(6271,.height 5),(37844,.height 7),(18041,.nested 5 6),(9021,.successor 6)],0x10000003a603c2ea100000032397650a10000002a12b072a1000000236f0c6a6100000015798da84100000015799e230100000009a9f485010000001cfda12241000000101b1c0d61000000101b29c901000000067143ea01000000101b1c0d61000000067138ed81000000067143ea01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,7,47],⟨[],[0]⟩⟩,[(10984,.height 5),(53001,.height 7),(24010,.nested 5 6),(12005,.successor 6)],0x10000003817f23d8100000030f1521a8100000029cab1f78100000024a744b3010000001e8b68cc8100000012539eb0010000000dbeb704010000001e8b68cc8100000016e88f83c10000000dbeb704010000000929cf58010000000929d6ab01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,7,55],⟨[],[0]⟩⟩,[(34483,.height 4),(50000,.height 7),(10344,.gap 4 6),(5172,.successor 6)],0x100000043d38509010000003a6271100100000030f15d1701000000281441fa01000000140a28500100000021662d37010000000f079e3c0100000021662d37010000000f079e3c01000000190ca014810000000a051428010000000a05058201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,7,63],⟨[],[0]⟩⟩,[(69434,.height 7),(20377,.gap 4 6),(10189,.successor 6)],0x10000003e142e70010000003651a8a2010000002e8f22d40100000027f01f7d010000001a7c1fab81000000202d99af0100000013dd18ab01000000202d875f8100000013dd0a0501000000186b053b010000000d3e06ae01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,0],⟨[],[0]⟩⟩,[(47331,.height 7),(7876,.wait 5 6 5),(44793,.nested 6 7)],0x10000002a78e05c8100000023ee5754c10000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,0],⟨[0],[]⟩⟩,[(47034,.height 6),(8440,.gap 4 5),(44526,.nested 5 6)],0x10000002382999a810000001d0278c201000000168257e9810000001002371101000000113b7b99810000000bacd329010000000301f56001000000008f82480100000027352f0b0100000020fccf56810000001ac46fa201000000148c0fed810000000e53b039010000000fd4b5e5810000000a8dce990100000001e2f0d001000000000000000,0x6,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,1,3,7,7,15,1],⟨[],[0]⟩⟩,[(47275,.height 7),(7840,.wait 5 6 5),(44885,.nested 6 7)],0x100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,3],⟨[],[0]⟩⟩,[(47639,.height 7),(9126,.wait 5 6 5),(43235,.nested 6 7)],0x100000027c772e66100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,7],⟨[],[0]⟩⟩,[(32050,.height 7),(36985,.vote 6 7),(11575,.wait 5 6 5),(19389,.nested 6 7)],0x10000001c016e8941000000186c79534100000014d7841d4100000011ec4d62210000000e26570fb10000000b51e4f641000000087d6b4381000000071326d0d100000002d477de01000000096ee5c82100000007132b64b1000000043eb94b4100000002d47b878100000002d473fc41000000000000000,0x100,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,0],⟨[],[0]⟩⟩,[(34186,.height 8),(5591,.gap 5 7),(27875,.nested 6 7),(32348,.nested 7 8)],0x100000021a94ee2410000001cefde2f4100000018366d7c41000000137cfcc9410000000f8aecbc810000000f74ee3e410000000c22d3e68100000004894a0a0100000002611c9e010000000b8520ce81000000089c1e2681000000021243120100000000692bd4010000001f66ddd4410000001ae2030b41000000165d28424100000011d84d79410000000e1ad356810000000e04d4d8410000000ae7506a8100000003825c7801000000018ec4f6010000000a499d528100000007c9c67e81000000013feb6a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,0],⟨[0],[]⟩⟩,[(29031,.height 7),(4975,.vote 5 6),(26125,.vote 5 7),(3669,.vote 6 7),(8960,.gap 4 6),(7168,.nested 5 6),(20071,.nested 6 7)],0x10000001ac50a20c100000016f6e5a2810000001328c124410000000fdac876410000000d738f35610000000ad908b72100000009a0a65141000000059f3f92210000000a037a000100000006021600010000000501bd00010000000200b20001000000148fb49f0100000011c1e920c10000000ef41da2810000000c2652244100000009d8b27641000000077179356100000005d74bb7210000000501cabba10000000200bcfc810000000501bd00010000000200b200010000000200b20001000000000000000,0x1100,4⟩,
  ⟨⟨[0,1,3,7,7,15,15,1],⟨[],[0]⟩⟩,[(33655,.height 8),(6835,.gap 5 7),(27582,.nested 6 7),(31928,.nested 7 8)],0x10000001f50d459810000001c7251ae8100000017cb132f810000001323d4b0810000000f41de58010000000e70501a810000000b51e6cb010000000468d10d0100000001fff392010000000beb7b3301000000087a753501000000024cbdc6010000000062d1da010000001a84386c81000000160e62da8100000011988d48810000000de7ffdd010000000d16719f810000000a29713d010000000371c46c01000000013a4fde010000000ac305a50100000007b4d1810100000001871a1201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,3],⟨[],[0]⟩⟩,[(33565,.height 8),(6846,.gap 5 7),(27630,.nested 6 7),(31959,.nested 7 8)],0x10000001e4c0d02e10000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,7],⟨[],[0]⟩⟩,[(14053,.height 5),(34289,.height 8),(20181,.vote 7 8),(11242,.nested 6 7),(20236,.nested 7 8)],0x10000002c6220123100000026fb0cb0310000002193f94e310000001cbda32531000000178ed9b48100000013c9e7f2c10000000fb48f4e410000000fb4987601000000096c5b7a010000000e227e3a8100000007da43134100000007da4c3b0100000003241e7e0100000011bf386c310000000e227e3a810000000a5d8c78c100000007da43134100000007da4c3b0100000003241e7e0100000007da4313410000000324172b0100000003241e7e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,15],⟨[],[0]⟩⟩,[(3348,.height 5),(29530,.height 8),(16578,.vote 6 7),(11533,.vote 7 8),(6650,.both 5 6),(13318,.nested 6 7),(19044,.nested 7 8)],0x100000020f3a350c10000001d46fda6c1000000199a57fcc100000015fbae37e100000013ec55bae10000000fa95c0ea10000000e10366b410000000bb832145100000007081932010000000a8c26e44100000005dc0dd31100000005dc16fad100000002580384010000000bb8496ce100000007082bdf4100000005dc294a510000000258122a0100000005dc1c03e10000000258078b4100000002580ede41000000000000000,0x4,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,23],⟨[],[0]⟩⟩,[(22672,.height 8),(8882,.vote 5 6),(27996,.vote 6 7),(29432,.vote 7 8),(3559,.nested 6 7),(7459,.both 7 8)],0x10000001aeec2f52100000018661c452100000015dd7595210000001354cee52100000011650398410000000ffc6917a10000000d8d3720e1000000098e73d151000000080a42b0a100000007a5d383b10000000582fbf5e100000005296d6c710000000385dd7ce100000003a7e1e29100000002fb9eaa4100000000fe87b6e100000000fe8f3c81000000000000000,0x1400,4⟩,
  ⟨⟨[0,1,3,7,7,15,15,31],⟨[],[0]⟩⟩,[(17452,.height 8),(10487,.vote 5 6),(38989,.vote 6 7),(24368,.vote 7 8),(2811,.nested 6 7),(5892,.both 7 8)],0x10000001515a8a8c100000013225a64c1000000112f0c20c10000000f3bbddcc10000000df6f62a810000000c2c6054410000000a65f4d701000000074b2333c1000000062592c18100000005e33d1d8100000004405d838100000003ec97bf4100000002ae3f9e81000000025b35fb8100000000c913848100000000c90ef281000000000000000,0x3200000000,5⟩,
  ⟨⟨[0,1,3,7,7,15,15,47],⟨[],[0]⟩⟩,[(8,.height 7),(38339,.height 8),(46858,.vote 5 6),(14787,.vote 7 8),(8,.both 5 6)],0x10000002ad9cf79810000002690b1a881000000224793d7810000001dfe7a550100000019b573a2c100000015a60b1101000000115d2c26810000000d329be0810000000d31616001000000156c14c4010000000cda3d18010000000892c20c010000000891c6720100000000012fbc41000000000075300100000000007dcd01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,0],⟨[],[0]⟩⟩,[(50296,.height 9),(4900,.nested 7 9),(44804,.nested 8 9)],0x100000039b6269e0100000032b3a8f8010000002bb12b520100000024aeadac010000001dac3006010000001dac30060100000016a9b2600100000016a9b260010000000fa734ba01000000196ee31c01000000131ba24d01000000131ba24d010000000cc8617e0100000001a2396e010000000021dfe00100000038eae75e0100000031f959a8010000002b07cbf20100000024163e3c010000001d24b086010000001d24b08601000000163322d001000000163322d0010000000f41951a010000001909437c0100000012c6f29d0100000012c6f29d010000000c84a1be01000000015e79ae01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,0],⟨[0],[]⟩⟩,[(47546,.height 8),(5137,.wait 6 7 6),(47316,.nested 7 8)],0x10000002ff3b939c10000002950fdbcc100000022ae423fc10000001c1de855410000001c0255f981000000156d63aa61000000156d63aa610000000ebcdeff81000000184c350c01000000123c721201000000123c7212010000000c2caf1801000000015bd5a9c1000000000d29240100000036477ddec10000002fab56f3c1000000290f3008c10000002273091dc10000001be943c5410000001bcdb16981000000153f53ac61000000153f53ac610000000e956393810000001824b9a001000000121b8b3801000000121b8b38010000000c125cd00100000001418361c1000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,1,3,7,7,15,15,63,1],⟨[],[0]⟩⟩,[(51039,.height 9),(5848,.nested 7 9),(43113,.nested 8 9)],0x100000038672b008100000034112078410000002cfeb1668100000025ec4254c10000001ed9d343010000001ed9d3430100000017c764314100000017c764314100000010b4f51f81000000197c139301000000133ac88b41000000133ac88b410000000cf97d8381000000029016fc010000000076e774010000003183277a410000002aac2c228100000023d530cac10000001cfe3573010000001cfe35730100000016273a1b4100000016273a1b410000000f503ec38100000018175d3701000000121185e941000000121185e9410000000c0bae9b8100000001a2481401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,3],⟨[],[0]⟩⟩,[(47763,.height 9),(6367,.wait 7 8 7),(45870,.nested 8 9)],0x100000033b13835c10000002e5ab58cc10000002a4c495e4100000023adb03ac10000001d25df5cc10000001d03b2f481000000167630052100000016763005210000000fc680ad81000000180e10d8010000001225a101810000001225a101810000000c3d312b01000000026721fe41000000006c517e01000000282eb1e84100000021c64183c10000001b749964c10000001b526cfc8100000014fb12cc2100000014fb12cc210000000e818c338100000016c91c5e010000001116d546810000001116d546810000000b648e2f01000000018e7f0241000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,7],⟨[],[0]⟩⟩,[(47372,.height 9),(7655,.wait 7 8 7),(44973,.nested 8 9)],0x10000003289b68e410000002d3e63aa4100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,15],⟨[],[0]⟩⟩,[(47638,.height 9),(9082,.wait 7 8 7),(43280,.nested 8 9)],0x10000003210340be10000002cbd44e9e1000000276a55c7e1000000221766a5e10000001e81b6d4e10000001be5d7db6100000017e0d8362100000017e0d83621000000113ff99761000000170c006401000000118757c401000000118757c4010000000c02af240100000003fe3c59e100000000f95de4010000001ac92ab08100000014a4fb03c100000014a4fb03c10000000e80cb5701000000141fe6b8010000000f17ed0a010000000f17ed0a010000000a0ff35c0100000002386bfd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,23],⟨[],[0]⟩⟩,[(48901,.height 9),(8147,.wait 7 8 7),(42951,.nested 8 9)],0x100000032803a47110000002d0928a8110000002792170911000000221b056a110000001c277fc1f10000001efbcba9d10000001867617f310000001600f63cb100000011a73d29510000001559337de1000000129808b9c100000010319d77410000000cd6d7e2810000000426f47d9100000001547634010000001a29d1c181000000143fa2b0e10000000e29b975010000000f44e137c10000000a2deb7a8100000001fde6fd41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,31],⟨[],[0]⟩⟩,[(16960,.height 7),(37300,.height 9),(25399,.vote 8 9),(17735,.nested 8 9),(2604,.slope 7 8)],0x100000038255878b10000003214f45cb10000002c049040b100000025f42c24b10000001f8e5ef91100000020c78add010000001b360082410000001a0e046a0100000015233fd8a100000014a06fafe1000000117e0d39c1000000108059b7410000000d1e8a60810000000aeeb96381000000045f84ae010000000e177278410000000a347425a1000000068f4186c1000000045f810481000000045f760801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,47],⟨[],[0]⟩⟩,[(19741,.height 7),(19741,.height 8),(19741,.height 9),(19468,.vote 8 9),(21308,.both 5 6)],0x10000003917ce5a4100000032796c25410000002bdb09f04100000025697678010000001fc31989210000001a1fcbc941000000160fd8c50100000021e913dfc1000000160ff2060100000016c32058810000000d3cb7c98100000016c33999810000000d3cc46a010000000b07f90301000000046996ce0100000014ac4f75c10000000b07f903010000000bbb409681000000046996ce01000000046996ce01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,63],⟨[],[0]⟩⟩,[(9896,.height 7),(9896,.height 8),(9896,.height 9),(54713,.vote 5 6),(15598,.vote 8 9)],0x10000001fb44d70010000001c62ec080100000019118aa00100000015c0293801000000123f97bc010000001153a758010000000e0245f0010000000e0245f0010000000b0f44b0010000000d4585a00100000008d903c00100000008d903c00100000006a2c2d0010000000587a25801000000023640f0010000000587a25801000000023640f001000000023640f001000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,79],⟨[],[0]⟩⟩,[(39193,.height 8),(39193,.height 9),(21614,.vote 8 9)],0x100000053391801010000004a7673cb0100000041b3cf950100000038f12b5f01000000302e872901000000302e872901000000276be2f301000000276be2f3010000001ea93ebd010000002992411d4100000022083c080100000022083c080100000019862d06010000000d23f6510100000008c2a436010000001185486c010000000d23f651010000000d23f6510100000008c2a43601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,95],⟨[],[0]⟩⟩,[(41180,.height 8),(41180,.height 9),(17641,.vote 6 7)],0x10000005771373c010000004e3ce09401000000450889ec010000003bd4334401000000329fdc9c01000000329fdc9c01000000296b85f401000000287fe3b0010000001eae763001000000287fe3b0010000001eae76300100000020372f4c010000001702d8a4010000000dce81fc01000000093456a8010000000dce81fc01000000093456a801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,111],⟨[],[0]⟩⟩,[(41340,.height 8),(41340,.height 9),(17320,.vote 8 9)],0x100000057c830dc010000004e8ab27401000000454d340c010000003c0fb5a40100000032d2373c0100000032d2373c010000002994b8d4010000002994b8d40100000020573a6c010000002c24200801000000233e85a00100000022ac09a0010000001a010738010000000ddc3d9c01000000093d7e68010000000ddc3d9c01000000093d7e6801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,127],⟨[],[0]⟩⟩,[(42060,.height 8),(42060,.height 9),(15881,.vote 6 7)],0x1000000594f942c010000004fe8e2e4010000004682319c010000003d1b80540100000033b4cf0c0100000033b4cf0c010000002a4e1dc401000000295d7270010000001f564ef0010000002a4e1dc40100000020e76c7c0100000020e76c7c010000001780bb34010000000e1a09ec010000000966b148010000000966b14801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,191],⟨[],[0]⟩⟩,[(14846,.height 7),(62429,.height 9),(22726,.wait 7 8 7)],0x10000004cc7e0884100000044250587410000003b822a864100000032df4f85410000002a79718b810000002e6f6610410000002609881681000000260988168100000020f7bbfec100000018b9c17b010000001449d806010000001449d806010000000fd9ee91010000001c891991a10000000df4374e0100000008dfdd2681000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb417800100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,1,3,7,7,15,15,79],⟨[],[0]⟩⟩,[(29980,.height 5),(13211,.height 6),(36687,.height 8),(13415,.nested 6 7),(6707,.successor 7)],0x100000045f28844010000003d053452010000003417e060010000002b2a8c6e0100000024daeba9210000001ac9e556810000001656249ac100000016562a19010000000a0d2596010000001e279735c100000010c0a7d02100000010c0ac640100000006b378280100000010c0a7d02100000006b3747e8100000006b3782801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,95],⟨[],[0]⟩⟩,[(29278,.height 6),(51594,.height 8),(12752,.nested 6 7),(6376,.successor 7)],0x10000004b83043c010000004279400401000000396f7bcc010000003065b79401000000286d94300100000029a8c98c0100000021b0a628010000001436ca18010000000f2917920100000021b0a6280100000019447c9e010000000f291792010000000a1b650c010000000a1b650c01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,111],⟨[],[0]⟩⟩,[(34538,.height 5),(55154,.height 8),(10308,.gap 5 7)],0x10000004ce82fc80100000042e213f40100000038dbf820010000002ed5dc4c0100000029d2ce62010000001ac9a4a40100000015c696ba0100000022f2ea2801000000103013ca0100000025a30c4401000000127de7e2010000001bf08eb0010000000c53efec010000000a061bd401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,15,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 6 7)],0x100000053488ebe810000004a6a056b81000000418b7c188100000038acf2c5810000002fce6972810000002fce69728100000026efe01f81000000237a254c010000001a9b9bf901000000237a254c010000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,23],⟨[],[0]⟩⟩,[(1164,.height 6),(25408,.height 7),(61306,.vote 4 5),(12122,.slope 6 7)],0x100000013f4035e0100000010fbc83a010000000e038d16010000000b0b51f201000000051adbaa01000000039ebe18010000000222a08601000000047458b60100000002f83b2401000000047458b60100000002f83b2401000000000000000,0x80000,4⟩,
  ⟨⟨[0,1,3,7,7,15,31,0],⟨[],[0]⟩⟩,[(50882,.height 8),(5295,.nested 6 8),(43823,.nested 7 8)],0x100000033ae0e88010000002c9efde381000000258fed3f010000001e80dc9a810000001771cbf6010000001771cbf6010000001062bb5181000000135a0a40c10000000d0856c88100000002449a08810000000064efd8010000003182e764010000002aa64eab8100000023c9b5f3010000001ced1d3a81000000161084820100000016108482010000000f33ebc981000000125db2a4c10000000c3e771881000000017aba5881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,0],⟨[0],[]⟩⟩,[(47175,.height 7),(8253,.gap 5 6),(44572,.nested 6 7)],0x10000002a1d140e0100000023989644010000001d14187a01000000168f9ab001000000168f9ab001000000100b1ce601000000115e0eeb010000000bc5afe80100000003022152010000000094f1e2010000002d6e5f7d0100000027345aa40100000020fa55cb010000001ac050f20100000014864c190100000014864c19010000000e4c4740010000000fe9b236010000000a9bcc240100000001d83d8e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,1],⟨[],[0]⟩⟩,[(47435,.height 8),(7660,.wait 6 7 6),(44905,.nested 7 8)],0x10000002e819aad810000002a75a9df4100000023e75a0b810000001d590a37c100000016e99027c100000016c07322c10000001046b1d18100000011aa3d7b410000000bf7152b810000000300f525010000000090c48c0100000027a1d32341000000215be595810000001b15f807c100000014eee03dc100000014c5c338c10000000e94642d810000001040521d410000000ad58c138100000001df6c0d01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,3],⟨[],[0]⟩⟩,[(47097,.height 8),(8158,.gap 6 7),(44745,.nested 7 8)],0x10000002cb8537c010000002774dec10100000023717490c10000001cedf54b01000000166a760541000000166a7605410000000fe6f6bf810000001154de03410000000bbac5b78100000002dff8340100000000869520010000002113d580c10000001ad3a0cb0100000014936c154100000014936c15410000000e53375f8100000010046933410000000aad9b778100000001d2cdf401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,7],⟨[],[0]⟩⟩,[(47408,.height 8),(9505,.gap 6 7),(43088,.nested 7 8)],0x10000002c8fe2b381000000274388238100000021f72d93810000001ddf037f81000000175e787381000000175e78738100000010dded67810000001149004b010000000bd865f20100000003dcd74f8100000000f73140010000001a33ab1601000000142eb8aa01000000142eb8aa010000000e29c63e010000000edf052b0100000009ea037201000000021fe16601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,15],⟨[],[0]⟩⟩,[(13947,.height 6),(25105,.height 8),(18533,.vote 6 7),(31257,.vote 7 8),(11158,.nested 7 8)],0x100000026f7c94501000000229a7fe1010000001e3d367d0100000019dfed190100000015d0a04e8100000016bf220bc100000012b1a790410000000c78420481000000095a30990100000007cb226501000000031e0dc2010000000ae9427681000000095a37ec0100000004ad1f9f81000000031e151501000000031e0dc201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,23],⟨[],[0]⟩⟩,[(19436,.height 6),(19436,.height 7),(19436,.height 8),(18749,.vote 4 5),(3506,.vote 7 8),(19436,.nested 4 5)],0x100000030eafbca010000002a66c73e0100000023e292b2010000001de9628701000000142313b501000000205dd2a781000000142313b5010000000b72cda5010000000b72cda5010000000adc579401000000045823080100000014a2a666010000000adc57940100000004582308010000000458230801000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,7,15,31,31],⟨[],[0]⟩⟩,[(15148,.height 6),(15148,.height 7),(15148,.height 8),(30371,.vote 4 5),(2628,.vote 6 7),(6410,.vote 7 8),(15148,.nested 4 5)],0x100000026bdf7060100000021a9cd3a010000001c95a36e0100000017edd27301000000104f93c1010000001a0ffdc90100000010c05bd301000000098a06b101000000098a06b1010000000876f054010000000362c6880100000008e7b866010000000362c688010000000362c68801000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,0],⟨[],[0]⟩⟩,[(51425,.height 9),(11041,.nested 7 9),(37534,.nested 8 9)],0x100000037f348410100000030d890d2c100000029bdd9648100000022a321f6410000001b886a880100000020c6bc908100000019ac052241000000146db319c1000000128ea3a2a10000001152a837810000000bc2cc29010000000638443d41000000045bded78100000000a3140c010000003420cff9010000002d57a290c1000000268e7528810000001fc547c04100000018fc1a58010000001e3a6c608100000017713ef8410000001232ecefc100000010a81190010000000fbaf619810000000a7ca4110100000004a0921f410000000315b6bf81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,1,3,7,7,15,31,47,0],⟨[0],[]⟩⟩,[(32938,.height 8),(34268,.gap 6 7),(32794,.nested 7 8)],0x10000001deb50e981000000195264300100000014b977768100000010208abd0100000010208abd010000000b879e03810000000f5c0857810000000ac31b9e010000000255c490810000000191422b010000000b91d86c0100000007b94f680100000000083d60010000002252cd63010000001dbdff5981000000192931500100000014946346810000000fff953d010000000fff953d010000000b6ac733810000000f3f3187810000000aaa637e0100000002412b20810000000180c76b010000000b7d3efc0100000007a8d4a801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,1],⟨[],[0]⟩⟩,[(51388,.height 9),(11000,.nested 7 9),(37613,.nested 8 9)],0x100000035273b89c100000030c4b7a58100000029aac9a1c10000002290db9e010000001b76ed9a4100000020b812e701000000199e24e341000000145cff9681000000128436df810000001150676f410000000bbfdd6d810000000629238f0100000004505ad801000000009ec96a010000002d5b63de810000002690da8fc10000001fc651410100000018fbc7f2410000001e3ced3f01000000177263f04100000012313ea38100000010a7daa1810000000fc36fe6410000000a824a9981000000049c2c06010000000312c80401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,3],⟨[],[0]⟩⟩,[(51329,.height 9),(10971,.nested 7 9),(37701,.nested 8 9)],0x100000033ad67e7c10000002df0df14c100000029907759c10000002277cd6ec10000001b5f2383c100000020a36e7a81000000198ac48f8100000014467998c100000012721aa4810000001148f723410000000bb8a7b981000000061525c2c10000000440c6ce81000000009808e60100000026984adbc10000001fcba563c100000018feffebc10000001e434ae2810000001776a56a8100000012325a73c100000010a9fff2810000000fcce0e4410000000a8895ed8100000004990f83c10000000310b50281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,7],⟨[],[0]⟩⟩,[(45532,.height 9),(12575,.gap 7 8),(41893,.nested 8 9)],0x10000002d6193bb41000000284ae5674100000023343713410000001f492d1f010000001906da6b410000001d3896848100000016f643d0c100000012c487b78100000010aa16d5e10000000f5fdf9e410000000a8552f781000000063fe25001000000046fff6e0100000000d039aa010000001ba029a20100000015c5f3c3410000001a38639501000000145e2db6410000000febbde4810000000e83f7d7810000000d574f754100000008e4dfa381000000043752270100000002cf8c1a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,15],⟨[],[0]⟩⟩,[(36687,.height 9),(29727,.gap 7 8),(33586,.nested 8 9)],0x100000023f333e5c10000001fd99448c10000001bbff4abc100000017a6550ec100000014f50c26010000001314988b010000000feb32bb81000000125eb4d2810000000d766c8bc100000005d77fe68100000004202589010000000bb3172a010000000807dfb60100000000b170ce01000000122f48ee010000000d7e27ea81000000104a6268810000000bbad288c1000000041be5e38100000002bd43ed0100000009f77d270100000006a4fe1a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,23],⟨[],[0]⟩⟩,[(22503,.height 7),(22503,.height 8),(22503,.height 9),(32491,.vote 8 9)],0x100000045943e15010000003e08cb6601000000367d58b7010000002ef1e60801000000276673590100000027667359010000001fdb00aa010000001fdb00aa01000000192628f201000000141e8728010000000f16e55e01000000119ab643010000000c931479010000000507a1ca0100000015cbbd160100000010c41b4c010000000c93147901000000078b72af010000000507a1ca010000000507a1ca01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,31],⟨[],[0]⟩⟩,[(22255,.height 7),(22255,.height 8),(22255,.height 9),(33235,.vote 8 9)],0x100000044cff02d010000003d59c6b60100000035e39d3f010000002e6d73c80100000026f74a510100000026f74a51010000001f8120da010000001f8120da0100000018df34e20100000013e5c3e8010000000eec52ee0100000011690b6b010000000c6f9a710100000004f970fa010000001094cdec010000000c6f9a7101000000077629770100000004f970fa0100000004f970fa01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,47],⟨[],[0]⟩⟩,[(54682,.height 7),(22659,.height 8),(22659,.height 9)],0x10000005ff51d6f0100000054c8178f01000000499b11af010000003e6e0bcf01000000334105ef01000000334105ef010000002814000f010000002c354d0101000000218711a00100000011b9f44f010000000ca9655d010000001e01352901000000159bdc018100000005108ef2010000001e01352901000000159bdc018100000005108ef201000000125564ca010000000c38eddc01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,63],⟨[],[0]⟩⟩,[(22521,.height 7),(22521,.height 8),(22521,.height 9),(25077,.vote 7 8),(7360,.vote 8 9)],0x100000047b51fd401000000402821a301000000389b237201000000310e2541010000002981271001000000298127100100000021f428df010000002330043f010000001ba3060e0100000012da2c7d010000000dd1830701000000119e511d010000000c95a7a7010000000508a976010000000f19fc62010000000508a976010000000508a97601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,95],⟨[],[0]⟩⟩,[(16358,.height 8),(16358,.height 9),(61387,.vote 4 5),(5896,.vote 7 8)],0x100000022e22b0c010000001f3a27e8010000001b9224c40100000017ea21a00100000013c9e1b90100000013d4688c01000000102c65680100000010121458810000000cd8ba10010000000c300a7801000000092407da010000000750064801000000057c04b60100000003a8032401000000057c04b60100000003a8032401000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,127],⟨[],[0]⟩⟩,[(9272,.height 8),(18027,.height 9),(68324,.vote 4 5),(4377,.slope 8 9)],0x10000001b7555470100000018684d6e01000000155b459501000000124e3dbc010000000f4135e3010000000f7f1e08010000000c72162f010000000bf93c5141000000095abbc20100000009748a34010000000667825b01000000061a1e5801000000049396c201000000030d0f2c01000000030d008601000000000000000,0x0,5⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,175],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000312c8040010000002540be4001000000165a0bc00100000010c388d001000000271d9490010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,47,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a0010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,1,3,7,7,15,31,63],⟨[],[0]⟩⟩,[(13490,.height 7),(13490,.height 8),(59529,.vote 4 5),(13490,.nested 4 5)],0x1000000187fb84d81000000157bd0e1810000001277e975810000000fd47ef70100000009a617c00100000010d5cc1b010000000a0d0368010000000789c28e010000000789c28e010000000485db22010000000303e76c010000000303e76c01000000000000000,0x0,5⟩,
  ⟨⟨[0,1,3,7,7,15,31,95],⟨[],[0]⟩⟩,[(44920,.height 8),(54988,.vote 6 7),(92,.gap 6 7)],0x1000000322bd194010000002d26a5ac01000000282179c401000000231c4ddc010000001e1721f4010000001e19c3c801000000191497e001000000140cca24010000000f0a4010010000000a14df20010000000a0a57d001000000000543a801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,31,127],⟨[],[0]⟩⟩,[(60600,.height 8),(39400,.vote 4 5)],0x1000000423cb5f8010000003b76ee500100000034b126a8010000002deb5f000100000021dce6480100000021dce648010000001b171ea0010000001b171ea001000000145156f801000000145156f8010000000d8b8f5001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,47],⟨[],[0]⟩⟩,[(31034,.height 7),(17246,.vote 4 5),(51708,.vote 5 6),(12,.gap 5 6)],0x1000000221a44bb010000001ea260ed010000001b2a7d1f0100000017b29951010000001156c33e010000000dde878c010000000a66fba20100000006f1272c0100000006efc79c010000000000afc801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,7,15,63,0],⟨[],[0]⟩⟩,[(51515,.height 8),(48485,.nested 7 8)],0x100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,0],⟨[0],[]⟩⟩,[(51515,.height 7),(48485,.nested 6 7)],0x10000003275e979410000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,1],⟨[],[0]⟩⟩,[(51473,.height 8),(48527,.nested 7 8)],0x100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,3],⟨[],[0]⟩⟩,[(51406,.height 8),(48594,.nested 7 8)],0x10000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,7],⟨[],[0]⟩⟩,[(52688,.height 8),(47312,.nested 7 8)],0x100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,15],⟨[],[0]⟩⟩,[(52490,.height 8),(47510,.nested 7 8)],0x100000033952594010000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,23],⟨[],[0]⟩⟩,[(32010,.height 7),(32010,.height 8),(35980,.vote 7 8)],0x10000004064a45c01000000393d03e00100000032156364010000002aedc2e80100000023c6226c0100000023c6226c010000001c9e81f0010000001c9e81f0010000001576e174010000000727a07c010000000e4f40f8010000000abb70ba010000000727a07c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,31],⟨[],[0]⟩⟩,[(32612,.height 7),(32612,.height 8),(34776,.vote 7 8)],0x1000000419aa998010000003a5096c001000000330683e8010000002bbc71100100000024725e380100000024725e38010000001d284b60010000001d284b600100000015de388801000000074a12d8010000000aef1c4401000000074a12d801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,47],⟨[],[0]⟩⟩,[(31493,.height 7),(31493,.height 8),(16418,.vote 7 8),(20596,.gap 5 6)],0x10000003dd189316100000036c77df3610000002fbd72b56100000028b36777610000002332325a010000001b86034c0100000016c939aa010000002081309c010000001459b1a401000000070a0b3e010000000f29941501000000070a0b3e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,0],⟨[],[0]⟩⟩,[(51445,.height 9),(41796,.nested 7 9),(6759,.nested 8 9)],0x10000003c042d10a100000034e907c5610000002dcde27a2100000026b2bd2ee10000001f9797e3a10000001f9797e3a1000000187c729861000000187c72986100000011614d4d21000000032b02b6a10000000cf837960100000000a55dfc010000003827236681000000315ead19410000002a9636cc0100000023cdc07ec10000001d054a31810000001d054a3181000000163cd3e441000000163cd3e4410000000f745d970100000001e370fc810000000bad7b9e01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,1,3,7,7,15,63,63,0],⟨[0],[]⟩⟩,[(32148,.height 8),(35933,.nested 6 7),(31920,.nested 7 8)],0x100000021629913c10000001ce686d3c1000000186a7493c100000013ee6253c100000013ee6253c10000000f725013c10000000f725013c10000000bf7411d8100000000fd160a010000000a24389181000000000d0bd80100000025906443c1000000211ad7efc10000001ca54b9bc1000000182fbf47c100000013ba32f3c100000013ba32f3c10000000f44a69fc10000000f44a69fc10000000bd01d958100000000e2fe5a010000000a0a20e181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,1],⟨[],[0]⟩⟩,[(51410,.height 9),(41902,.nested 7 9),(6688,.nested 8 9)],0x1000000393bba490100000034d86b25810000002dbe061d0100000026a3a114810000001f893c0c010000001f893c0c01000000186ed70381000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e810000001d0537e2010000001d0537e201000000163b812581000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,3],⟨[],[0]⟩⟩,[(51354,.height 9),(42015,.nested 7 9),(6631,.nested 8 9)],0x100000037c5e80b010000003208a81d010000002da759ab81000000268e2841010000001f74f6d6810000001f74f6d681000000185bc56c01000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f6810000001d0926f681000000163d6f8801000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,7],⟨[],[0]⟩⟩,[(34101,.height 9),(33597,.nested 7 8),(32302,.nested 8 9)],0x1000000255b6f22c1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,15],⟨[],[0]⟩⟩,[(70776,.height 7),(17899,.height 9),(11324,.nested 8 9)],0x100000055eacf63010000004c01cc4a010000004218c93101000000382fc618010000002eb2c17b010000002e10c3c1010000002478bf85010000002478bf85010000001a3ebd8f0100000005cab9a30100000012c248c4010000000178397a0100000029218986010000001fa3a44d010000001fa3a44d010000001625bf14010000000329f4a2010000000fd1d5d001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,23],⟨[],[0]⟩⟩,[(71141,.height 7),(17477,.height 9),(11383,.nested 8 9)],0x1000000558b7b65210000004ba419c72100000041bcb8292100000037d5568b210000002dc53f7a810000002e90cab7a10000002457fe346100000023b52869e10000001a1f31b12100000005ad98aaa100000012a01fa601000000015cb394010000002957f7d9810000001fcd8520410000001643126701000000032e2cf4810000000fe6b87e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,31],⟨[],[0]⟩⟩,[(71394,.height 7),(17184,.height 9),(11423,.nested 8 9)],0x100000055536c32e10000004b6d2f8ce10000004186f2e6e100000037a0b640e10000002dacdb95010000002dd5b5a6a100000024412d23e1000000239dc4dd610000001a093c5aa100000005995ac82100000012887dd8010000000149a5a6010000001fea6343410000001657454d0100000003310960810000000ff5328c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,47],⟨[],[0]⟩⟩,[(43760,.height 7),(28120,.height 8),(28120,.height 9)],0x1000000645b20b601000000592e1ad6010000004e0114f60100000042d40f1601000000378e25240100000037e11d60010000002cb41780010000002c22e51701000000218711a0010000000fb69928010000001415421c0100000006490a10010000001c1dc2f4010000001415421c0100000006490a100100000009c7f7a001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,63],⟨[],[0]⟩⟩,[(41951,.height 7),(29024,.height 8),(29024,.height 9)],0x10000006494f2f5010000005967f468010000004e3af5db01000000430df74e0100000037e0f8c10100000037e0f8c1010000002cb3fa34010000002cb3fa34010000002186fba7010000001037eaa00100000013d4871081000000067cc4400100000013d4871081000000067cc440010000000960749a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,0],⟨[],[0]⟩⟩,[(50376,.height 10),(4908,.nested 8 10),(44716,.nested 9 10)],0x100000040daf9540100000039d6c43a0100000032d28f20010000002bce5a060100000024ca24ec0100000024ca24ec010000001dc5efd2010000001dc5efd20100000016c1bab8010000000fbd859e01000000132914af010000000cd465aa0100000001b51b6a01000000002b07a0010000003fc347c40100000038d4967a0100000031e5e530010000002af733e6010000002408829c010000002408829c010000001d19d152010000001d19d15201000000162b2008010000000f3c6ebe0100000012bd819f010000000c7e566a01000000015f0c2a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,0],⟨[0],[]⟩⟩,[(47611,.height 9),(5101,.wait 7 8 7),(47287,.nested 8 9)],0x100000036a2cb59810000002ffe68e341000000295a066d0100000022b5a3f6c100000022b5a3f6c10000001c114180810000001c11418081000000157a8f7ca10000000ec87c94010000001249def5c10000000c376d5681000000016456c2c100000000128a18010000003cceac33c100000036338ec9810000002f98715f4100000028fd53f5010000002262368ac10000002262368ac10000001bc71920810000001bc71920810000001539ac28a10000000e90de4c01000000121b85b9c10000000c12592681000000013f4292c1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,1],⟨[],[0]⟩⟩,[(50938,.height 10),(5626,.nested 8 10),(43436,.nested 9 10)],0x10000003f3da800810000003aeb3a270100000033daf5e4810000002ccab1a20100000025ba6d5f8100000025ba6d5f810000001eaa291d010000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f50810000002ab1f74a0100000023d75f438100000023d75f43810000001cfcc73d010000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,3],⟨[],[0]⟩⟩,[(50933,.height 10),(5668,.nested 8 10),(43399,.nested 9 10)],0x10000003ddf863681000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e4100000025bbc01e410000001eab9753010000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db45304100000023db4530410000001d007f63010000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,7],⟨[],[0]⟩⟩,[(51370,.height 10),(7375,.nested 8 10),(41255,.nested 9 10)],0x10000003dbf94b9010000003801df9b0100000032442a7d010000002de2498f8100000026c8c0410100000026c8c041010000001faf36f2810000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df781000000240739050100000024073905010000001d3c1412810000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,1,3,7,7,15,63,63,127,15],⟨[],[0]⟩⟩,[(9688,.height 8),(46490,.height 10),(43822,.nested 9 10)],0x1000000405a58dc810000003a1314e68100000033cbd0f0810000002d848cfa8100000028df345281000000266c535d81000000215e7fe201000000215e7fe20100000019ddcb7181000000125d17010100000013db4041810000000d6fb8d901000000035bae20010000000098aa08010000002630372e810000001efbd7c2010000001efbd7c20100000017c7785581000000109318e901000000125d972d810000000c3e64c901000000022a5a1001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,23],⟨[],[0]⟩⟩,[(11556,.height 8),(46842,.height 10),(41602,.nested 9 10)],0x100000042eb0c18810000003c64445e8100000035dd7ca4810000002f56b4ea81000000283b256bc10000002b230c43810000002372b50001000000211f95ed010000001bc25dbc810000001412067901000000145cff96810000000df746ff0100000004b157f201000000012bd5d00100000026195b21810000001efeeec60100000017e4826a8100000010ca160f01000000116f690e810000000b9f9b5f0100000002953d5801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,31],⟨[],[0]⟩⟩,[(11580,.height 8),(46733,.height 10),(41687,.nested 9 10)],0x100000042676f78010000003be3164d01000000355ebd22010000002eda63f701000000282458ef2100000028b96e85c1000000235f408801000000210aea2d810000001bb0bc2fc1000000140237d781000000144a5db0c10000000de727cc8100000004a52f27010000000120bc04010000001f0f36410100000017f10feac100000010d2e99481000000117887a6c10000000ba5afc48100000002969ce801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,47],⟨[],[0]⟩⟩,[(11598,.height 8),(46648,.height 10),(41754,.nested 9 10)],0x100000041ea53e1810000003b67e56f8100000034e576fd810000002e63088b8100000028126068c1000000277d0d7b0100000020fa9f0901000000234feac0010000001ba2d6728100000013f5c22501000000143bcf7e810000000dda8d7b01000000049b998a0100000001180974010000001f1be2e20100000017fad34e8100000010d9c3bb01000000117fb7dc810000000baa7a93010000000297a49401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,63],⟨[],[0]⟩⟩,[(11494,.height 8),(47126,.height 10),(41379,.nested 9 10)],0x1000000421749e4010000003b8a28300100000034fd067c010000002e6fe4c80100000027e2c3140100000027e2c314010000002155a160010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,127],⟨[],[0]⟩⟩,[(33333,.height 8),(33333,.height 9),(33333,.height 10)],0x10000006ed386f64100000063a6886941000000587989dc410000004d4c8b4f41000000421f8cc241000000421f8cc24100000036f28e354100000036f28e35410000002bc58fa8410000002186fba7010000001a13a7490100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,191],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000737be76001000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,255],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000743aa38001000000690d9da0010000005de097c00100000052b391e00100000047868c000100000047868c00010000003c598620010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,383],⟨[],[0]⟩⟩,[(50000,.height 8),(50000,.height 10)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,127,511],⟨[],[0]⟩⟩,[(100000,.height 10)],0x10000007aef40a0010000006fc23ac001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca00010000003b9aca0001000000306dc42001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000327bffb3810000002b5edb8b010000002441b762810000002441b762810000001d24933a010000001d24933a0100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e4010000002f63f40781000000289ed12b0100000021d9ae4e8100000021d9ae4e810000001b148b72010000001b148b7201000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa01000000311676c5410000002a164fe081000000231628fbc1000000231628fbc10000001c160217010000001c160217010000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000030b629734100000029c0b5d08100000022cb422dc100000022cb422dc10000001bd5ce8b010000001bd5ce8b0100000014e05ae8410000000deae74581000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,1,3,7,7,15,63,127,1],⟨[],[0]⟩⟩,[(51515,.height 9),(48485,.nested 8 9)],0x10000003df99fbb4100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c1000000243c9dd7c10000001d1ff807010000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,3],⟨[],[0]⟩⟩,[(51473,.height 9),(48527,.nested 8 9)],0x10000003c9103728100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,7],⟨[],[0]⟩⟩,[(51406,.height 9),(48594,.nested 8 9)],0x10000003b1f65dd810000003560a913810000002fa1ec49810000002b3ec1c501000000242472b581000000242472b5810000001d0a23a6010000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c98100000021f148c9810000001b276d6e010000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,15],⟨[],[0]⟩⟩,[(52677,.height 9),(47323,.nested 8 9)],0x10000003b075ce9410000003524430a410000002f41292b41000000295e0f4c41000000253e44184100000022994e17c10000001e08af39010000001e08af390100000016d31a59c10000000f9d857a8100000001325bbc01000000210e0306410000001a719c05010000001a719c050100000013d53503c10000000d38ce0281000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,23],⟨[],[0]⟩⟩,[(52626,.height 9),(47374,.nested 8 9)],0x10000003a13d5c5810000003432316f810000002e508d1981000000286ee8c38100000021e3d83c410000002532f532810000001dfe787a010000001b58c7b50100000016c9fbc1810000000f957f0901000000012c8598010000002117219e810000001a78e7b20100000013daadc5810000000d3c73d901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,31],⟨[],[0]⟩⟩,[(52490,.height 9),(47510,.nested 8 9)],0x10000003972e5d20100000033952594010000002db765560100000027d9a5180100000021c341f341000000226d2aa7810000001de33bd2010000001b3b99010100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,47],⟨[],[0]⟩⟩,[(54850,.height 9),(45150,.nested 8 9)],0x10000003c48000a810000003626baa4810000003005753e8100000029e42fd88100000023f8bd224100000023574513010000001d35ffad010000001fbbdfea010000001857aa658100000010f374e101000000022b09d801000000193ac2620100000012ec11c9810000000c9d613101000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,63],⟨[],[0]⟩⟩,[(54717,.height 9),(45283,.nested 8 9)],0x10000003bacca2781000000358f52e0810000002f71db998100000029546452810000002336ed0b810000002336ed0b810000001d1975c4810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de0100000050dc5bfe0100000045af561e010000003a82503e010000003a82503e010000002f554a5e010000002f554a5e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,15,63,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,23],⟨[],[0]⟩⟩,[(50345,.height 6),(6502,.vote 4 5),(28769,.nested 4 5),(14384,.successor 5)],0x10000002a99b62ec100000024f95463c10000001f58f298c10000001c21ddfa810000000c0e800b01000000141847bae10000000809b476010000000809b81f81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,7,31],⟨[],[0]⟩⟩,[(42836,.height 6),(57164,.vote 4 5)],0x1000000264c61e0010000002182d5a4010000001cb949680100000017efbd2c010000000e5ca4b4010000000e5ca4b4010000000993187801000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,0],⟨[],[0]⟩⟩,[(51406,.height 6),(48594,.nested 5 6)],0x10000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,0],⟨[0],[]⟩⟩,[(51406,.height 5),(48594,.nested 4 5)],0x1000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,1,3,7,15,1],⟨[],[0]⟩⟩,[(51302,.height 6),(48698,.nested 5 6)],0x1000000286cd5c201000000240d6363810000001cf54f9e0100000015dd3bd8810000000ec528130100000000950088010000002203e187810000001b364e06010000001468ba84810000000d9b270301000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,3],⟨[],[0]⟩⟩,[(52542,.height 6),(47458,.nested 5 6)],0x10000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,7,0],⟨[],[0]⟩⟩,[(33273,.height 7),(34583,.nested 5 6),(32144,.nested 6 7)],0x10000001f63571e810000001ac57af78100000016279ed08100000012811e06c10000000cebe6828100000001c1777a010000000f1fdbadc10000000a2ac5d08100000000409a16010000001e2054b08100000019a2c594810000001525367881000000119f02b9c10000000c2a1840810000000140434e010000000e7e5a76c100000009a991a481000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,7,0],⟨[0],[]⟩⟩,[(30413,.height 6),(9325,.vote 4 5),(30002,.nested 4 5),(30260,.nested 5 6)],0x100000018b71fa701000000147890790100000011109898810000000bfb721d0100000001d12526010000000ca8c0918100000008736b73010000000008c136010000001cc9e8c701000000188fba340100000014558ba10100000010f1f45b810000000be12e7b0100000001bfa2ba010000000c92dd8a810000000861e90701000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,7,1],⟨[],[0]⟩⟩,[(33254,.height 7),(34576,.nested 5 6),(32169,.nested 6 7)],0x10000001d920606810000001ac0b5a741000000162336e281000000127d06a9c10000000ce839590100000001be9eb7810000000f18d017010000000a253c9401000000003e158e0100000019a954a841000000152ae0aa8100000011a3bb38c10000000c2df8af010000000142739b810000000e7d9a340100000009a9117801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,7,3],⟨[],[0]⟩⟩,[(33187,.height 7),(34601,.nested 5 6),(32212,.nested 6 7)],0x10000001c96c4bc8100000018e147e381000000161230f981000000126dca84410000000cda6b698100000001b3ad34010000000f0bc26a410000000a1a6faf810000000037ca3a01000000153308118100000011aa86b9410000000c330cbb81000000014418c0010000000e8048d94100000009aadb3b81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,7,7],⟨[],[0]⟩⟩,[(31128,.height 7),(7335,.vote 6 7),(32409,.nested 5 6),(29128,.nested 6 7)],0x10000001a19970f81000000169f02c78100000013246e7f810000001161ffd4410000000c2f45ef8100000001c9d226010000000eb335f54100000009f2f44381000000007270e0010000000fd174c4410000000ad7f34f8100000000e4f066010000000d951bc541000000090e128381000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,7,15],⟨[],[0]⟩⟩,[(27382,.height 6),(15212,.height 7),(34094,.vote 5 6),(11142,.vote 6 7),(12170,.nested 5 6)],0x10000002771269b0100000022ae86d5010000001debe70f0100000019805338810000001466a783010000000a335018010000000be694ed410000000880213bc100000003667008010000000a33576b0100000003667008010000000366775b01000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,7,15,7,31],⟨[],[0]⟩⟩,[(10957,.height 6),(10957,.height 7),(55826,.vote 5 6),(22261,.vote 6 7)],0x1000000160aae5e010000001397b770010000001124c082010000000eb1c994010000000c3ed2a6010000000758e4ca0100000004e5eddc0100000003ac7265010000000272f6ee010000000272f6ee01000000000000000,0x20000,4⟩,
  ⟨⟨[0,1,3,7,15,7,39],⟨[],[0]⟩⟩,[(40459,.height 7),(49796,.nested 5 6),(9745,.successor 6)],0x1000000239d4770010000001f17bcdf010000001a92324e010000001887a1730100000011871d2c010000000386149e0100000023cdf6d10100000019f8f2208100000006dd781c0100000014de87fd010000000de9affe01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,7,47],⟨[],[0]⟩⟩,[(38976,.height 7),(49802,.nested 5 6),(11222,.successor 6)],0x1000000229deec9010000001e42d2090100000019e7b549010000001831df1a8100000011317bc9010000000330b526010000002334df88410000001925c43cc1000000063418bc010000000dea1ddb01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,7,63],⟨[],[0]⟩⟩,[(35299,.height 7),(49834,.nested 5 6),(14868,.successor 6)],0x10000002022b328010000001c30c98f01000000183edff601000000175ac7a081000000105b0cc401000000025b970b010000001e04c0248100000014c60322010000000491123a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,0],⟨[],[0]⟩⟩,[(34185,.height 7),(33529,.nested 5 6),(32286,.nested 6 7)],0x10000001fa5ae26c10000001aecb64d410000001633be73c1000000117ac69a410000000db1a02f8100000002600d9f010000000a37811781000000006ca962010000001d865f3cc10000001903bc1441000000148118ebc10000000ffe75c3410000000c6ba409810000000186badb01000000095e2e5381000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,0],⟨[0],[]⟩⟩,[(28539,.height 6),(5705,.vote 4 5),(39555,.vote 5 6),(9357,.nested 4 5),(16843,.nested 5 6)],0x100000018bf29c20100000015162f6cc1000000116d3517810000000e0727f00100000007d7cb5c81000000068924e3e1000000029d40200100000010a48387410000000e4a2942010000000befcefcc1000000099574b781000000077e07a001000000029d4b1c81000000029d43c981000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,1,3,7,15,15,1],⟨[],[0]⟩⟩,[(34101,.height 7),(33597,.nested 5 6),(32302,.nested 6 7)],0x10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,3],⟨[],[0]⟩⟩,[(35540,.height 7),(32273,.nested 5 6),(32187,.nested 6 7)],0x10000001e978f74a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,7],⟨[],[0]⟩⟩,[(16146,.height 5),(29063,.height 7),(20345,.vote 5 6),(21528,.vote 6 7),(12917,.nested 6 7)],0x100000029aa4c3461000000249cdb99610000001f8f6afe610000001ade5e1f21000000157489c8610000000ad3a8ad810000000905b42e01000000039be1ac010000000e6f8fd7c10000000ad3ac5701000000039be55581000000039be1ac01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,15],⟨[],[0]⟩⟩,[(26330,.height 7),(24644,.vote 5 6),(29381,.vote 6 7),(7016,.nested 5 6),(12629,.nested 6 7)],0x10000001a4a2617410000001758d76941000000146788bb4100000011763a0d410000000f116e71010000000815caf1810000000647404c81000000030ffa3e0100000005e17fb70100000001f5d6758100000001f5d2cc01000000000000000,0x80,4⟩,
  ⟨⟨[0,1,3,7,15,15,31,0],⟨[],[0]⟩⟩,[(50933,.height 8),(5668,.nested 6 8),(43399,.nested 7 8)],0x100000033dc11b4c10000002ccbe8e98100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,0],⟨[0],[]⟩⟩,[(47805,.height 7),(6136,.wait 5 6 5),(46059,.nested 6 7)],0x10000002a2fb21f81000000238e8b4c410000001ced647901000000165cb526c10000000fab16d2810000001238b46dc10000000c471b02810000000247da2a010000000063e82c010000002eab5c00c1000000283c29438100000021ccf686410000001b5dc3c90100000014ff088cc10000000e7f5e4e81000000113eefffc10000000b7f4aaa81000000018009d201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,1],⟨[],[0]⟩⟩,[(47331,.height 8),(7876,.wait 6 7 6),(44793,.nested 7 8)],0x10000002e82a486c10000002a78e05c8100000023ee5754c10000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,3],⟨[],[0]⟩⟩,[(47275,.height 8),(7840,.wait 6 7 6),(44885,.nested 7 8)],0x10000002d264a9e0100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,7],⟨[],[0]⟩⟩,[(47639,.height 8),(9126,.wait 6 7 6),(43235,.nested 7 8)],0x10000002d1a695b6100000027c772e66100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,15],⟨[],[0]⟩⟩,[(47423,.height 8),(9163,.wait 6 7 6),(43414,.nested 7 8)],0x10000002ba35037d1000000265687cad10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,0],⟨[],[0]⟩⟩,[(47726,.height 9),(7075,.gap 6 8),(6590,.nested 7 9),(38609,.nested 8 9)],0x100000033dde849810000002d452ac84100000026ac6d47010000002013afc5c1000000197af2448100000012e234c341000000146383adc10000000e953105810000000e08ea60810000000a55e3698100000005b0b9c0c100000002f88bb50100000002aec9df010000000090989a01000000307a54ad810000002a29e3794100000023d97245010000001d890110c100000017388fdc8100000010e81ea84100000012696d92c10000000ce36737810000000c5e5d99810000000934b2358100000004473c3fc100000001d75a81010000000194d5b201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,0],⟨[0],[]⟩⟩,[(31862,.height 8),(5859,.gap 5 7),(30562,.nested 6 7),(31717,.nested 7 8)],0x10000001e27b740e100000019b5476f210000001542d79d6100000010d067cba10000000d3890ab610000000d042b47410000000a13f4c001000000029e7fa4e100000000c924eb810000000b415d6501000000089a8efb01000000015fd93e0100000000084c060100000022685eeea10000001dfa151fe1000000198bcb5121000000151d81826100000010af37b3a10000000d1b8696610000000ce721324100000009fb10ae010000000289c195e100000000b88cdf810000000b287953010000000889f6ef01000000014f413201000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,1],⟨[],[0]⟩⟩,[(34186,.height 9),(5591,.gap 6 8),(27875,.nested 7 8),(32348,.nested 8 9)],0x1000000249401ab4100000021a94ee2410000001cefde2f4100000018366d7c41000000137cfcc9410000000f8aecbc810000000f74ee3e410000000c22d3e68100000004894a0a0100000002611c9e010000000b8520ce81000000089c1e2681000000021243120100000000692bd4010000001f66ddd4410000001ae2030b41000000165d28424100000011d84d79410000000e1ad356810000000e04d4d8410000000ae7506a8100000003825c7801000000018ec4f6010000000a499d528100000007c9c67e81000000013feb6a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,3],⟨[],[0]⟩⟩,[(33655,.height 9),(6835,.gap 6 8),(27582,.nested 7 8),(31928,.nested 8 9)],0x10000002313b4ee810000001f50d459810000001c7251ae8100000017cb132f810000001323d4b0810000000f41de58010000000e70501a810000000b51e6cb010000000468d10d0100000001fff392010000000beb7b3301000000087a753501000000024cbdc6010000000062d1da010000001a84386c81000000160e62da8100000011988d48810000000de7ffdd010000000d16719f810000000a29713d010000000371c46c01000000013a4fde010000000ac305a50100000007b4d1810100000001871a1201000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,1,3,7,15,15,31,31,7],⟨[],[0]⟩⟩,[(33565,.height 9),(6846,.gap 6 8),(27630,.nested 7 8),(31959,.nested 8 9)],0x1000000220c5a69e10000001e4c0d02e10000001a8bbf9be100000017b008e221000000130b24cde10000000f2be0c4210000000e59a57dc10000000b3e3f0e010000000456d886a100000001f0f204810000000bdb66fd0100000008700b3101000000023f85fc01000000005be56401000000161280a021000000119b8f3de10000000dea3de6210000000d18029fc10000000a2a8ee20100000003711b0ca10000000139273c810000000ac7b6d10100000007b84069010000000187bb3401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,15],⟨[],[0]⟩⟩,[(34849,.height 9),(8787,.gap 6 8),(24482,.nested 7 8),(31882,.nested 8 9)],0x100000023841f9e410000001f9f15eb410000001bba0c384100000017d502854100000014d40281c100000010e03004810000000ec33f2ec10000000ba4ad96c100000005f3d10bc100000002ab1ae0c10000000ca9ca1241000000082aa2a3010000000348b62b0100000000a9c5ea01000000124e11ca010000000e91fae0c10000000c92316c0100000009c882c901000000044b6242c10000000178b5fd010000000ac4ae730100000006d716cf0100000001f6cbd201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,31],⟨[],[0]⟩⟩,[(15948,.height 6),(15948,.height 7),(5465,.height 8),(24334,.height 9),(19889,.vote 7 8),(10030,.vote 8 9),(8386,.nested 8 9)],0x10000003fc4402dc100000038df2480c100000031fa08d3c10000002b14ed26c1000000242fd179c10000001df7cc1a4100000019ef468a81000000150e6cbb0100000011b8e1a6810000000a97c8eb41000000100a7bc40100000008e961340100000008e961340100000003908d480100000011d2b018810000000ab199320100000008e9580c41000000039085f50100000008e961340100000003908d480100000003908d4801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,47],⟨[],[0]⟩⟩,[(20193,.height 7),(20193,.height 8),(20193,.height 9),(27552,.vote 7 8),(11871,.vote 8 9)],0x10000003f30569401000000386b28bb0100000031a5fae2010000002ae0cd0901000000241b9f30010000001d567157010000002090c36d010000001a8c28e5010000000fcc15a5010000000d461472810000000f0b8254010000000b48a1bf0100000006c52dd901000000048373e601000000120dcf98010000000d8a5bb201000000048373e601000000048373e601000000000000000,0xa,4⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,63],⟨[],[0]⟩⟩,[(9838,.height 7),(28644,.height 8),(20286,.height 9),(25613,.vote 7 8),(7262,.vote 8 9),(8358,.nested 7 8)],0x10000003dd6764441000000374518944100000030b3bae4410000002a225d34410000002390ff84410000001d3b69c8c10000001f70b905c1000000191b234a410000000fdeb5b6010000000c8d9639010000000f1d345b810000000b55e65a4100000006cd294e010000000488c634010000000d9a4b49010000000488c634010000000488bee101000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,95],⟨[],[0]⟩⟩,[(6871,.height 8),(36774,.height 9),(56307,.vote 6 7),(47,.both 6 7)],0x1000000324c4293610000002d6b910c61000000288adf856100000023aa2dfe610000001ec995c49100000019ea8862210000001508001c310000001028c01f610000000b5335b5210000000b4a8c7801000000148a776f210000000c51d89661000000083dffccc1000000083839a401000000018eef92c10000000189296a010000000002e31461000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,127],⟨[],[0]⟩⟩,[(2,.height 8),(29944,.height 9),(57672,.vote 6 7),(12382,.vote 8 9)],0x100000024d030c60100000021776db8010000001e1eaaaa010000001ac5e79c01000000176d248e0100000014145f0f0100000011006fa2010000000da7ac94010000000da7ac94010000000a71485a0100000010bb8608010000000a0a1d38010000000a0a1d380100000006b168d00100000000001d4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,159],⟨[],[0]⟩⟩,[(33333,.height 6),(33333,.height 7),(33333,.height 9)],0x10000005f9d656101000000547066d40100000049436847010000003e1669ba0100000032e96b2d0100000028fa500501000000204918420100000018d5c3e40100000018d5c3e4010000000b2cfe8d010000002186fba70100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,223],⟨[],[0]⟩⟩,[(50000,.height 6),(50000,.height 9)],0x10000005efeb1f00100000053d1ac100100000048a4a630010000003d77a05001000000324a9a70010000002cb41780010000001bf08eb001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,15,31,31,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a0010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,47],⟨[],[0]⟩⟩,[(22762,.height 7),(22762,.height 8),(54476,.vote 5 6)],0x10000002b3ed7be0100000026286402010000002111f046010000001bfb7c8a0100000016e508ce0100000010f581c80100000010f581c8010000000cb821560100000007a1ad9a01000000051673bc0100000007a1ad9a01000000051673bc01000000000000000,0x1000,4⟩,
  ⟨⟨[0,1,3,7,15,15,31,63],⟨[],[0]⟩⟩,[(3290,.height 7),(22913,.height 8),(63986,.vote 5 6),(9811,.slope 7 8)],0x100000017cd3c2a0100000014df8fa90100000011f1e328010000000f0436a7010000000c168a2601000000063b312401000000063b312401000000034d84a30100000004648dbe0100000002edb3d40100000002eda52e01000000000000000,0x0,4⟩,
  ⟨⟨[0,1,3,7,15,15,31,95],⟨[],[0]⟩⟩,[(44460,.height 8),(55488,.vote 6 7),(52,.gap 6 7)],0x100000031aba514010000002cb3a2500100000027bb9f8c0100000022c39cc8010000001dcb9a040100000018d5141c0100000013db947c010000000ee50e940100000009f5f8f80100000009f00588010000000002f9b801000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,1,3,7,15,15,31,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000327bffb3810000002b5edb8b010000002441b762810000001d24933a010000001d24933a0100000016076f118100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e4010000002f63f40781000000289ed12b0100000021d9ae4e810000001b148b72010000001b148b7201000000144f689581000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa01000000311676c5410000002a164fe081000000231628fbc10000001c160217010000001c160217010000001515db32410000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000030b629734100000029c0b5d08100000022cb422dc10000001bd5ce8b010000001bd5ce8b0100000014e05ae84100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,1],⟨[],[0]⟩⟩,[(51515,.height 9),(48485,.nested 8 9)],0x10000003df99fbb4100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,3],⟨[],[0]⟩⟩,[(51473,.height 9),(48527,.nested 8 9)],0x10000003c9103728100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,7],⟨[],[0]⟩⟩,[(51406,.height 9),(48594,.nested 8 9)],0x10000003b1f65dd810000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a6010000001d0a23a60100000015efd4968100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e010000001b276d6e01000000145d921281000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,15],⟨[],[0]⟩⟩,[(52688,.height 9),(47312,.nested 8 9)],0x10000003b7bf7600100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,31],⟨[],[0]⟩⟩,[(52490,.height 9),(47510,.nested 8 9)],0x10000003972e5d20100000033952594010000002db765560100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,47],⟨[],[0]⟩⟩,[(86047,.height 8),(13953,.height 9)],0x100000067b39a86010000005c8694a60100000051598ec601000000462c88e6010000003aff8306010000002fd27d26010000002fd27d260100000024a577460100000024a57746010000001978716601000000031e65a60100000026774c34010000001cd9792701000000133ba61a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,63],⟨[],[0]⟩⟩,[(86301,.height 8),(13699,.height 9)],0x100000067a511d2010000005c780bf201000000514b061201000000461e0032010000003af0fa52010000002fc3f472010000002fc3f472010000002496ee92010000002496ee92010000001969e8b201000000030fdcf2010000001cef463501000000134a2ece01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,95],⟨[],[0]⟩⟩,[(87097,.height 8),(12903,.height 9)],0x1000000677785aa010000005c4a7fca01000000511d79ea0100000045f0740a010000003ac36e2a010000002f96684a010000002f96684a010000002469626a010000002469626a01000000193c5c8a0100000002e250ca010000001d339871010000001377baf601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de0100000050dc5bfe0100000045af561e010000003a82503e010000002f554a5e010000002f554a5e010000002428447e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,31,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,47],⟨[],[0]⟩⟩,[(9778,.height 5),(53094,.height 7),(24752,.nested 5 6),(12376,.successor 6)],0x1000000385e59ec01000000315791a4010000002a50c95c01000000234a0114010000001e565798010000000da6da9e0100000016c0c1b2010000000919e714010000000919e71401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,15,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 5 6)],0x100000037f6dbc80100000031befc40010000002b871cb801000000254f3d30010000001f175da80100000012a79e980100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,1,3,7,15,31,0],⟨[],[0]⟩⟩,[(51473,.height 7),(48527,.nested 6 7)],0x1000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,0],⟨[0],[]⟩⟩,[(51473,.height 6),(48527,.nested 5 6)],0x10000002b4f0ce98100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,1],⟨[],[0]⟩⟩,[(51406,.height 7),(48594,.nested 6 7)],0x10000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,3],⟨[],[0]⟩⟩,[(52688,.height 7),(47312,.nested 6 7)],0x10000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,7],⟨[],[0]⟩⟩,[(52542,.height 7),(47458,.nested 6 7)],0x10000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,15],⟨[],[0]⟩⟩,[(54717,.height 7),(45283,.nested 6 7)],0x10000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,0],⟨[],[0]⟩⟩,[(51410,.height 8),(41902,.nested 6 8),(6688,.nested 7 8)],0x100000034d86b25810000002dbe061d0100000026a3a114810000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e810000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,0],⟨[0],[]⟩⟩,[(32815,.height 7),(35296,.nested 5 6),(31889,.nested 6 7)],0x10000001dc5400a010000001936514c4100000014a7628e81000000101873d0c10000000c85f9fb01000000016f32af810000000a4689f8010000000034fc74010000002130c249c10000001cbc51c6010000001847e1424100000013d370be810000000f5f003ac10000000be7049f01000000010539c78100000009dc911001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,1],⟨[],[0]⟩⟩,[(51354,.height 8),(42015,.nested 6 8),(6631,.nested 7 8)],0x10000003208a81d010000002da759ab81000000268e2841010000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,3],⟨[],[0]⟩⟩,[(34101,.height 8),(33597,.nested 6 7),(32302,.nested 7 8)],0x1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,7],⟨[],[0]⟩⟩,[(35540,.height 8),(32273,.nested 6 7),(32187,.nested 7 8)],0x100000022905e30a10000001e978f74a10000001a9ec0b8a1000000178c2a24e100000012ad2340a10000000eb4f1fd21000000032938f3210000000a8410b38100000000bfdc360100000014aabd5241000000102ba489010000000c9361608100000001c7848c810000000904584781000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,15],⟨[],[0]⟩⟩,[(35484,.height 8),(32258,.nested 6 7),(32258,.nested 7 8)],0x1000000219e2dc3410000001da6f92f4100000019afc49b4100000015b890074100000012a8159cc10000000eb0e108c100000003278f3ac10000000a7475570100000000b897dc01000000103916eb010000000c9e2e450100000001cd7453010000000903459f01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,31],⟨[],[0]⟩⟩,[(18742,.height 6),(18742,.height 7),(18742,.height 8),(27685,.vote 6 7),(16089,.vote 7 8)],0x1000000388dbfb60100000032451c30010000002bfc78aa0100000025b3d524010000001f6b319e0100000019228e18010000000c91470c010000000a79108a0100000004306d04010000000c91470c0100000004306d040100000004306d0401000000000000000,0x2,3⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,0],⟨[],[0]⟩⟩,[(50296,.height 9),(4841,.nested 7 9),(44863,.nested 8 9)],0x100000039b1ee4b8100000032af70a5810000002bacf2ff8100000024aa7559810000001da7f7b38100000016a57a0d810000000fa2fc67810000001321f6c8c10000000ccc99d081000000019e011b810000000021dfe00100000038e6af0b8100000031f52155810000002b03939f81000000241205e9810000001d20783381000000162eea7d810000000f3d5cc78100000012cd4718c10000000c88da1081000000015a415b81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,1,3,7,15,31,31,63,0],⟨[0],[]⟩⟩,[(47579,.height 8),(5067,.wait 6 7 6),(47355,.nested 7 8)],0x10000002feda6ad410000002949b2140100000022a5bd7ac10000001c01c8e181000000156b6d5ee10000000eb9dfaf010000001245c798c10000000c32cad0810000000156c44f41000000000cd140010000003644b3c6810000002fa727cd4100000029099bd401000000226c0fdac10000001bce83e181000000153e90fee10000000e936bef010000001225bc78c10000000c19285081000000013d21cf41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,1],⟨[],[0]⟩⟩,[(50933,.height 9),(5668,.nested 7 9),(43399,.nested 8 9)],0x1000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,3],⟨[],[0]⟩⟩,[(51370,.height 9),(7375,.nested 7 9),(41255,.nested 8 9)],0x10000003801df9b0100000032442a7d010000002de2498f8100000026c8c041010000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df78100000024073905010000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,7],⟨[],[0]⟩⟩,[(47275,.height 9),(7840,.wait 7 8 7),(44885,.nested 8 9)],0x1000000326ed70f010000002d264a9e0100000027ddbe2d0100000023d63c9fc10000001d4ca54b0100000016d8182241000000103976a18100000011849e22410000000bdb54ad8100000002fc33a0010000000088c1c401000000216ed4adc10000001b299e3b0100000014f971f4410000000e9f315581000000102eb9b8410000000ac9d1258100000001eab01801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,15],⟨[],[0]⟩⟩,[(47639,.height 9),(9126,.wait 7 8 7),(43235,.nested 8 9)],0x1000000326d5fd0610000002d1a695b6100000027c772e66100000022747c71610000001e56c3a2a100000017e70d32a100000011465b6c2100000011855193c10000000c02364a810000000404f7df2100000000fbffb8010000001a94f94e0100000014a342ba010000000e8090cf810000000f0f5247c10000000a0a36da81000000023b2cfa81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,31],⟨[],[0]⟩⟩,[(47423,.height 9),(9163,.wait 7 8 7),(43414,.nested 8 9)],0x100000030f018a4d10000002ba35037d1000000265687cad10000002109bf5dd10000001bbcf6f0d100000017bf4b02f100000011236616d1000000115cd7a3810000000bdfb19f0100000003eb9c3e9100000000e565960100000014b91432a10000000e8fe211810000000f1f59ac810000000a14e67301000000023d7dcf41000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,63],⟨[],[0]⟩⟩,[(16152,.height 7),(16152,.height 8),(16152,.height 9),(29309,.vote 7 8),(22235,.vote 8 9)],0x1000000345942a8010000002eeeec5001000000298495f801000000241a3fa0010000001eafe94801000000194592f00100000015a95960010000000e70e640010000000ad4acb00100000009068fe801000000039c3990010000000ad4acb001000000039c399001000000039c399001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,95],⟨[],[0]⟩⟩,[(39222,.height 8),(39222,.height 9),(21556,.vote 6 7)],0x10000005348dba6010000004a848ea20100000041c0419e0100000038fbf49a010000003037a7960100000027735a92010000001d3900b8010000001d3900b80100000015eac08a010000000d2673860100000008c44d04010000000d2673860100000008c44d0401000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,127],⟨[],[0]⟩⟩,[(36937,.height 8),(36937,.height 9),(26127,.vote 6 7)],0x10000004e6ebeb101000000462d315b010000003deba4050100000035aa16af010000002d688959010000002526fc03010000001b852c74010000001ce56ead0100000014a3e157010000000c6254010100000008418d560100000008418d5601000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,1,3,7,15,31,31,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,95],⟨[],[0]⟩⟩,[(42251,.height 6),(50596,.height 8),(4769,.nested 6 7),(2384,.successor 7)],0x10000005767376b810000004d06d7ae8100000042a677f18100000038461834810000002de5b8778100000023eba9f741000000102a030e010000001af0ccbfe10000000ac6b678010000000ac6ba2181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,31,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 6 7)],0x100000053488ebe810000004a6a056b81000000418b7c188100000038acf2c5810000002fce69728100000026efe01f810000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,0],⟨[],[0]⟩⟩,[(51515,.height 8),(48485,.nested 7 8)],0x100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,1,3,7,15,31,63,0],⟨[0],[]⟩⟩,[(51515,.height 7),(48485,.nested 6 7)],0x10000003275e979410000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,1],⟨[],[0]⟩⟩,[(51473,.height 8),(48527,.nested 7 8)],0x100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,3],⟨[],[0]⟩⟩,[(51406,.height 8),(48594,.nested 7 8)],0x10000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,7],⟨[],[0]⟩⟩,[(52688,.height 8),(47312,.nested 7 8)],0x100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,15],⟨[],[0]⟩⟩,[(52542,.height 8),(47458,.nested 7 8)],0x10000003417280c810000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,31],⟨[],[0]⟩⟩,[(54717,.height 8),(45283,.nested 7 8)],0x1000000358f52e0810000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,0],⟨[],[0]⟩⟩,[(51445,.height 9),(41796,.nested 7 9),(6759,.nested 8 9)],0x10000003c042d10a100000034e907c5610000002dcde27a2100000026b2bd2ee10000001f9797e3a1000000187c72986100000011614d4d21000000032b02b6a10000000cf837960100000000a55dfc010000003827236681000000315ead19410000002a9636cc0100000023cdc07ec10000001d054a3181000000163cd3e4410000000f745d970100000001e370fc810000000bad7b9e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,0],⟨[0],[]⟩⟩,[(32148,.height 8),(35933,.nested 6 7),(31920,.nested 7 8)],0x100000021629913c10000001ce686d3c1000000186a7493c100000013ee6253c10000000f725013c10000000bf7411d8100000000fd160a010000000a24389181000000000d0bd80100000025906443c1000000211ad7efc10000001ca54b9bc1000000182fbf47c100000013ba32f3c10000000f44a69fc10000000bd01d958100000000e2fe5a010000000a0a20e181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,1],⟨[],[0]⟩⟩,[(51410,.height 9),(41902,.nested 7 9),(6688,.nested 8 9)],0x1000000393bba490100000034d86b25810000002dbe061d0100000026a3a114810000001f893c0c01000000186ed70381000000115471fb01000000031fa7ea010000000cf7c9b90100000000a15c980100000031625c17810000002a98a55b0100000023ceee9e810000001d0537e201000000163b8125810000000f71ca690100000001de5cf0010000000bb5108901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,3],⟨[],[0]⟩⟩,[(51354,.height 9),(42015,.nested 7 9),(6631,.nested 8 9)],0x100000037c5e80b010000003208a81d010000002da759ab81000000268e2841010000001f74f6d681000000185bc56c0100000011429401810000000310312c810000000cf30d9081000000009af3f8010000002aa095d38100000023d4de65010000001d0926f681000000163d6f88010000000f71b8198100000001da493c810000000bbd25a081000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,7],⟨[],[0]⟩⟩,[(34101,.height 9),(33597,.nested 7 8),(32302,.nested 8 9)],0x1000000255b6f22c1000000218bcbf3c10000001dbc28c4c10000001ad3905041000000161ce266c10000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,15],⟨[],[0]⟩⟩,[(35749,.height 9),(31982,.nested 7 8),(32268,.nested 8 9)],0x100000026dde1308100000022df17b1810000001ee04e32810000001ae184b38100000017c987ad8100000012e3f1b5810000000ee31c8801000000034e6f03010000000a7de6550100000000c72f360100000014cab0a4810000001048b247810000000cab74b50100000001ddf6660100000008ef87e901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,31],⟨[],[0]⟩⟩,[(71138,.height 7),(17480,.height 9),(11382,.nested 8 9)],0x1000000558baa16410000004ba448784100000041bce6da4100000037d5853c410000002dee239e4100000024582b10c10000001a1f60624100000005adcb054100000012a068e401000000015cee2c010000001fcd156e810000001642c1d601000000032e1aa5010000000fe68c8c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,63],⟨[],[0]⟩⟩,[(41951,.height 7),(29024,.height 8),(29024,.height 9)],0x10000006494f2f5010000005967f468010000004e3af5db01000000430df74e0100000037e0f8c1010000002cb3fa34010000002186fba7010000001037eaa00100000013d4871081000000067cc4400100000013d4871081000000067cc440010000000960749a01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,1,3,7,15,31,63,63,127,0],⟨[],[0]⟩⟩,[(50376,.height 10),(4908,.nested 8 10),(44716,.nested 9 10)],0x100000040daf9540100000039d6c43a0100000032d28f20010000002bce5a060100000024ca24ec010000001dc5efd20100000016c1bab8010000000fbd859e01000000132914af010000000cd465aa0100000001b51b6a01000000002b07a0010000003fc347c40100000038d4967a0100000031e5e530010000002af733e6010000002408829c010000001d19d15201000000162b2008010000000f3c6ebe0100000012bd819f010000000c7e566a01000000015f0c2a01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,0],⟨[0],[]⟩⟩,[(47611,.height 9),(5101,.wait 7 8 7),(47287,.nested 8 9)],0x100000036a2cb59810000002ffe68e341000000295a066d0100000022b5a3f6c10000001c11418081000000157a8f7ca10000000ec87c94010000001249def5c10000000c376d5681000000016456c2c100000000128a18010000003cceac33c100000036338ec9810000002f98715f4100000028fd53f5010000002262368ac10000001bc71920810000001539ac28a10000000e90de4c01000000121b85b9c10000000c12592681000000013f4292c1000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,1],⟨[],[0]⟩⟩,[(50938,.height 10),(5626,.nested 8 10),(43436,.nested 9 10)],0x10000003f3da800810000003aeb3a270100000033daf5e4810000002ccab1a20100000025ba6d5f810000001eaa291d010000001799e4da810000001089a0980100000013408a8b010000000cf979da010000000269181301000000006b5878010000003867275701000000318c8f50810000002ab1f74a0100000023d75f43810000001cfcc73d0100000016222f36810000000f4797300100000012342d5f010000000c22c8ea010000000192672301000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,3],⟨[],[0]⟩⟩,[(50933,.height 10),(5668,.nested 8 10),(43399,.nested 9 10)],0x10000003ddf863681000000382e51c78100000033dc11b4c10000002ccbe8e98100000025bbc01e410000001eab975301000000179b6e87c1000000108b45bc81000000133b2418c10000000cf5af6481000000026af42601000000006ac5fc010000003190d0cac10000002ab60afd8100000023db4530410000001d007f63010000001625b995c10000000f4af3c88100000012303522c10000000c20236c810000000195682e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,7],⟨[],[0]⟩⟩,[(51370,.height 10),(7375,.nested 8 10),(41255,.nested 9 10)],0x10000003dbf94b9010000003801df9b0100000032442a7d010000002de2498f8100000026c8c041010000001faf36f2810000001895ada401000000117c24558100000012d22436c10000000cc05b0c81000000034911b881000000009cc8b8010000002ad25df78100000024073905010000001d3c1412810000001670ef20010000000fa5ca2d81000000114a2e6ac10000000b86c99c81000000020f804881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,15],⟨[],[0]⟩⟩,[(9710,.height 8),(46507,.height 10),(43783,.nested 9 10)],0x100000040d36bbc010000003a8b0a21010000003442a886010000002dfa46eb0100000028eb0e6141000000216983b50100000019e7f908c100000012666e5c8100000013df13dec10000000d73575c810000000363590401000000009bde5801000000262da5d5410000001efa0a550100000017c66ed4c10000001092d3548100000012596802c10000000c3b9aac81000000022b9c5401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,31],⟨[],[0]⟩⟩,[(11570,.height 8),(46779,.height 10),(41651,.nested 9 10)],0x100000042d878d8c10000003c531801c100000035cdb72ac10000002f485653c100000028c2f57cc100000023677de8010000001bb833cec10000001408e9b58100000014523bd9c10000000dedf6f68100000004aa55830100000001256d30010000001f0858710100000017ebc4efc100000010cf316e810000001174aae1c10000000ba31c968100000002960a6c01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,63],⟨[],[0]⟩⟩,[(11494,.height 8),(47126,.height 10),(41379,.nested 9 10)],0x1000000421749e4010000003b8a28300100000034fd067c010000002e6fe4c80100000027e2c314010000002155a160010000001bf076e241000000143b5df801000000148d999ac10000000e2159428100000004d12c23810000000148d8920100000017c3b707c100000010b30a668100000011577c2dc10000000b8fa81e810000000291b12401000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,127],⟨[],[0]⟩⟩,[(33333,.height 8),(33333,.height 9),(33333,.height 10)],0x10000006ed386f64100000063a6886941000000587989dc410000004d4c8b4f41000000421f8cc24100000036f28e35410000002bc58fa8410000002186fba7010000001a13a7490100000012a052eb0100000012a052eb010000000773545e0100000012a052eb010000000773545e010000000773545e01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,191],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000737be76001000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be40010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,255],⟨[],[0]⟩⟩,[(50000,.height 9),(50000,.height 10)],0x1000000743aa38001000000690d9da0010000005de097c00100000052b391e00100000047868c00010000003c59862001000000312c8040010000002540be4001000000271d9490010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,383],⟨[],[0]⟩⟩,[(50000,.height 8),(50000,.height 10)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002540be4001000000165a0bc00100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,127,511],⟨[],[0]⟩⟩,[(100000,.height 10)],0x10000007aef40a0010000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,63,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000684ee180010000005d21dba00100000051f4d5c00100000046c7cfe0010000003b9aca0001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,1,3,7,15,31,63,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,0],⟨[],[0]⟩⟩,[(51538,.height 9),(48462,.nested 8 9)],0x100000040b6480481000000399923dc01000000327bffb3810000002b5edb8b010000002441b762810000001d24933a0100000016076f11810000000eea4ae90100000000b00298010000003cee39c081000000362916e4010000002f63f40781000000289ed12b0100000021d9ae4e810000001b148b7201000000144f6895810000000d8a45b901000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,0],⟨[0],[]⟩⟩,[(50187,.height 8),(49813,.nested 7 8)],0x100000038169daa01000000311676c5410000002a164fe081000000231628fbc10000001c160217010000001515db32410000000e15b44d8100000000156684010000003ea110b8c100000037ab9d160100000030b629734100000029c0b5d08100000022cb422dc10000001bd5ce8b0100000014e05ae8410000000deae74581000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,1],⟨[],[0]⟩⟩,[(51515,.height 9),(48485,.nested 8 9)],0x10000003df99fbb4100000039928f4a010000003275e979410000002b5943a881000000243c9dd7c10000001d1ff8070100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b6074100000028a3c0988100000021ddcb29c10000001b17d5bb010000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,3],⟨[],[0]⟩⟩,[(51473,.height 9),(48527,.nested 8 9)],0x10000003c9103728100000036d05bef81000000326acc03c10000002b4f0ce98100000024334dcf410000001d178eb50100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000021e54dc5410000001b1dd7d101000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,7],⟨[],[0]⟩⟩,[(51406,.height 9),(48594,.nested 8 9)],0x10000003b1f65dd810000003560a913810000002fa1ec49810000002b3ec1c501000000242472b5810000001d0a23a60100000015efd496810000000ed585870100000000a0e7680100000028bb24250100000021f148c9810000001b276d6e01000000145d9212810000000d93b6b701000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,15],⟨[],[0]⟩⟩,[(52688,.height 9),(47312,.nested 8 9)],0x10000003b7bf7600100000035988cf0010000002fb522800100000029d1b810010000002540b47c010000001e0ae3300100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a7009300100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,31],⟨[],[0]⟩⟩,[(52542,.height 9),(47458,.nested 8 9)],0x100000039f66526810000003417280c810000002e37eaf2810000002858add881000000227970be810000001deda5d60100000016baf68a810000000f88473f010000000122e8a8010000001a84ebde0100000013e3b0e6810000000d4275ef01000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,63],⟨[],[0]⟩⟩,[(54717,.height 9),(45283,.nested 8 9)],0x10000003bacca2781000000358f52e0810000002f71db998100000029546452810000002336ed0b810000001d1975c481000000183fe223c100000010de873681000000021bd15c0100000012fa56bdc10000000ca6e47e81000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,127],⟨[],[0]⟩⟩,[(88235,.height 8),(11765,.height 9)],0x1000000673667be010000005c0961de0100000050dc5bfe0100000045af561e010000003a82503e010000002f554a5e010000002428447e0100000018fb3e9e0100000002a132de0100000013b8d8e201000000000000000,0x0,2⟩,
  ⟨⟨[0,1,3,7,15,31,63,127,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e00100000059682f00010000004e3b292001000000430e23400100000037e11d60010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,1,1,3,15,15,31,31,15,0,0,0,0] [] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3))) (Vetted.join (Vetted.all validated4) (Vetted.join (Vetted.all validated5) (Vetted.all validated6)))) (Vetted.join (Vetted.join (Vetted.all validated7) (Vetted.join (Vetted.all validated8) (Vetted.all validated9))) (Vetted.join (Vetted.all validated10) (Vetted.join (Vetted.all validated11) (Vetted.all validated12))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated13) (Vetted.join (Vetted.all validated14) (Vetted.all validated15))) (Vetted.join (Vetted.all validated16) (Vetted.join (Vetted.all validated17) (Vetted.all validated18)))) (Vetted.join (Vetted.join (Vetted.all validated19) (Vetted.join (Vetted.all validated20) (Vetted.all validated21))) (Vetted.join (Vetted.join (Vetted.all validated22) (Vetted.all validated23)) (Vetted.join (Vetted.all validated24) (Vetted.all validated25)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.join (Vetted.all validated27) (Vetted.all validated28))) (Vetted.join (Vetted.all validated29) (Vetted.join (Vetted.all validated30) (Vetted.all validated31)))) (Vetted.join (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34))) (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.all validated36)) (Vetted.join (Vetted.all validated37) (Vetted.all validated38))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated39) (Vetted.join (Vetted.all validated40) (Vetted.all validated41))) (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44)))) (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47))) (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.all validated49)) (Vetted.join (Vetted.all validated50) (Vetted.all validated51)))))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .reserve
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,1,1,3,15,15,31,31,15,0,0,0,0] [] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,1,1,3,15,15,31,31,15,0,0,0,0] [] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .reserve
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,1,1,3,15,15,31,31,15,0,0,0,0] [] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,1,1,3,15,15,31,31,15,0,0,0,0] [] 10 .many := by
  have v := Vetted.nil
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H4_R1.H4 := by
  intro tables d s pre c a b3 v low 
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
  exact ⟨Or.inr low,Or.inl rfl⟩
