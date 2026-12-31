import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H4_R1_H1_R1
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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,95],true⟩ [⟨[],[0]⟩],.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,7,31,23,0,0,0,0,0] [0,0,1,1,7,7,31,95,47,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23],⟨[],[0]⟩⟩,[(15954,.height 8),(35740,.vote 2 3),(28031,.vote 4 5),(4708,.vote 7 8),(4112,.wait 6 7 6),(9699,.nested 7 8),(1757,.slope 6 7)],0x100000010c44a41010000000efbd7ab010000000dcdde96410000000c056c00410000000c056c00410000000a2ddceec10000000d3365150100000009a27fe90100000009a27fe90100000007e51651010000000886f4ea41000000067fdc48a1000000074df51b41000000050ce39d410000000597a269c10000000431ba4481000000037ec38d010000000165e9fa01000000045536fc4100000003011357a10000000218d978c10000000165e650810000000165e5aa01000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31],⟨[],[0]⟩⟩,[(14174,.height 8),(59949,.vote 2 3),(425,.vote 6 7),(17388,.vote 7 8),(3101,.both 6 7),(4962,.nested 7 8)],0x1000000101822b5a10000000e829d3ba10000000ced17c1a10000000b579247a10000000b579247a100000009bcc9c5810000000d0c8378e100000009e17884e100000009e17884e100000008527867710000000852786771000000071444ae11000000072c54c21100000005ef87af1100000005ef87af1100000004dcbdaa210000000380ff2ae1000000020f1d680100000001ee7b2a1100000000be82da2100000000be7b8721000000000000000,0x10020080000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,39],⟨[],[0]⟩⟩,[(26898,.height 7),(26898,.height 8),(46203,.vote 5 6)],0x1000000331a7c36010000002d175e8a010000002d175e8a01000000271440de01000000271440de010000002111233201000000271440de01000000211123320100000021112332010000001b0e0586010000001a0d809401000000140a62e801000000180c76b001000000140a62e801000000140a62e8010000000f07ca2e010000000904ac820100000006031dac010000000c063b58010000000904ac82010000000904ac820100000006031dac01000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,47],⟨[],[0]⟩⟩,[(26435,.height 7),(26435,.height 8),(47130,.vote 5 6)],0x100000032394b49010000002c50abd7010000002c50abd70100000026680c650100000026680c6501000000207f6cf30100000026680c6501000000207f6cf301000000207f6cf3010000001a96cd810100000019ff8a5c0100000013b2137c0100000019ff8a5c0100000013b2137c0100000014ae2e0f010000000ec58e9d0100000008dcef2b0100000005e89f720100000008dcef2b0100000005e89f7201000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,55],⟨[],[0]⟩⟩,[(12711,.height 7),(22787,.height 8),(59463,.vote 5 6),(5038,.slope 7 8)],0x100000021b8a67f010000001dc10b61010000001dc10b610100000019c970430100000019c970430100000015d1d5250100000019c970430100000015d1d5250100000015d1d5250100000011da3a07010000000f0988f5010000000c491f5e010000000f0988f5010000000c7a4660010000000b11edd7010000000882ab420100000005f368ad0100000003f79b1e0100000005f368ad0100000003f79b1e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,63],⟨[],[0]⟩⟩,[(14239,.height 7),(23748,.height 8),(57259,.vote 5 6),(4755,.slope 7 8)],0x10000002415e658010000001fd7153f010000001fd7153f010000001b984426010000001b984426010000001759730d010000001b984426010000001759730d010000001759730d01000000131aa1f401000000119de7a5010000000d43fa1e0100000011c6924a010000000d87c131010000000d87c131010000000948f01801000000065e2ea901000000043ec9c601000000043ed86c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,95],⟨[],[0]⟩⟩,[(39181,.height 8),(30624,.vote 2 3),(11482,.vote 6 7),(18713,.wait 6 7 6)],0x1000000270a9ea6e1000000239e75c6e10000001f3d7b8fe10000001adc8158e10000001adc8158e100000016adbf2ec10000002154ddaae10000001892e93ce10000001892e93ce100000014642712c100000014642712c1000000121a8ef6c10000000d875aa7010000000b3dc28b010000000b3dc28b0100000008f42a6f0100000010aa72ed3100000008c1f46e010000000493344fc1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,7,31,23,0,0,0,0,0] [0,0,1,1,7,7,31,95,47,0,0,0,0] 12 .minima := by
  have v := (Vetted.all validated1)
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,7,31,23,0,0,0,0,0] [0,0,1,1,7,7,31,95,47,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,7,31,23,0,0,0,0,0] [0,0,1,1,7,7,31,95,47,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,1,7,7,31,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,151],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,183],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,255],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,7,31,31,95,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,191],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,223],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,351],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,383],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,479],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95,511],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,31,127,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,159],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,191],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,223],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,383],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,511],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]],.leaf ⟨[0,0,1,1,7,7,31,31,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,7,31,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,7,31,95,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,1,7,7,31,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,151],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,159],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,183],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,223],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,23,255],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,95],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,7,31,31,127,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,159],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,223],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,255],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,383],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,127,511],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,7,31,31,159],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,223],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,31,255],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,7,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,63],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,7,31,95,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,47],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,7,31,23,0,0,0,0,0] [0,0,1,1,7,7,31,95,47,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,2],⟨[0,1],[]⟩⟩,[(12930,.height 8),(29190,.vote 3 4),(373,.vote 5 6),(12689,.vote 6 7),(25473,.vote 7 8),(270,.wait 3 4 3),(4025,.both 5 6),(6440,.nested 6 7),(8609,.nested 7 8)],0x10000000f0e0c85110000000d5f4450910000000ccf96b2d10000000ba9f137b10000000c21808b810000000b13a942a10000000a98822921000000097457e1310000000a058fdc710000000845a43dd1000000093c0aa01100000006c1e43411000000073e5d549100000005cb8455a100000004d441182100000002e5c35b81000000054fc297d100000004689a4d6100000003381d3901000000026a1cc541000000026a1cc54100000000f73fe60100000009428d2111000000080f64df9100000006d5b1b9b100000006bb09b7a10000000597584931000000062890447100000004e44498d100000004e36b15110000000360848f1100000003dcfdaf9100000002e5c4a3a1000000026a21592100000000f7438f810000000342c595f1000000027a1bb2110000000172d4c8d100000000f73d84a100000000f73d84a1000000000000000,0x5b200008001000200229000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,3],⟨[0,1],[]⟩⟩,[(11692,.height 8),(27775,.vote 3 4),(915,.vote 5 6),(13733,.vote 6 7),(30160,.vote 7 8),(220,.wait 3 4 3),(3272,.both 5 6),(5235,.nested 6 7),(6998,.nested 7 8)],0x10000000d6e55a5c10000000c5277bec10000000bddad10410000000acd2e32410000000b3fdad8c10000000a42b7fd8100000009de9c8c8100000008cf543f81000000094572c74100000007c041fba100000008b1d8ff41000000066ac36d4100000006d0022ac10000000580b96d810000000495f2dc0100000002e22c2b0100000004a5e933c1000000041518344100000003030a20c1000000024af4c761000000024af95b41000000010c97c401000000068d3508c1000000058e375e41000000058a0d0b81000000049cf52f81000000051313b74100000004142ecda100000003f92e0d4100000002beb03f410000000323eefcc1000000025af2218100000001f677720100000000c8fca30100000002b81dce41000000021db73621000000012d77654100000000c8f8db8100000000c8fc8501000000000000000,0x6362000110008c00011400018b200000000000000002000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,5],⟨[0,1],[]⟩⟩,[(11641,.height 8),(30970,.vote 1 2),(13764,.vote 6 7),(18458,.vote 7 8),(7751,.both 1 2),(244,.wait 3 4 3),(3624,.both 5 6),(5798,.nested 6 7),(7751,.nested 7 8)],0x100000009444f9dd100000008e5f8a2010000000d968b610100000009fb065e610000000ab2d0626100000007e579c1a10000000bcb62d821000000087961e50100000008fc409b0100000007641e3a0100000007567ffc8100000006155bb2410000000685884e4100000005379a830100000004590481e1000000029bce408100000004c84f2b4100000003e9a9e88100000002e5fab201000000022c759081000000022c7eb84100000000de966c01000000090170e7a1000000061161786100000007e1bdf22100000004ff0835010000000581e6eb0100000004590fc00100000003dc264c81000000030a4d3841000000037a79d441000000029bd73f01000000022c8c73e100000000dea1688100000002e602b181000000022c7c3ac1000000014de64f0100000000de946e0100000000de9bc101000000000000000,0x452000000000000040000000000000800000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,7],⟨[0,1],[]⟩⟩,[(8221,.height 8),(38829,.vote 1 2),(17012,.vote 3 4),(8920,.vote 6 7),(14717,.vote 7 8),(172,.wait 3 4 3),(2559,.both 5 6),(4095,.nested 6 7),(5474,.nested 7 8)],0x1000000090fe534b1000000082526f831000000082526f831000000076a7507a100000008825b952100000006b5ca4f2100000006b5ca4f2100000005fc0a73d100000006586cce91000000053834e71100000005df0e40f1000000044bd814f1000000049b07d07100000003af3672e10000000311f7073100000001d79519010000000360abfca100000002c368f0e1000000020c0a210100000001890576110000000188f7ba71000000009d2f4201000000045888bda100000003874d6bd100000003e3afc69100000003120f8011000000031bb997f10000000225b2adf10000000274e2697100000001d7a8ace1000000018900e231000000009d369501000000020c0c07910000000189070b9100000000ebd9f4f1000000009d3b82e1000000009d308661000000000000000,0xbc8000000a90000100000008000000000000000180000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,9],⟨[0,1],[]⟩⟩,[(6497,.height 8),(36062,.vote 1 2),(2878,.vote 5 6),(19653,.vote 6 7),(33581,.vote 7 8),(261,.both 5 6),(418,.nested 6 7),(651,.both 7 8)],0x1000000080d336c61000000075351f961000000075351f96100000006936ee8710000000822c9c5a100000006ac49f7c100000006ac49f7c100000005f19691e100000005f8907561000000055b18e10100000005855c94c100000004d2d283f100000004d8cd46f10000000423f2928100000002e2aa160100000002b29155a1000000025654bb1100000001a17ee581000000021e3087a100000001715ed2210000000171502c2100000001513fabe10000000094208071000000006ee05e71000000006ee05e71000000005cccce8100000000605d6001000000003673aa610000000030338ee1000000002820cd81000000001011fde1000000003027666100000000100f93210000000010084021000000000000000,0xff0fe00001c06f78800004824004c000000187000000000000002600000000061c00000000000000001c07ce80000c06200318000033800000c038000000000301c000000000000001c137af6c000064181800c7000000071f00000000701f00000000000000000701f74000081000640032000303000000030c00000000001c07dd0000180c800cc0031800030180000000060700000000000000000002,14⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,11],⟨[0,1],[2]⟩⟩,[(25898,.vote 6 7),(26865,.vote 7 8),(5455,.both 5 6),(8727,.nested 6 7),(13584,.both 7 8),(19471,.late 2 9)],0x100000013ca211511000000119d0f381100000010412935c10000000f67cb5bb1000000104d1a0ad10000000fc0ff99a10000000e5c92b9010000000d82d5a6d10000000e147b6b110000000bee309f910000000b65d3421100000009d22de0710000000a4f051af1000000088b11d4e1000000071ea14871000000046306380100000007cfdc63c1000000063c1ccfe100000004abab5e21000000038f3e8011000000038f5563710000000189fcb40100000008d40e6fa1000000075ae2d6d1000000068b3c2991000000046f396a7100000003ed1bb8e10000000345a98671000000014f0cd00100000003459c2191000000014f0218e1000000014f146861000000000000000,0xb900000000400000000000000004000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,11],⟨[0,1,2],[3]⟩⟩,[(27128,.vote 6 7),(30968,.vote 7 8),(4632,.both 5 6),(7411,.nested 6 7),(11535,.both 7 8),(18325,.late 3 9)],0x100000010f54eaa110000000fae9a00d10000000ee21114410000000fb59bef010000000f2dcf84610000000de39e4b210000000d13031db10000000d8eb252f10000000b882935e10000000b47a13f9100000009bd9f62a10000000a27a3472100000008749c5961000000070bde84a1000000048691c3210000000775a09d7100000005e51db65100000004aab8a8610000000385f071d10000000385f505b100000001b50a2a61000000077f21c5b1000000063eda7431000000058e85a19100000003c3fbce5100000003557dda4100000002c7451ab1000000011c7d6e6100000002c74c0da1000000011c82fd81000000011c86a701000000000000000,0x16900000000000800000000000000c000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,11],⟨[0,1,2,3],[]⟩⟩,[(3007,.height 8),(74505,.vote 1 2),(6610,.vote 2 3),(5248,.vote 6 7),(6102,.vote 7 8),(889,.both 5 6),(1423,.nested 6 7),(2215,.both 7 8)],0x100000002adf112210000000257d883e100000003127258c10000000266627ec1000000025d11b161000000020d90be6100000002255074a100000001d060f37100000001b5660a6100000001785ef371000000018cba21f10000000147d26c0100000001112361f100000000a3e718210000000132471c0100000000f5d6dcb100000000b231bb6100000000889b342100000000888d78810000000036a25d61000000017087da9100000001330748e1000000011128aca100000000b926aca100000000a3eb53e100000000888d78810000000036a25d61000000008892c3310000000036a6992100000000369b9ca1000000000000000,0x40070109c0c2e2e307c6e2e20dc5cb05cb883c60c1ff06001000000000003001c0e379388372200000021986719c4e3078c8001100000c3780b540005d4000818980b598000ba800102002d660201750000002e8c0080203e000000000000,15⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,13],⟨[0,1],[]⟩⟩,[(5931,.height 8),(35152,.vote 1 2),(3477,.vote 5 6),(23734,.vote 6 7),(30738,.vote 7 8),(190,.both 5 6),(304,.nested 6 7),(474,.both 7 8)],0x10000000776ab779100000006ccfb869100000006cd411df1000000061c7f99110000000789dc2f4100000006367c4d4100000006387aa381000000058e31cfc1000000059344a3c1000000051b8e52e10000000517de6681000000047386e8a10000000477e030a100000003d1d97e0100000002a33999010000000280364ac1000000021a99ffe1000000017499b40100000001f1c0cf4100000001519665c100000001519665c1000000013a3edc410000000050c03821000000004396d28100000000462d05010000000027aae5c100000000231ce941000000001d3d6cc1000000000bb892410000000023034e41000000000babc4c1000000000babc4c1000000000000000,0x67ef9b002004806002700015e00000000e000000000ae00000000000000019baed80000902c0015c00005f000000af00000000000000578000000000000060fef9b021002604c006f80001acd0000006b34000000000000000031baed80000a09000980004c0002f00000000ae00000000060dd76c00004824002f00005700005700000000005f0000000000000000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,15],⟨[0,1],[2]⟩⟩,[(27877,.vote 6 7),(27116,.vote 7 8),(5027,.both 5 6),(8043,.nested 6 7),(12519,.both 7 8),(19418,.late 2 9)],0x1000000140580045100000011d9f256510000001086c3b1210000000fae056c5100000010820714710000000fcb931c210000000ea11824610000000dc4eaf8410000000e4b265f810000000c25d559910000000bd25c02010000000a3430f1910000000aa73f4a1100000008dc8f784100000007627cac4100000004b399ac2100000007e1018f21000000063d781f7100000004e18a1d9100000003b13cda7100000003b1416e5100000001bf6a476100000006c741dac10000000607e15fc100000004163cf7c1000000039e50a2210000000303f2f9d10000000134c51d610000000303f496510000000134c667610000000134ca10e1000000000000000,0x2e400000000800000000000000010000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,15],⟨[0,1,2],[]⟩⟩,[(5012,.height 8),(41584,.vote 1 2),(3326,.vote 5 6),(21442,.vote 6 7),(28248,.vote 7 8),(76,.both 5 6),(122,.nested 6 7),(190,.both 7 8)],0x100000005d8da6f9100000005d8da6f910000000542f735b10000000679fd2a81000000055b333281000000055b33328100000004cc5d68a100000004ce66a621000000046eacc2010000000465ab8a6100000003d869c90100000003da289001000000034c39be41000000023c20a4c1000000022e1f524100000001ba10e261000000012c24d74100000001a9b2af21000000011e1c31c1000000011e0d8bc10000000114b754c1000000001b1927e1000000001c21f2c1000000000fe82061000000000e13c001000000000bb2b5510000000004b0a8c1000000000e0ff8810000000004b26e810000000004ab1b81000000000000000,0xcfdf3600400982600270000379d00001300009c0000000015e0000000000000001c1fdf7604200dc09c006bc00000036e74080140033e74000000000000000001c1fbe6c0000d81300001be000001be000000d66800000000000d668000000000002,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,23],⟨[0,1],[]⟩⟩,[(5490,.height 8),(37069,.vote 1 2),(11817,.vote 3 4),(2957,.vote 5 6),(18677,.vote 6 7),(21911,.vote 7 8),(29,.wait 3 4 3),(433,.both 5 6),(692,.nested 6 7),(925,.nested 7 8)],0x100000006ef9c849100000006529e7af100000006529e7af100000005b4ec240100000006c6750221000000058df9e421000000058df9e42100000004f2a56df10000000511afb2910000000495f96ed100000005035e98d100000003e1d99a1100000003fc74b051000000035f4dbea10000000274c7ac610000000224fcc5810000000197478a51000000018a07022100000001478cd451000000013a4ac141000000013a680d410000000105361e0100000000b9e98f31000000009f5f3761000000006a374751000000004fab64a1000000004273e161000000001a908981000000005cefadf1000000004fad9ae10000000027cdef91000000001a8a51a1000000001a98f7a1000000000000000,0xbf7ac1000001e0001bf7ac440548000b4a000000002000000016d6b0400000b5400017ba00000078000000001e000000000005fbed82100100016dd00000cfdf6c4502d20017000000000002dad6000000380003c0001c0000000e000000005db6b04000005ad00016b400000b00000000f00000000000000002,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,31],⟨[0,1],[2]⟩⟩,[(39625,.vote 1 2),(16390,.vote 6 7),(10578,.vote 7 8),(3944,.both 5 6),(6310,.nested 6 7),(9821,.both 7 8),(13333,.late 2 9)],0x10000000d4df48e810000000bd07ebf810000000ae79a23810000000a56bb83b10000000c8d4404610000000a5f4a8941000000099258666100000008ea1fe6c100000009839f5291000000080b0ed6810000000788d6be01000000065b53348100000006dee4fea100000005ad6f1fa100000004bb3e63f100000002d6baed61000000054e1d270100000004422528310000000315fb2a51000000025d9f90e1000000025da8b8a100000000f243312100000004bb23aa9100000002d6a58c41000000025d96692100000000f2348b21000000025da04ec100000000f23c760100000000f243c901000000000000000,0x3200000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,31],⟨[0,1,2],[3]⟩⟩,[(46889,.vote 1 2),(14445,.vote 6 7),(9281,.vote 7 8),(3469,.both 5 6),(5550,.nested 6 7),(8639,.both 7 8),(11728,.late 3 9)],0x10000000a646e5731000000099792bde10000000918247d610000000b0a7a17a1000000091fab95a1000000086b6537a100000007d76c9d31000000085e7040210000000713347f5100000006a0af57e10000000597762091000000060b3019f100000004fe7e7e0100000004296f8b51000000027f42df2100000004aa8a675100000003bed98a7100000002b6d520610000000214aea9a10000000214b7d16100000000d5164a610000000429667b01000000027f3b9ee10000000214b7d16100000000d5164a610000000214aec11100000000d50f0a2100000000d5165d21000000000000000,0x640000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,31],⟨[0,1,2,3],[]⟩⟩,[(3758,.height 8),(78470,.vote 1 2),(2780,.vote 2 3),(5370,.vote 6 7),(3965,.vote 7 8),(1111,.both 5 6),(1778,.nested 6 7),(2768,.both 7 8)],0x1000000035485a8a100000002ea0c2d3100000003c37d25a100000002ec7451a100000002ec7451a1000000028345fd5100000002ae8751d10000000244628131000000021fc2067100000001cac1f63100000001efd563310000000199b8a661000000015564493100000000ccde7201000000017ebc3a01000000013335f5a100000000deabbbc100000000aab411f100000000aaaaea3100000000444a260100000001555efc3100000000ccda346100000000aaaaea3100000000444a260100000000aaa59d31000000004445e86100000000443e9561000000000000000,0x6000009000194019001d402ca00ba30259400bda0101e0000,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,39],⟨[0,1],[2]⟩⟩,[(41533,.vote 1 2),(10419,.vote 3 4),(15324,.vote 6 7),(6698,.vote 7 8),(311,.successor 5),(4040,.nested 6 7),(8468,.both 7 8),(13207,.late 2 9)],0x10000000e4ea042c10000000cd4c54dc10000000b7904afc10000000bafdfdd010000000c440701610000000a1b536901000000095051176100000008aa5e49010000000907c65d8100000007565189410000000aa571c9610000000819f4788100000008775c8d0100000006c5e4ce8100000003f367e0c10000000362f5518100000004e4317fc100000003c339eb0100000003c33ec6c100000002d26fcfa100000001b174d4410000000120fc7081000000060b0be6c1000000042680eec10000000483e903410000000362ef7d010000000120fc708100000001b171ea010000000120f69c01000000000000000,0x146000152c000000200400000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,39],⟨[0,1,2],[3]⟩⟩,[(46183,.vote 1 2),(11885,.vote 3 4),(13100,.vote 6 7),(5854,.vote 7 8),(275,.successor 5),(3567,.nested 6 7),(7476,.both 7 8),(11660,.late 3 9)],0x10000000b878223410000000a210c92410000000a51843a410000000ad4475ac100000008ec515b4100000008391692c100000007a697204100000007f90efb41000000067a5c80c100000009610a2f210000000726edd8c1000000077965b3c100000005fab6fd01000000037cf78bc100000002fd598f81000000045193c88100000003527218c100000003526a9a01000000027dcf77c1000000017eb44f4100000000ff1dda810000000555cd140100000003aa055c0100000003fc7d370100000002fd5d6d8100000000ff1dda81000000017eb294c100000000ff21b881000000000000000,0x28c00002a3000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,39],⟨[0,1,2,3],[]⟩⟩,[(2201,.height 7),(1223,.height 8),(80016,.vote 1 2),(6060,.vote 2 3),(454,.vote 5 6),(6298,.vote 6 7),(2769,.vote 7 8),(978,.nested 6 7)],0x1000000030f088b0100000002ae3ce141000000036ea9be8100000002aabd7e8100000002aabd7e810000000248c75e810000000256c4e98100000001edd00401000000026447c64100000001fed24381000000020ccfce8100000001a3dae90100000000f4eea30100000000d1f11e010000000135ae908100000000f637018100000000e9375e8100000000aeea71410000000068f88f010000000045fb0a01000000014c5b9e410000000109e3a0810000000117e12b8100000000d1e9cb010000000045fb0a010000000068ed92810000000045f3b701000000000000000,0x34c0000031000055300293001ab27000b549c000b6b538002dac9c000db5ace002a40f00000,14⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,47],⟨[0,1],[2]⟩⟩,[(55996,.vote 1 2),(15129,.vote 6 7),(5039,.vote 7 8),(285,.successor 5),(3700,.nested 6 7),(7755,.both 7 8),(12095,.late 2 9)],0x10000000c0945ea110000000aaf3b7d1100000009d654885100000009673135310000000b3ba9e52100000009417f93c10000000887950b2100000007ef9c8dc1000000084527dba100000006b83060b100000008ba196ff1000000076b49b66100000007a03784610000000633dd9761000000039e416ad10000000319eebda10000000485e9b4510000000372260141000000037da3e3e100000002959c6bd1000000018cf77af10000000108a4e9e100000003cd0883d10000000319eed9c10000000108a4e9e10000000108a50601000000000000000,0x220000000000004400000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,47],⟨[0,1,2],[3]⟩⟩,[(60719,.vote 1 2),(13563,.vote 6 7),(4512,.vote 7 8),(254,.successor 5),(3292,.nested 6 7),(6900,.both 7 8),(10761,.late 3 9)],0x10000000981985dc100000008c09dac51000000085dc0a2a100000009fe8772a1000000083c30c7010000000796c79ca1000000070f953601000000075bb1d48100000005fa7f404100000007c393b3c10000000699b4b28100000006c8cc5c810000000584a4f68100000003381a17c100000002c24c418100000004062f9cc10000000310d76f01000000031b036061000000024c983ca100000001612b414100000000eb69de810000000361c227c100000002c2675b0100000000eb78848100000000eb765201000000000000000,0x110000008800000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,47],⟨[0,1,2,3],[]⟩⟩,[(2460,.height 7),(1367,.height 8),(80710,.vote 1 2),(4751,.vote 2 3),(822,.vote 5 6),(6413,.vote 6 7),(2384,.vote 7 8),(1093,.nested 6 7)],0x10000000386345b01000000031a0420a100000003f11706c100000003161b74c100000003161b74c100000002a89dabc100000002b8405b410000000242f13a8100000002ac5a65a1000000023af3f0c1000000024a96a04100000001d5477f810000000111c5730100000000eaa93e01000000016630a7c1000000011c3013410000000111b2392100000000c37f4d610000000075549f01000000004e386a0100000001292e7dc100000000ea9e4181000000004e386a01000000004e2d6d81000000000000000,0x1f0000830000354c0041801aa6000d53000b549c001518016a8700007800,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,55],⟨[0,1],[2]⟩⟩,[(44516,.vote 1 2),(10544,.vote 3 4),(13583,.vote 6 7),(4305,.vote 7 8),(323,.successor 5),(4199,.nested 6 7),(8802,.both 7 8),(13728,.late 2 9)],0x10000000ed6e84a610000000d4e256a610000000becdd48c10000000c25dc8bc10000000cbfe1c4c10000000a816080c100000009ae5c04c10000000901db59c10000000962f14f8100000007a065bba10000000b45ddaf410000000846d3614100000008ccee1a41000000070a5b96c1000000041b4e93e10000000385368fc10000000515881a2100000003e92e954100000003e938ec2100000002eeece23100000001c28d68a1000000012c67854100000004b183c7e10000000385250701000000012c67854100000001c280fac1000000012c55fc81000000000000000,0x1200480000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,55],⟨[0,1,2],[3]⟩⟩,[(48573,.vote 1 2),(12126,.vote 3 4),(11526,.vote 6 7),(3652,.vote 7 8),(288,.successor 5),(3745,.nested 6 7),(7849,.both 7 8),(12241,.late 3 9)],0x10000000c1a6d30010000000aa21b15410000000ad4ed8d010000000b5e4422a1000000095dfdaa0100000008a1d49ca10000000808034701000000085e98952100000006ccd8cb110000000a0d379e41000000076142d84100000007d8dadb0100000006471476a100000003a95936f1000000032387ade10000000488a0fd71000000037cc7e501000000037cd900b1000000029da21d210000000191b6a251000000010bd7e4a1000000042f673ad100000003238cc8c1000000010bd7e4a10000000191cb7f41000000010bdcff81000000000000000,0x240024000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,55],⟨[0,1,2,3],[]⟩⟩,[(2187,.height 7),(1215,.height 8),(79681,.vote 1 2),(6230,.vote 2 3),(508,.vote 5 6),(6512,.vote 6 7),(2695,.vote 7 8),(972,.nested 6 7)],0x1000000030edc990100000002aeb03c81000000036de0540100000002ab36580100000002ab3658010000000249e15a010000000257c8ec0100000001ef802501000000026053338100000001fb84510100000002096be30100000001a1231c0100000000f3547b0100000000d0918e01000000013488600100000000f646e00100000000e7be2c0100000000adcea101000000006848c701000000004585da01000000011617680100000000d0918e01000000004585da01000000006848c701000000004585da01000000000000000,0x1a600000210000aa6010801549c01553000b6b53802d527000b6b5380220780000,13⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,63],⟨[0,1],[2]⟩⟩,[(56423,.vote 1 2),(15212,.vote 6 7),(5050,.vote 7 8),(279,.successor 5),(3619,.nested 6 7),(7586,.both 7 8),(11831,.late 2 9)],0x10000000bc60b45610000000a738e7061000000099f637b210000000932af46b10000000afceb2b21000000090dcd2ec10000000857f1812100000007c34bcec10000000816f886810000000692a9e0a100000008814f33310000000721e2a54100000007758f5d0100000006112b66c1000000038a0c94e100000003089463c1000000046c931521000000035ed8c141000000036a0e68d100000002871d653100000001844927a10000000102d73f410000000308a5a9010000000102e5e5410000000102d9de81000000000000000,0x220000000000022000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,63],⟨[0,1,2],[3]⟩⟩,[(61040,.vote 1 2),(13664,.vote 6 7),(4538,.vote 7 8),(248,.successor 5),(3222,.nested 6 7),(6754,.both 7 8),(10534,.late 3 9)],0x1000000094e37486100000008914eb961000000083081181100000009c8873ec1000000080fb08301000000076dc49ac100000006e96799010000000733e6ad4100000005da2d69210000000792bcfa910000000659d44b8100000006a4535fc10000000566fecd410000000326bae0e100000002b38621c100000003f068fa61000000030040cb01000000030a47d53100000002403448510000000159bceda100000000e6820b4100000002b378ab8100000000e6820b4100000000e6749501000000000000000,0x880000088000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,63],⟨[0,1,2,3],[]⟩⟩,[(2373,.height 7),(1318,.height 8),(80992,.vote 1 2),(5392,.vote 2 3),(533,.vote 5 6),(6105,.vote 6 7),(2233,.vote 7 8),(1055,.nested 6 7)],0x1000000034fc4cf0100000002e76d13e100000003b6da944100000002e3a7324100000002e3a73241000000027a0d814100000002892507c10000000217ff93810000000293f854e1000000022698c2410000000235b048c100000001c48ad4810000000107f53e0100000000e23fec010000000155129341000000010ab3c1c100000001080877e100000000bc9855a100000000711ff601000000004b6aa40100000000e24ae881000000004b6aa401000000004b75a081000000000000000,0x6400044000aa602100aa600aa60016a9380554c002d5270001e000,13⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,95],⟨[0,1],[2]⟩⟩,[(44106,.vote 1 2),(9932,.vote 3 4),(4347,.vote 5 6),(18958,.vote 6 7),(9418,.vote 7 8),(2580,.wait 5 6 5),(2629,.both 7 8),(8030,.late 2 9)],0x1000000096854e7710000000882976d7100000007f2967ca10000000798a0713100000009033261b100000007b325f2f10000000737b76db100000006d454f67100000006ea720ab10000000648fdc7a10000000632db037100000004fb01077100000005060f919100000004649b4e8100000004b3f7ea310000000321b2c86100000002d5136e1100000002845dcf1100000001922e3d110000000141789e110000000259f9dfe100000001401ac0210000000193b509e100000000a17d482100000000a179f301000000000000000,0x1004000000008000000000000000000801000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,95],⟨[0,1,2],[3]⟩⟩,[(51099,.vote 1 2),(11126,.vote 3 4),(2797,.vote 5 6),(15047,.vote 6 7),(7333,.vote 7 8),(123,.wait 3 4 3),(1830,.both 5 6),(666,.wait 5 6 5),(2462,.wait 7 8 7),(7517,.late 3 9)],0x100000007d8659901000000075197ca2100000006fd99e6c10000000842c5be61000000070f3b0841000000069baf326100000006415273e10000000679392f6100000005df1cc44100000005aeed53e1000000048ef684a100000004aae9e2610000000410cdf0c100000004545a9cb100000002dc97008100000002ac07dca1000000025ef717c10000000177cfdc21000000012abf90c1000000022a2dac9100000001213fda0100000001813afbb1000000009a174c81000000009a17e341000000000000000,0x8200000040000004000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,95],⟨[0,1,2,3],[]⟩⟩,[(849,.height 7),(1639,.height 8),(75142,.vote 1 2),(9418,.vote 2 3),(765,.vote 4 5),(7811,.vote 6 7),(3586,.vote 7 8),(791,.both 5 6)],0x1000000029c7abb0100000002544b9ba100000002eac4d0a1000000025c6780a1000000025c6780a10000000216e2aa510000000200ffa35100000001ca032a7100000001b004b7b1000000017f7784b1000000017f7784b100000001509423610000000163ebd13100000000ec261a0100000000da73741100000000c3e5740100000000795706b10000000062bde86100000000b1f72d31000000005dc8ca01000000007975d83100000000309486010000000030968d61000000000000000,0x40020001000000000000000000000000000000000040000000200000001fc000000000,12⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,127],⟨[0,1],[2]⟩⟩,[(44669,.vote 1 2),(8997,.vote 3 4),(3626,.vote 5 6),(21458,.vote 6 7),(11954,.vote 7 8),(1732,.wait 7 8 7),(7563,.late 2 9)],0x100000009cf636a8100000008f7025981000000086f615c31000000081ea1488100000008ed98636100000007b1171a81000000073cd6416100000006d8b6098100000006e38e7b01000000063a665181000000074640378100000005957e1581000000059ec9e48100000004c1c2ec0100000003ae8880010000000307b4fb0100000003a9df37010000000336ea8101000000029b4e140100000001f47a8f0100000001f47a8f01000000014da70a01000000006c66e701000000000000000,0x4800000000000000000000000004000000000000000004800000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,127],⟨[0,1,2],[3]⟩⟩,[(49603,.vote 1 2),(9719,.vote 3 4),(3312,.vote 5 6),(19350,.vote 6 7),(8844,.vote 7 8),(2416,.wait 7 8 7),(6756,.late 3 9)],0x100000007d7677a01000000075e3f584100000007161d0e0100000007d2a2948100000006b7e6fe0100000006500dbc8100000005f69c92010000000605bd7c01000000056d5826010000000654d2a20100000004d23dca0100000004df356e0100000004176f300100000003040dd0010000000287e2b40100000002cb995c01000000026cd78c0100000001f0ac70010000000174815401000000017481540100000000f85638010000000097364401000000000000000,0x90000000000000000009000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,127],⟨[0,1,2,3],[]⟩⟩,[(1295,.height 7),(1295,.height 8),(77803,.vote 1 2),(9817,.vote 2 3),(7223,.vote 6 7),(2567,.vote 7 8)],0x10000000275daad01000000022bc0f30100000002bff46701000000022bc0f301000000022bc0f30100000001e1a7390100000001e1a7390100000001978d7f010000000206b4160100000001bc9a5c0100000001bc9a5c01000000017280a20100000001035a0b0100000000de4d2e0100000000b940510100000000943374010000000094337401000000006f269701000000006f269701000000004a19ba01000000004a19ba01000000000000000,0xc0000000008000040040000800200008010000200000080000007f00000000,12⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,151],⟨[0,1],[]⟩⟩,[(30834,.height 8),(23726,.vote 6 7),(1623,.successor 4),(16229,.gap 5 7),(12983,.nested 6 7),(14606,.successor 7)],0x10000001d1bec90e100000019a9c19ae100000019a9c19ae1000000166605d9e10000001a7ab34a410000001708885441000000170888544100000013c4cc9341000000181f287441000000137f31aaa10000000f24d183e10000000c83983d410000000fc757a7c10000000c552e86810000000c1754c9010000000570dc440100000013f35ae9010000001052bb3fc10000000c1752f44100000009117cd7a10000000911816b8100000003a092d8010000000c1768ed4100000009118f27210000000570ecbec100000003a09dd48100000003a0a17e01000000000000000,0xc0000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,159],⟨[0,1],[]⟩⟩,[(28887,.height 8),(19504,.vote 6 7),(2184,.successor 4),(10906,.wait 5 6 5),(4117,.gap 5 7),(21562,.nested 6 7),(12840,.successor 7)],0x10000001c26738f0100000018ebfcda0100000018ebfcda01000000160d46c9c10000001995028141000000165a8bcc41000000165a8bcc41000000137bd5bc01000000179d66e9c1000000131e03ba210000000ee0d816410000000c4f6708810000000f689eff810000000c10dff4010000000bf4b3a941000000056161dd0100000015125cbe310000001023d84ec10000000c8db559c100000008f781894100000008f77810e10000000396377a0100000008f76ee92100000003963027010000000396289381000000000000000,0x8000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,183],⟨[0,1],[]⟩⟩,[(33995,.height 8),(36866,.vote 6 7),(19426,.nested 6 7),(9713,.successor 7)],0x100000023d243e4010000002005a913010000002005a913010000001c7e874ac10000001f7ab701810000001bae1c30810000001bae1c308100000017e1815f810000001b232dc88100000015b5bcc30100000019c7d09cc1000000152acab181000000186c771a8100000012ff0615010000000adadab8010000000824240a010000001784e9c2810000001217778481000000121779f5810000000d919a8dc10000000824240a01000000056d6d5c0100000008242f0681000000056d74af01000000000000000,0x8c00000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,191],⟨[0,1],[]⟩⟩,[(33429,.height 8),(37917,.vote 6 7),(19102,.nested 6 7),(9551,.successor 7)],0x1000000233999dc010000001f7d308d010000001f7d308d010000001c0517a5410000001ef48fbe810000001b38266f810000001b38266f81000000177bbd20810000001aaf81f7810000001559363d010000001959eff34100000014d0956e8100000018045a458100000012ae0e8b010000000aac9ec8010000000801771601000000177bb4568100000011ca52fb8100000012ae090cc10000000d57bd5241000000080177160100000005564f64010000000556481101000000000000000,0x8c00000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,223],⟨[0,1],[]⟩⟩,[(22646,.height 8),(34613,.vote 6 7),(5828,.successor 4),(13599,.wait 5 6 5),(15542,.nested 6 7),(7771,.successor 7)],0x1000000168ded0561000000140604c361000000140604c361000000124958b98100000014e455a041000000125c6d5e41000000125c6d5e41000000109fc15461000000109fc9dfe10000000e21697c910000000ba30fc54100000009f97a2f8100000009f9818281000000084fea18010000000b1525446100000004fcbb43010000000ffe9c97f10000000c9a3d6be1000000089a92a481000000064a3dae01000000084fdb315100000003532782010000000353217241000000000000000,0x2000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,255],⟨[0,1],[]⟩⟩,[(24989,.height 8),(75011,.vote 6 7)],0x10000001bed6906010000001922781f010000001922781f0100000016578738010000001922781f0100000016578738010000001657873801000000138c965101000000138c96510100000010c1a56a01000000138c96510100000010c1a56a0100000010c1a56a010000000df6b483010000000b2bc39c010000000860d2b5010000000df6b483010000000b2bc39c010000000b2bc39c010000000860d2b5010000000860d2b5010000000595e1ce01000000000000000,0x400000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,2],⟨[0,1],[]⟩⟩,[(10543,.height 8),(3044,.vote 5 6),(23696,.vote 6 7),(54574,.vote 7 8),(1718,.both 5 6),(2749,.nested 6 7),(3675,.nested 7 8)],0x10000000c9558dd110000000b4d6c7fd10000000b11af080100000009fd1b54910000000b2bba19a10000000a25848d0100000009f0f24c8100000008e13509a100000008e13509a100000007f1d6288100000007ede57d2100000006d72021e100000006d72021e100000005d7a1324100000004b820cbc1000000037b89a481000000037702eed1000000025c143a81000000025c0ce7810000000188fd780100000003db42fc010000000357d55ac100000002d804936100000003058ebb810000000285bdf4210000000285bdf42100000002794a97c100000001c9ef9d210000000177a8fde10000000177a8fde1000000013ca8ca410000000107dc075100000000698eb481000000013c9e7a4100000000698b6141000000006987b7c1000000000000000,0x3c17de20000020000010800084000004000042000000000000000100000000004300000000000000000000000400000000000000000000000040000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,3],⟨[0,1],[]⟩⟩,[(6357,.height 8),(41416,.vote 1 2),(1573,.vote 5 6),(14564,.vote 6 7),(30827,.vote 7 8),(1111,.both 5 6),(1778,.nested 6 7),(2376,.nested 7 8)],0x10000000766d93c9100000006c1f7c391000000069b58119100000005f671106100000007797ef1a1000000060dbed3a100000005ebc1a7a10000000549364451000000054936445100000004b5f374b100000004b72f3f31000000041019cf31000000041019cf31000000037812126100000002d8878c21000000020bcbcc01000000021cbb4921000000016c573ec1000000016c4898c100000000e3cb6e0100000002294266e100000001d69f8e9100000001f412ade100000001a16fd59100000001a16fd5910000000198ab73b1000000012801873100000000f2d1ce3100000000f2d1ce3100000000ccafc86100000000aa9066b1000000004434f00100000000ccca6621000000004445e86100000000443e9561000000000000000,0x1c5e71000000000000043000000000000000010000000001c5ee8000000000100010c00010e0000000004380000000000f1beb880000404200218000c380000062e00000000000000e2f340000000000000400010000000002000000000e2f740000000000200008000218000000004300000000000000000002,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,5],⟨[0,1],[]⟩⟩,[(10899,.height 8),(47518,.vote 1 2),(6957,.vote 6 7),(16062,.vote 7 8),(2486,.both 1 2),(3393,.both 5 6),(5429,.nested 6 7),(7257,.nested 7 8)],0x10000000a8e6b940100000009a2f336e10000000b5c36cde1000000093e1b19010000000afbddd96100000008774f5fe100000009fb9f556100000007fe52abb100000007fe52abb100000006eb7b87b100000006c9ca0a1100000005bf227d5100000005bf227d5100000004e2724a21000000041207aee10000000271347d8100000003a9dfad21000000020909a8e1000000020905150100000000d0659c010000000732a234e1000000059451db010000000651d6176100000004bcbc3bb100000004bcbc3bb1000000041217e5b10000000388339a1100000002e5bedb5100000002e5bedb510000000271417621000000020909a8e100000000d0694581000000020910b7f100000000d06eeb2100000000d06b41a1000000000000000,0x220000000002000000000000062000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,7],⟨[0,1],[]⟩⟩,[(6962,.height 8),(41767,.vote 1 2),(1722,.vote 5 6),(15327,.vote 6 7),(28537,.vote 7 8),(1200,.both 5 6),(1919,.nested 6 7),(2566,.nested 7 8)],0x1000000080609a111000000073eda6b11000000073eda6b110000000689f3e411000000080cf3c281000000067e955681000000067e95568100000005cc469c0100000005cc469c01000000052ace0021000000052de1e7410000000476ad44c10000000476ad44c100000003cfb86c81000000031df1ed010000000240cf9301000000024eaa53c1000000018ed22501000000018ef6c40100000000fb8a880100000001fc4ca24100000001c2dd43c100000001c2dd43c100000001ba2d4401000000013fb7c74100000001064868c100000001064868c100000000dd18d48100000000b84cc9410000000049ba830100000000dcfdbb010000000049a3ce810000000049b61e01000000000000000,0x38f9a000000000000260000000000000000001c5da000000000800900004c0000000023000000001e37bd0000202800c300018e0000c5c0000000001c5da00000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,9],⟨[0,1],[]⟩⟩,[(5733,.height 8),(22093,.vote 1 2),(45500,.vote 2 3),(747,.vote 4 5),(7748,.vote 6 7),(12220,.vote 7 8),(2038,.nested 6 7),(2649,.nested 7 8),(1273,.slope 5 6)],0x10000000656de682100000005b2d8a9210000000521c560e10000000474466681000000061194fae100000004a3a48f6100000004a3a48f6100000003ecac59a100000003c6c76c21000000034447d46100000003d3322221000000037003d041000000034a1ee2c100000002ec0b0601000000026f4aaee100000001a9caaf810000000137be84c10000000137be84c10000000137a30d8100000000b077c8010000000247022ee10000000189898b610000000189898b61000000012acd39a100000000daa49861000000010660944100000000daa3ae0100000000b61f3ae10000000048db1f81000000002481b4010000000048ed6f010000000048d77601000000000000000,0x63ea101840100630000071f50810003100038b2000100080051c000000000000062c80000040002200000000000e3ea1020003180001c7c80000840101800000c600000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,11],⟨[0,1],[]⟩⟩,[(4280,.height 8),(21467,.vote 1 2),(41669,.vote 2 3),(67,.vote 4 5),(10604,.vote 6 7),(21344,.vote 7 8),(195,.nested 6 7),(253,.nested 7 8),(122,.slope 5 6)],0x10000000533a6198100000004b9327181000000043ff3a00100000003c532c26100000004bea036c100000003c9b8e6c100000003c61a6341000000034d75fd010000000349d7798100000002d298218100000003b3befc61000000033f7fc501000000033be1418100000002c81f778100000001e8bbf78100000001d3caa38100000000f7d9b50100000000f45c270100000000f4637a0100000000e66d420100000000258875a1000000001c7c2ce10000000014d4f2610000000019015e010000000014d7b1810000000011660a610000000006f01f81000000000379e4810000000006f772810000000006fb1c01000000000000000,0x3dff1f9d06806c140340005a0f7ffb2f3403bc0380101effbfcfe74140340003841effef2f68186038400fb7ffffffcfdd000000e01ee30000e1003df8c0084220fbfc5e00000181c1000180600318000000c20000003dfff17ba080280007107bffc380c301903dfffe2f000001c03b100000e1001df8c00842103effdff3fbd06806c00041c20f6ffffffe5ed00e01c01c2003eddfff2df7d0501a007be20f5fffffff97a83181f87c0f7fff8e042000fb77ff97ee801c0380701c00f7fffc5ee8201000e01d18000c0386000000000,37⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,13],⟨[0,1],[2]⟩⟩,[(22180,.vote 1 2),(12225,.vote 6 7),(21962,.vote 7 8),(5488,.both 5 6),(8780,.nested 6 7),(11737,.nested 7 8),(17628,.late 2 9)],0x1000000120e2e9f410000001015d74b410000000ef8d21f210000000e019eea51000000116855d3410000000e869e61c10000000e1f8d58c10000000cedc47f810000000c29e29fc10000000b313edb410000000a28d935a1000000094b71d3c100000008a38ba64100000007e681bd010000000695790ae100000003f3457f8100000005ecdcf401000000034aab4a81000000034abd9a01000000015115f2010000000832aa97c100000007a96cb7810000000695720c4100000004afa504c100000003f33fe701000000034ac22de10000000151199b81000000034ab2078100000001510cb00100000001511b5601000000000000000,0x20000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,13],⟨[0,1,2],[]⟩⟩,[(6326,.height 8),(43871,.vote 1 2),(2705,.vote 5 6),(16809,.vote 6 7),(28304,.vote 7 8),(419,.both 5 6),(670,.nested 6 7),(896,.nested 7 8)],0x1000000070a8efc21000000070c4e6d91000000064e2a41f100000007d5a4bd21000000066baab92100000006787bf92100000005bdf7e69100000005af03c69100000005343df2f1000000053a73c5f1000000049b108cf1000000048e3f4cf100000003f15421e100000002d46046a1000000028729d40100000001b74f1f61000000016a1fffc1000000016a2ea5c10000000136b5040100000000bc99ee61000000009d705dd1000000009a6730a1000000005b96fef1000000004d3515e100000000405bc4110000000019bfcc01000000004d27cca10000000019b57de10000000019bcd0e1000000000000000,0x1c3e680000809001200318000000000000980000000387ee80000d06200187000018700001c2ed001080408000e17680084080400000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,15],⟨[0,1],[2]⟩⟩,[(9391,.vote 1 2),(13917,.vote 6 7),(24362,.vote 7 8),(6581,.both 5 6),(10530,.nested 6 7),(14076,.nested 7 8),(21141,.late 2 9)],0x100000015a750c861000000134a77796100000011d93029c100000010cc2f3a8100000013c55667c1000000116bad54e10000001026b642010000000f8158b2f10000000e966d89f10000000d6c3997110000000c2f38c7110000000b25ad0a910000000a5c5130910000000979963f2100000007e54aa02100000004bcc9a201000000071b2c67e100000003f2abc0e100000003f2a29921000000019443360100000009304bdaf100000007e54e5a11000000059ec1cd9100000004bccc9d2100000003f2a29921000000019443360100000003f2a65311000000019446312100000001943ede21000000000000000,0x400000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,15],⟨[0,1,2],[3]⟩⟩,[(23918,.vote 1 2),(11638,.vote 6 7),(20418,.vote 7 8),(5537,.both 5 6),(8859,.nested 6 7),(11843,.nested 7 8),(17787,.late 3 9)],0x1000000103b007ed10000000f044f1fa10000000e21fb643100000011908b60810000000ea82c81a10000000d96c39e810000000d0ba28ab10000000c45fbc9710000000b4b176d710000000a405e75f10000000960f48d5100000008b78a30d100000007f8c7bd2100000006a4a4bca100000003fc65ec8100000005fa8192a1000000035246a52100000003524b390100000001541e500100000007bb294ab100000006a4ad557100000004ba8a755100000003fc6ccd21000000035258f4a10000000154294c81000000035246163100000001541a342100000001541ddda1000000000000000,0x800000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,15],⟨[0,1,2,3],[]⟩⟩,[(5082,.height 8),(78656,.vote 1 2),(3245,.vote 6 7),(5520,.vote 7 8),(1582,.both 5 6),(2531,.nested 6 7),(3384,.nested 7 8)],0x100000004a324db010000000409b58a510000000552d8994100000004300d3d4100000004300d3d4100000003ba2f7ca10000000381b57aa1000000033a07160100000002edd152a100000002adfcfda1000000027d9469a1000000024713f94100000001e5e49df1000000012389ca0100000001b53f640100000000f2e71c9100000000f2ebb0710000000061290c0100000002358b4ca100000001e5f76c010000000159ed53a1000000012398d54100000000f2fdfff1000000006137b20100000000f2ec2f01000000006129714100000000612d1ac1000000000000000,0x280000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,23],⟨[0,1],[2]⟩⟩,[(29289,.vote 1 2),(19338,.vote 6 7),(13698,.vote 7 8),(4738,.both 5 6),(7582,.nested 6 7),(10135,.nested 7 8),(15221,.late 2 9)],0x10000000f7ca419a10000000dc92a2aa10000000cbf4b11510000000c17fa2d010000000ea723ae210000000c2a2757010000000b402fd0210000000a80a403a10000000b29c967e100000009a9f26ea100000008c5ba428100000007758f9ae100000008068b156100000006d253394100000005af2ff2b100000003691cd881000000051dc66d4100000002d7aecc5100000002d7935511000000012305f401000000069db197e100000005af5d98a1000000040bf63f610000000369415d4100000002d7a110b1000000012310f08100000002d7b33f6100000001231f7c410000000123098341000000000000000,0x19000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,23],⟨[0,1,2],[3]⟩⟩,[(38549,.vote 1 2),(16794,.vote 6 7),(11937,.vote 7 8),(4115,.both 5 6),(6584,.nested 6 7),(8801,.nested 7 8),(13219,.late 3 9)],0x10000000bf90af2010000000b12241ae10000000a80d48e610000000cb9d3a3c10000000a909f7be100000009c56df1c1000000091f13dd5100000009b1f5cb1100000008649d41f1000000079e65b711000000067a7478b100000006f85ab23100000005ecaec9e100000004efe839f100000002f65b678100000004718186a10000000277f5f7910000000277f5f79100000000fccccc0100000005bec29b1100000004efd077f100000003838de83100000002f64865e10000000277e83bf100000000fcc1cf810000000277ebf13100000000fcc4c6e100000000fcc4c6e1000000000000000,0xc8000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,23],⟨[0,1,2,3],[]⟩⟩,[(4338,.height 8),(79358,.vote 1 2),(5800,.vote 6 7),(4105,.vote 7 8),(1350,.both 5 6),(2160,.nested 6 7),(2888,.nested 7 8)],0x100000003ede2e15100000003726d61e1000000046fd4184100000003779b2c4100000003779b2c4100000002fe557521000000032e88532100000002c1219c61000000028021b7e1000000022050e8e10000000249a114e100000001f1c60dc1000000019ecafb3100000000f8e8b40100000001753aff4100000000cf5e653100000000cf5e65310000000052f83c0100000001e2a76321000000019ebcca6100000001273c42e100000000f8dd59c100000000cf5e65310000000052f83c0100000000cf5034610000000052ece1c10000000052ece1c1000000000000000,0x320000190001940176581181000,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,31],⟨[0,1],[2]⟩⟩,[(45312,.vote 1 2),(14900,.vote 6 7),(7999,.vote 7 8),(3998,.both 5 6),(6397,.nested 6 7),(8551,.nested 7 8),(12843,.late 2 9)],0x10000000cf579b4c10000000b8608c3c10000000aa5b344710000000a0e1909910000000c5d227e610000000a43aa9181000000097e409c6100000008dca1dee100000008dca1dee100000008277a560100000007484f53e1000000064b409ce1000000064b409ce100000005c184bf4100000004cbec331100000002e0c19e81000000045126f4810000000265fb9ed10000000265f70af100000000f597180100000004cbe9820100000002e0bf77410000000265f2771100000000f5936e810000000265f8edc100000000f5989a4100000000f594f0c1000000000000000,0x1a00000000000000200000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,31],⟨[0,1,2],[3]⟩⟩,[(51234,.vote 1 2),(13263,.vote 6 7),(7127,.vote 7 8),(3569,.both 5 6),(5710,.nested 6 7),(7633,.nested 7 8),(11464,.late 3 9)],0x10000000a49462bb100000009810716d100000008f9b3de510000000b09483121000000092986042100000008794e812100000007e90a78f100000007e90a78f10000000747582b1100000006801a0b91000000059e395691000000059e395691000000052349b1a100000004481948e10000000291a6278100000003da76e161000000022404244100000002240d4c0100000000db362a0100000004481a98110000000291a733a1000000022411dfe100000000db39d38100000002240a075100000000db338ca100000000db3adfa1000000000000000,0xd00000001000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,31],⟨[0,1,2,3],[]⟩⟩,[(4233,.height 8),(79861,.vote 1 2),(312,.vote 2 3),(5442,.vote 6 7),(3906,.vote 7 8),(1318,.both 5 6),(2108,.nested 6 7),(2818,.nested 7 8)],0x100000003cc592d91000000035070c82100000004545096c1000000036219c0c1000000036219c0c100000002ebc3daa100000002ebc3daa100000002b00ecf61000000026678fa61000000021312e161000000021312e16100000001e5ae13c10000000194ca36f100000000f2df4b01000000016c3e5f4100000000ca56363100000000ca6885b10000000050f78a010000000194ac6c6100000000f2c775c100000000ca5f5df10000000050f0370100000000ca53e2e10000000050e707c10000000050f5adc1000000000000000,0x30000048000ca00802ea00d401750080e000,11⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,39],⟨[0,1],[2]⟩⟩,[(48182,.vote 1 2),(5847,.vote 5 6),(17357,.vote 6 7),(12321,.vote 7 8),(2376,.nested 6 7),(4980,.both 7 8),(8936,.late 2 9)],0x10000000a409d26510000000940f3ee5100000008a4dd33110000000837ff318100000009d00ad981000000085a14188100000007d0b86981000000075a6ae081000000075a6ae08100000006bf9f5fe100000006dc9026c100000005d26e0c8100000005d26e0c8100000004e3c36a8100000002ea543ac100000002989045810000000306e15c410000000209910ea1000000015e04b64100000000f74efc8100000002ff5434c10000000270d998c10000000270d998c100000001fdd6750100000000a9f24c8100000000a9f1dc01000000000000000,0x120000000000000000004800000000000003b300000000240000900000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,39],⟨[0,1,2],[3]⟩⟩,[(54536,.vote 1 2),(5174,.vote 5 6),(14982,.vote 6 7),(9799,.vote 7 8),(2371,.nested 6 7),(4970,.both 7 8),(8168,.late 3 9)],0x10000000856230d2100000007c7768d91000000076476483100000008d791d8c10000000781bef7c100000007043168c100000006980ebfc100000006980ebfc10000000609929551000000062d5f81a100000005393bc98100000005393bc981000000046080ffc1000000027d8c0c61000000024167b2c100000002c4e7d26100000001d2d9c371000000011cf00e2100000000cbe4b44100000002fdccb0a1000000026f9b52a1000000026f9b52a100000001fcd2e30100000000a99e4a4100000000a9964e81000000000000000,0x120000000000003b3000000002400024000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,39],⟨[0,1,2,3],[]⟩⟩,[(2360,.height 7),(1311,.height 8),(83315,.vote 1 2),(6237,.vote 2 3),(3560,.vote 6 7),(2168,.vote 7 8),(1049,.nested 6 7)],0x1000000031b332ac100000002b22bf5c100000003843a5fc100000002b22bf5c100000002b22bf5c1000000024924c0c1000000024924c0c100000001e79e5281000000028ca9e8c10000000223a2b3c10000000223a2b3c100000001c21c458100000001068e5b0100000000e10c4e0100000000fa132a4100000000bb8ed4e10000000070862701000000004b041a0100000001609980c1000000011d1458c1000000011d1458c100000000e10ff781000000004b041a01000000004b07c381000000000000000,0xa0124012404801ac4032c80196661065900659984101e000,13⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,47],⟨[0,1],[2]⟩⟩,[(52566,.vote 1 2),(3519,.vote 5 6),(17237,.vote 6 7),(9803,.vote 7 8),(2227,.nested 6 7),(4669,.both 7 8),(9979,.late 2 9)],0x10000000b631865610000000a4598046100000009974958d10000000921de1b110000000ada4dddc10000000938b10ee1000000089f4d1bc1000000081b30ade10000000817eadbb1000000073d52dc5100000007c4cd9a0100000006b6076ae100000006a2647dc100000005a874cc2100000003a0c9e1b1000000032652ab61000000035fcc3cd1000000025b74a58100000001d194449100000001437a21210000000249dbf6f100000001de0668c1000000009f5e6921000000009f499681000000000000000,0x240000000000048000000000cc00000000004800,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,47],⟨[0,1,2],[3]⟩⟩,[(57843,.vote 1 2),(3571,.vote 5 6),(14958,.vote 6 7),(7728,.vote 7 8),(2262,.nested 6 7),(4742,.both 7 8),(8896,.late 3 9)],0x1000000090c23c8010000000870bfea9100000008074e9d510000000992c18741000000081e774f410000000795b90741000000071ff30f41000000071ca023a10000000661e4806100000006c84ca8f100000005d8bd8d4100000005c4cc078100000004ea6725c100000002fe0e6ea100000002a51fe9410000000302fd5161000000020c48fc71000000016e832ce10000000101a321c1000000025302972100000001e57dc08100000000a1d9a5c100000000a1ca7501000000000000000,0x1200000000660000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,47],⟨[0,1,2,3],[]⟩⟩,[(2610,.height 7),(1450,.height 8),(84610,.vote 1 2),(5763,.vote 2 3),(2637,.vote 6 7),(1770,.vote 7 8),(1160,.nested 6 7)],0x1000000036f7a7c0100000002fb52280100000003e3a2d00100000002fb52280100000002fb522801000000028729d401000000028729d401000000021b4d860100000002d1d60a01000000025dadb601000000025dadb60100000001f1d16801000000012264d20100000000f8e8b401000000011490c80100000000cf6c9601000000007c745a010000000052f83c01000000013b48e40100000000f8e8b4010000000052f83c010000000052f83c01000000000000000,0x1a100250200628114035908400e00,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,55],⟨[0,1],[2]⟩⟩,[(52385,.vote 1 2),(3256,.vote 5 6),(17766,.vote 6 7),(10571,.vote 7 8),(2006,.nested 6 7),(4205,.both 7 8),(9811,.late 2 9)],0x10000000b45d57d310000000a2d2394310000000981c425b1000000090f7906610000000abc4858910000000921b362b1000000088ae4869100000008090179b1000000080bf408e1000000073060e61100000007bbac31c1000000069e8e720100000006b03dcd2100000005a5e4fca100000003ba4cccb100000003347043610000000350b5c811000000025a6dd12100000001ea0263910000000152767f21000000020f9f103100000001ae817f41000000008f834521000000008f7af501000000000000000,0x1200000000000120000000000c6000000000009000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,55],⟨[0,1,2],[3]⟩⟩,[(57678,.vote 1 2),(3313,.vote 5 6),(15452,.vote 6 7),(8499,.vote 7 8),(2044,.nested 6 7),(4284,.both 7 8),(8730,.late 3 9)],0x100000008f3f4b041000000085b771e5100000007f521d3e1000000097503df810000000807ac134100000007817b0381000000070de7a5410000000710e86181000000065559b22100000006bf3d8d6100000005c0f8050100000005d2fc6e8100000004e7d6ad81000000031734804100000002b307a48100000002f41b87c1000000020b45a76100000001869ca2c100000001106b5d81000000021984a74100000001b6949501000000009230e981000000009232c201000000000000000,0x24000000003180000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,55],⟨[0,1,2,3],[]⟩⟩,[(2381,.height 7),(1323,.height 8),(83159,.vote 1 2),(6229,.vote 2 3),(3738,.vote 6 7),(2111,.vote 7 8),(1058,.nested 6 7)],0x1000000032263608100000002b86a7881000000038c5c488100000002b86a788100000002b86a7881000000024e719081000000024e71908100000001ec09ea0100000002929087810000000228979f810000000228979f8100000001c62ff9010000000108f5970100000000e31ba60100000000fc4c9f8100000000bd388d4100000000718dd301000000004bb3e201000000011fa2088100000000e3145301000000004bb3e201000000004bac8f01000000000000000,0xa009009204802b1019480659310ca4032c98080f000,12⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,63],⟨[0,1],[2]⟩⟩,[(52202,.vote 1 2),(3135,.vote 5 6),(18154,.vote 6 7),(10715,.vote 7 8),(1947,.nested 6 7),(4081,.both 7 8),(9766,.late 2 9)],0x10000000b3b781e510000000a240fcc51000000097979974100000009074b11810000000ab3a61831000000091af33c710000000884d5743100000008038aea7100000008038aea710000000729f4eb5100000007b4ea3ec1000000069d81ecc1000000069d81ecc100000005a53084a100000003c11975710000000338320ce1000000034cae1011000000025a2710a100000001f08779d100000001567637a100000001a1cdddc1000000008b459da1000000008b42a281000000000000000,0x9000000000009000000000018c0000000002000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,63],⟨[0,1,2],[3]⟩⟩,[(62474,.vote 1 2),(14175,.vote 6 7),(7703,.vote 7 8),(2024,.nested 6 7),(4242,.both 7 8),(9383,.late 3 9)],0x100000008cebf708100000008267b024100000007c24c4b81000000094af7ede100000007c24c4b81000000073211a3e100000006b5d9268100000006b5d9268100000005c0cba8210000000752e4df01000000064671ba01000000064671ba01000000055a4fd44100000003791a10e10000000300c70bc100000003005b9481000000023af9321100000001c22d05a1000000013802cf4100000001b24766810000000090c16d410000000090c48c01000000000000000,0x440000006300000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,63],⟨[0,1,2,3],[]⟩⟩,[(2525,.height 7),(1403,.height 8),(84125,.vote 1 2),(6125,.vote 2 3),(2799,.vote 6 7),(1902,.vote 7 8),(1122,.nested 6 7)],0x10000000352e9408100000002e287b88100000003c34ac88100000002e287b88100000002e287b881000000027226308100000002722630810000000209cb1a0100000002ba63d781000000024a024f81000000024a024f8100000001e1a739010000000118fb270100000000f0d74601000000010b8edf8100000000c8aa3d4100000000786ba301000000005047c20100000000f0cff301000000005047c2010000000050406f01000000000000000,0x1a1004a08018902280c644400e00,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,2],⟨[0,1],[]⟩⟩,[(21692,.height 9),(14616,.vote 5 6),(32368,.vote 8 9),(7025,.both 5 6),(3254,.successor 6),(6894,.wait 7 8 7),(14151,.nested 8 9)],0x1000000199621a1d100000016c44d6c9100000015f9deea1100000014013efc21000000168b22de1100000014b658cbf100000013ebea497100000011f34a5b8100000011f34a5b8100000010031b64b10000000e400b08010000000c373375c10000000c373375c10000000aacbaec910000000ca43964f1000000086d747b410000000bcc67732100000006bdf04561000000086d80f021000000050e7bf0810000000795bf49310000000436b964210000000436c5d90100000001af7fde010000000f79226dd10000000d7f0e27910000000b93bfa6210000000c48d975f10000000a5d8af4810000000a5d8af48100000009451becb100000007820b90010000000650f3ecc10000000650f3ecc1000000059e3b52910000000795b9caf10000000436b4d04100000005e627ea210000000287309a610000000436c1452100000001af7c34810000000436bf922100000001af7ad88100000001af84cfa1000000000000000,0x2000000100000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,3],⟨[0,1],[]⟩⟩,[(20837,.height 9),(15010,.vote 5 6),(33645,.vote 8 9),(6780,.both 5 6),(3390,.successor 6),(6780,.both 7 8),(13559,.nested 8 9)],0x100000017d715cb8100000015e3ea51c10000001521f3c741000000133d0a2e4100000015b37058a100000013f0c28181000000132ecbf7010000001149e25e010000001149e25e010000000f742b45c10000000db64264410000000bc31a94010000000bc31a94010000000a4d739f410000000c335b3f81000000082235d6610000000b630a70810000000681b91901000000082235d66100000004e14c82010000000752157a810000000411265ce10000000411265ce100000001a07354010000000cf17003c10000000b1ac98a410000000bce81dd8100000009f7db640100000009f7db640100000008f25df5c10000000734751441000000061186ee01000000061186ee01000000056c19a3410000000752014381000000041115846100000005b176ca81000000027098c701000000041115846100000001a065da0100000004112c67c100000001a078298100000001a0782981000000000000000,0x3000000080000020000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,5],⟨[0,1],[]⟩⟩,[(19234,.height 9),(14663,.vote 5 6),(37942,.vote 8 9),(6258,.both 5 6),(3129,.successor 6),(6258,.both 7 8),(12516,.nested 8 9)],0x100000015a81a74e10000001381d06ee10000001434db64e100000011c234c281000000140818a76100000011b50be3e1000000126816d9e10000000ff57037810000000ff57037810000000e43daf2e10000000ca84403410000000adb7f78410000000adb7f784100000009829225810000000b430b15a1000000078207a9210000000a82d7866100000006019fffe1000000078207a921000000048138114100000006c1d349c100000003c103d49100000003c103d49100000001806834010000000bf29e46e10000000a402bbe810000000ae60dd5e100000009339b4d8100000009339b4d8100000008423a22e100000006a6a33341000000059a12c241000000059a12c241000000050159898100000006c1d279a100000003c103272100000005416ad06100000002409b7de100000003c1032721000000018067a94100000003c1032721000000018067a941000000018067a941000000000000000,0x6000002040000000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,7],⟨[0,1],[]⟩⟩,[(14910,.height 9),(15506,.vote 1 2),(12417,.vote 5 6),(35338,.vote 8 9),(4851,.both 5 6),(2426,.successor 6),(4851,.both 7 8),(9702,.nested 8 9)],0x100000010c9c166d10000000f1f2d4cd10000000f1f2d4cd10000000dc43187c1000000110f264b510000000db9fe17510000000db9fe17510000000c5f0252410000000c5f0252410000000b0ef45dd100000009cfd8a9e1000000086aa97461000000086aa97461000000075f49adc100000008badf387100000005d1eb9f710000000825fb469100000004a7fdfdd100000005d1eb9f71000000037df53fe1000000053cf0f0a100000002e8fa639100000002e8fa6391000000012a01100100000007f22c37c10000000721fd8a410000000721fd8a410000000666f01dd10000000527d469e10000000457a5bc610000000457a5bc6100000003e1467dc1000000053cdc087100000002e8e8f7710000000412f78e9100000001befb55d100000002e8e8f7710000000129f31fe100000002e8f21f310000000129fa72e10000000129fa72e1000000000000000,0x3000000810000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,9],⟨[0,1],[]⟩⟩,[(10186,.height 9),(49750,.vote 1 2),(6183,.vote 5 6),(18967,.vote 8 9),(3314,.both 5 6),(1657,.successor 6),(3314,.both 7 8),(6629,.nested 8 9)],0x10000000ad21db3c100000009aeb135c100000009aeb135c100000008923cbe610000000c651f902100000009bf7274a100000009bf7274a1000000087393ed8100000007b5ebae81000000078df64161000000063d73b52100000005bff6c4c1000000056122a541000000050948f54100000005f6c152e100000003f9d68d81000000059106e821000000032e4a282100000003f9d68d810000000262b444c10000000393ffa8c100000001fcdfd51100000001fcdfd51100000000cb887e01000000079fec9c2100000005c5c7fea100000005c5c7fea100000004dfadb681000000045fd4496100000002f7990bc100000002a6af7b41000000039427d8e100000001fd01528100000002c8a92f21000000013174ed2100000001fd01528100000000cba348c100000001fcea6f2100000000cb90f94100000000cb90f941000000000000000,0x60000800400000000000000000000000000000000000000004000000100000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,11],⟨[0,1],[]⟩⟩,[(7912,.height 9),(48544,.vote 1 2),(7346,.vote 5 6),(1160,.vote 7 8),(26037,.vote 8 9),(2000,.both 5 6),(1000,.successor 6),(2000,.both 7 8),(4001,.nested 8 9)],0x10000000906d04c610000000824731461000000082473146100000007464a8561000000099fe9b80100000007db2f480100000007a1f32e8100000006e068ac41000000068ed6b70100000006230f2981000000057926c36100000004faef0e8100000004c1b2f501000000045a31c3c100000004fa179a410000000394799d6100000004bd6c98c100000002e7dbdb410000000362b17961000000023a80958100000002c03da50100000001b14d4b0100000001b14d4b0100000000dfca0a01000000037c3d160100000002f15b7f4100000002a3e7018100000001df01bb8100000001ae2975c1000000025ab97c41000000016500846100000001ae2975c100000000b862c2410000000133386061000000007aec81810000000133217d01000000007ada3201000000007ada3201000000000000000,0x1f000060703003800000000000000000000000000000000000000000000001c00204081800000000000000000000000000000000000000000000000000000000001780000060701c00f0204081000008000000000000000000000000001800000000000000000030000000200000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,13],⟨[0,1],[]⟩⟩,[(9789,.height 9),(53850,.vote 1 2),(5924,.vote 5 6),(16104,.vote 8 9),(3185,.both 5 6),(1593,.successor 6),(3185,.both 7 8),(6370,.nested 8 9)],0x10000000a662839b1000000094e1772b1000000094e1772b1000000083cb940810000000b332f687100000009030dda71000000095e2d7d71000000081f3f79c100000007690033c10000000742a313f100000005ff3288e10000000586991f21000000052b797c2100000004d710ce4100000005bb41ffd100000003d22974510000000559850a31000000030e91d5f100000003d2297451000000024ae320a1000000037061d1e100000001e9194e0100000001e9194e0100000000c3a30201000000058bfe737100000004aee1f0c10000000434170bf100000002d9de9821000000028c27c841000000037058f9d100000001e911ef5100000002acca833100000001257a50f100000001e911ef5100000000c39d1ca100000001e91b171100000000c3a46fa100000000c3a46fa1000000000000000,0xc00020010000000000000020000000000000000000000000c0081020600000010000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,15],⟨[0,1],[]⟩⟩,[(8476,.height 9),(50062,.vote 1 2),(7393,.vote 5 6),(1032,.vote 7 8),(23389,.vote 8 9),(2144,.both 5 6),(1072,.successor 6),(2144,.both 7 8),(4288,.nested 8 9)],0x100000009a53e4a0100000008b2be360100000008b2be360100000007c4c050010000000a1207a001000000082d077801000000082d077801000000075db5220100000007004194010000000692e4fa0100000005d6bbcc01000000054f94300100000005123d100100000004a36f9801000000054bd89a0100000003cca18e010000000513adee01000000031ca50e0100000003a057aa010000000262f9ec0100000002f28d500100000001d02bd50100000001d02bd50100000000efa3a801000000032754ae0100000002d4565a01000000020143e60100000001ccf12201000000027ceda2010000000175886a0100000001ccf1220100000000c58bea0100000001493e86010000000083b29c0100000001493e86010000000083b29c010000000083b29c01000000000000000,0xb8006060607000000000000000000000000000000000c00204081800000000000000000000000000000000000000000000002e001818181c00204081000000000000000000000030000000000000000c0000000800000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,23],⟨[0,1],[]⟩⟩,[(7169,.height 9),(45321,.vote 1 2),(8930,.vote 5 6),(2760,.vote 7 8),(31431,.vote 8 9),(975,.both 5 6),(488,.successor 6),(975,.both 7 8),(1950,.nested 8 9)],0x100000008eea19d010000000821864a010000000821864a0100000007548bfd0100000008f3c1358100000007598a8f8100000007598a8f81000000068e7c1bb100000006af07683100000005f3fd441100000005dfe6d7210000000527b759e100000005439c76e1000000049683a8c100000004c8566b8100000003f6b8863100000004e6e090d100000003446f1b110000000344ccf28100000002912109610000000238240fb100000001a26a22c100000001a26a22c1000000012aa23201000000016f2d87310000000149747c1100000000e97096f100000000d1a8e1d1000000012b618a6100000000b39d432100000000d1a8e1d10000000059d99e110000000095b0c531000000003bdca5610000000095b9ecf1000000003be3f861000000003be3f861000000000000000,0xde0001800701e007801e0000000040010000001000000000c00000000000020000000001800000000000000000de0002001c0e007003c00000004001000000600000000060000000000b00002040800000000000000b00002040800000000000000ff0000c003c07801e00f84381c0e03800002b0000b00000000170000000000005c00010200000003780080060606060002001000080020000000001bc00080070381c00e00000200080000100000001000000006000000000000000c000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,31],⟨[0,1],[]⟩⟩,[(6938,.height 9),(43464,.vote 1 2),(10016,.vote 5 6),(3979,.vote 7 8),(34211,.vote 8 9),(309,.both 5 6),(155,.successor 6),(309,.both 7 8),(619,.nested 8 9)],0x100000009149d1ea1000000084e1db0a1000000084e1db0a10000000786e7a4f100000009183fae01000000078b40d201000000078b40d20100000006c567bc1100000006c567bc11000000060ef84a31000000065f22b4a100000005a17a75a100000005a17a75a100000004edfb940100000004a4a35ae1000000046234a97100000005342b9fb100000003a48866f1000000031f1e290100000002e62cfea100000001befd3991000000018f899641000000018f8996410000000169937a010000000068aa62310000000042a774b1000000005f02bde100000000390723610000000042a774b1000000001c97b5f1000000002f815ef10000000013060aa1000000002f73a3510000000012fb0e210000000012fb0e21000000000000000,0x7fee4c0838500f01e203c483c2181818180b0000b8000000002e000020000377c0001030000100000b0000200000002fc0010303030000000000000efdde81030a01c07801e007890204080b40002ec00000001bfc0004080000000dff000040800008006effc0080181818180100080040020001bbff80100303030300200100080020007fb7b321038580780f101e243e1870381c00f000005bfc00001bfb00008100000001fac80100303010008006f5a400801818080040077efc801820381c0e0070002c002c00000b0000b000000000000000efdf981030a01c0e03c00f0420b80017c000000037c00000000df0000000037e0010204080000000df80040810200000000,17⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,39],⟨[0,1],[2]⟩⟩,[(45684,.vote 1 2),(24426,.vote 5 6),(17475,.vote 8 9),(4139,.late 2 8),(4139,.late 2 9),(4139,.late 2 10)],0x10000000d49d196e10000000be690c3e10000000b0dac31b10000000a8600eac10000000c83c6b2a10000000a7c22ac0100000009bd450ca10000000918e1d9010000000918e1d90100000007a1e4888100000008a276e801000000073f361501000000073f36150100000005dbf542010000000516985b0100000004a02d6a01000000058d034c0100000003b3578801000000033cec970100000002c681a6010000000315739c01000000025016b501000000016340d30100000000ecd5e20100000004ef1f60010000000402497e010000000402497e010000000315739c01000000025016b501000000016340d30100000000ecd5e20100000000ecd5e201000000000000000,0x40020810000000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,39],⟨[0,1,2],[3]⟩⟩,[(51757,.vote 1 2),(21592,.vote 5 6),(15574,.vote 8 9),(3692,.late 3 8),(3692,.late 3 9),(3692,.late 3 10)],0x10000000a9d8b957100000009dc13816100000009630f1b010000000b29c71281000000095a41b00100000008b000fa81000000081d5ea401000000081d5ea40100000006cee0c20100000007b3bda0010000000676da94010000000676da94010000000539f788010000000489eb2c0100000004204a280100000004f38c3001000000034d08200100000002e3671c010000000279c6180100000002c03170010000000210251401000000013ce30c0100000000d34208010000000466b580010000000393737801000000039373780100000002c03170010000000210251401000000013ce30c0100000000d342080100000000d3420801000000000000000,0x200104080000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,39],⟨[0,1,2,3],[]⟩⟩,[(1376,.height 7),(1376,.height 8),(1376,.height 9),(83129,.vote 1 2),(7017,.vote 5 6),(5726,.vote 8 9)],0x100000003f4d2aba1000000037f9d580100000004688a4001000000037c558001000000037c55800100000003063b200100000003063b2001000000028991100100000002dedd00010000000268c2a0010000000268c2a00100000001f2a8400100000001b10b60010000000189ad400100000001d8698001000000013af10001000000011392e00100000000ec34c001000000010673800100000000c4d6a00100000000761a6001000000004ebc400100000001a3ec000100000001552fc00100000001552fc001000000010673800100000000c4d6a00100000000761a6001000000004ebc4001000000004ebc4001000000000000000,0x80080040000200000080400801d0c060e005210320207801e00000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,47],⟨[0,1],[2]⟩⟩,[(49912,.vote 1 2),(23894,.vote 5 6),(13411,.vote 8 9),(4261,.late 2 8),(4261,.late 2 9),(4261,.late 2 10)],0x10000000dae16fa810000000c405d7d810000000b61144ae10000000ad56949410000000ce235b3610000000acb4094010000000a06c2b961000000095d871701000000095d87170100000007db7c2f8100000008e39e98010000000775e51b010000000775e51b0100000006082b9e01000000053cfd750100000004c314f60100000005b6e5f40100000003cf43f80100000003555b790100000002db72fa01000000032cb8a40100000002618a7b01000000016db97d0100000000f3d0fe01000000042089a201000000032cb8a40100000002618a7b01000000016db97d0100000000f3d0fe0100000000f3d0fe01000000000000000,0x10100000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,47],⟨[0,1,2],[3]⟩⟩,[(55499,.vote 1 2),(21152,.vote 5 6),(11935,.vote 8 9),(3805,.late 3 8),(3805,.late 3 9),(3805,.late 3 10)],0x10000000af0b86b510000000a295472f100000009ac9bd7410000000b813eac6100000009a389740100000008f412c261000000085cf37f01000000085cf37f01000000070438c38100000007f016d80100000006a980e30100000006a980e3010000000562eaee0100000004ad7b2d0100000004409e8601000000051a57d4010000000366e5380100000002fa089101000000028d2bea0100000002d5bf040100000002204f4301000000014695f50100000000d9b94e0100000003af78520100000002d5bf040100000002204f4301000000014695f50100000000d9b94e0100000000d9b94e01000000000000000,0x4040000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,47],⟨[0,1,2,3],[]⟩⟩,[(1432,.height 7),(1432,.height 8),(1432,.height 9),(84180,.vote 1 2),(6778,.vote 5 6),(4746,.vote 8 9)],0x1000000041e0adf4100000003a4106601000000049678100100000003a0a6600100000003a0a660010000000325bd88010000000325bd880100000002a400a40100000002fcc540010000000281dc68010000000281dc68010000000206f3900100000001c2ab18010000000199b2d00100000001eba360010000000147c24001000000011ec9f80100000000f5d1b001000000011121e00100000000ccd96801000000007ae8d8010000000051f090010000000163127001000000011121e00100000000ccd96801000000007ae8d8010000000051f090010000000051f09001000000000000000,0x4000040000000000000400342081800e00800408000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,55],⟨[0,1],[2]⟩⟩,[(49946,.vote 1 2),(23799,.vote 5 6),(13361,.vote 8 9),(4298,.late 2 8),(4298,.late 2 9),(4298,.late 2 10)],0x10000000dcc7ff5110000000c5b997b110000000b7a5fedd10000000aed7e72810000000cfed976c10000000ae33f28010000000a1d0c82c1000000097258ae01000000097258ae0100000007ecf39f0100000008f761300100000007867ab60100000007867ab6010000000615943c010000000548a26a0100000004cdaaec0100000005c399e80100000003d7bbf001000000035cc4720100000002e1ccf4010000000333c748010000000266d576010000000170e67a0100000000f5eefc010000000429b644010000000333c748010000000266d576010000000170e67a0100000000f5eefc0100000000f5eefc01000000000000000,0x202000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,55],⟨[0,1,2],[3]⟩⟩,[(55727,.vote 1 2),(20954,.vote 5 6),(11858,.vote 8 9),(3820,.late 3 8),(3820,.late 3 9),(3820,.late 3 10)],0x10000000afbc2e6e10000000a3395b50100000009b65f3b010000000b8cdb028100000009ad43b00100000008fd1bea8100000008656424010000000865642401000000070b4d820100000007f819a00100000006b03a140100000006b03a140100000005685a880100000004b233ac010000000444e92801000000051f7e3001000000036a54200100000002fd099c01000000028fbf180100000002d89b700100000002227494010000000147df8c0100000000da95080100000003b330780100000002d89b700100000002227494010000000147df8c0100000000da95080100000000da950801000000000000000,0x404000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,55],⟨[0,1,2,3],[]⟩⟩,[(1397,.height 7),(1397,.height 8),(1397,.height 9),(84926,.vote 1 2),(6639,.vote 5 6),(4245,.vote 8 9)],0x1000000040447bf01000000038d487d410000000479c36e010000000389f3d4010000000389f3d40100000003120c070100000003120c070100000002937ae78100000002ea14180100000002722c4b0100000002722c4b0100000001fa447e0100000001b7a74501000000018faf560100000001df9f3401000000013fbf78010000000117c7890100000000efcf9a01000000010a74e40100000000c7d7ab010000000077e7cd01000000004fefde01000000015a64c201000000010a74e40100000000c7d7ab010000000077e7cd01000000004fefde01000000004fefde01000000000000000,0x404000000000000001000000000000080000,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,63],⟨[0,1],[2]⟩⟩,[(49003,.vote 1 2),(24251,.vote 5 6),(13444,.vote 8 9),(4434,.late 2 8),(4434,.late 2 9),(4434,.late 2 10)],0x10000000e3c4703a10000000cbfb441a10000000bd75a44b10000000b460394810000000d681ea5c10000000b3b7148010000000a6ef921c100000009bede860100000009bede8601000000082d272b01000000094002f00100000007c3702e0100000007c3702e010000000646dd6c0100000005736f720100000004f493dc0100000005f24b080100000003f6dcb0010000000378011a0100000002f9258401000000034db7e801000000027a49ee01000000017c92c20100000000fdb72c01000000034db7e801000000027a49ee01000000017c92c20100000000fdb72c0100000000fdb72c01000000000000000,0x202000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,63],⟨[0,1,2],[3]⟩⟩,[(54944,.vote 1 2),(21341,.vote 5 6),(11905,.vote 8 9),(3937,.late 3 8),(3937,.late 3 9),(3937,.late 3 10)],0x10000000b51e177510000000a8392b8310000000a028678410000000be76b3be100000009f923840100000009439689e100000008a7392b0100000008a7392b01000000074288e981000000083695b80100000006e4ab5f0100000006e4ab5f010000000592c1060100000004d705f1010000000466627e010000000547a9640100000003851b9801000000031478250100000002a3d4b20100000002eeec54010000000233313f010000000151ea590100000000e146e60100000002eeec54010000000233313f010000000151ea590100000000e146e60100000000e146e601000000000000000,0x40400000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,63],⟨[0,1,2,3],[]⟩⟩,[(1429,.height 7),(1429,.height 8),(1429,.height 9),(84794,.vote 1 2),(6761,.vote 5 6),(4156,.vote 8 9)],0x1000000041bd5935100000003a21c85410000000494022e01000000039eb45401000000039eb4540100000003240d670100000003240d670100000002a296178100000002fb2b18010000000280842b010000000280842b010000000205dd3e0100000001c1b965010000000198d7160100000001ea9bb4010000000147127801000000011e30290100000000f54dda0100000001108f640100000000cc6b8b01000000007aa6ed010000000051c49e0100000001108f640100000000cc6b8b01000000007aa6ed010000000051c49e010000000051c49e01000000000000000,0x80000000000000608004020000008000400100000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,95],⟨[0,1],[2]⟩⟩,[(17314,.vote 5 6),(17428,.vote 8 9),(12890,.wait 5 6 5),(1611,.successor 6),(11279,.nested 8 9),(14099,.late 2 8),(25379,.late 2 10)],0x1000000265cb6ed3100000021f33d6b310000001f41a953010000001d85dbac210000001f635e4cf10000001df06e18c10000001b9199da8100000019a98c2b8100000019a98c2b8100000015e16530a10000001557251041000000125e74bc41000000125e74bc410000000f93dbb941000000171884b5010000000f4ea75aa10000000f93dcecc100000009464c6f410000000f4ea8db0100000009182bf6810000000e2e79374100000007e0f31c8100000007e0f49ce10000000326cef8010000000e2e5dc00100000007e0dc392100000007e0ddb9810000000326bca88100000007e0e24d610000000326c052010000000326c18581000000000000000,0x80000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,95],⟨[0,1,2],[3]⟩⟩,[(13339,.vote 5 6),(16598,.vote 8 9),(10616,.both 5 6),(2563,.successor 6),(10616,.both 7 8),(16985,.nested 8 9),(29284,.late 3 10)],0x10000001a3f4dc5c1000000183fc9c12100000016eb7af921000000186d810ee1000000175a5974c10000001598373341000000142ad9f241000000142ad9f24100000011d8b09d410000001076bbe6410000000e60a362410000000e60a362410000000cc084aa4100000012d9aa5dc10000000c864342610000000cc084aa4100000007a8600a410000000c864342610000000778e8f8810000000bc3ee9c01000000069ed17641000000069ed1764100000002bfc122010000000b7662e2c1000000065e325be1000000065e325be1000000028c0ea681000000065e401781000000028c19a301000000028c19a301000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,95],⟨[0,1,2,3],[]⟩⟩,[(1801,.height 7),(3242,.height 9),(87841,.vote 1 2),(1234,.vote 5 6),(248,.vote 7 8),(2339,.vote 8 9),(1647,.wait 5 6 5),(206,.successor 6),(1441,.nested 8 9)],0x1000000045635f28100000003c56df9f100000004f39c800100000003d30c6e0100000003d30c6e0100000003472fe72100000003472fe72100000002cb86d71100000002b9cf86c10000000258a67ac10000000258a67ac100000001fd6238c100000002fdee3da100000001ff3264e100000001fd696101000000012f468cc100000001f496bb31000000012963978100000001cfc8ff610000000101a297010000000101ab895100000000670dd60100000001da7319a1000000010c4bc6e10000000101b01d310000000067117f810000000101ab895100000000670dd601000000006714fe41000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,127],⟨[0,1],[2]⟩⟩,[(39119,.vote 1 2),(27943,.vote 5 6),(1777,.vote 7 8),(8331,.vote 8 9),(5604,.both 7 8),(11208,.late 2 9),(6016,.late 2 10)],0x100000012a61ff84100000010b957a0410000000f8c7bcc210000000ecfef8ed100000011945dc9410000000ec38e8c410000000dbacd19410000000cd6c634410000000cd6c634410000000add04a4610000000c6947a4810000000a7c7f4c810000000a7c7f4c81000000089b7fc1c100000007b18e52c100000007056fd2c100000007e246e941000000054960114100000004b4d3f2810000000408b57281000000047b73abc1000000035c968f2100000002045b800100000001583d000100000003a8d752c100000001583b728100000001583b7281000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,127],⟨[0,1,2],[3]⟩⟩,[(47972,.vote 1 2),(23737,.vote 5 6),(1592,.vote 7 8),(7120,.vote 8 9),(4806,.both 7 8),(9613,.late 3 9),(5160,.late 3 10)],0x10000000e58277bb10000000d561bafe10000000cb46400f10000000f140300810000000ca9c641610000000bc6b1a2810000000b031d92610000000b031d92610000000951549b110000000aa71a3541000000090071864100000009007186410000000763e40e21000000069c3367e10000000608926fe100000006c32797e10000000488d69de100000004096a4fc10000000375c957c100000003d82072a100000002e216f23100000001bae2e801000000012741f00100000003266d97e100000001274577c1000000012736d1c1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,127],⟨[0,1,2,3],[]⟩⟩,[(1544,.height 7),(1544,.height 8),(1544,.height 9),(86152,.vote 1 2),(6250,.vote 5 6),(932,.vote 7 8),(2033,.vote 8 9)],0x100000004707b468100000003ecf6820100000004f253b00100000003e948200100000003e94820010000000364c258010000000364c2580100000002d8dfcc0100000003533fec0100000002ceba240100000002ceba2401000000024a345c01000000020de9ca0100000001e1bd32010000000212172001000000016164c001000000013538280100000001090b900100000001267ea00100000000dcdef801000000008485c80100000000585930010000000104de3a0100000000585930010000000058593001000000000000000,0x80000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,159],⟨[0,1],[]⟩⟩,[(17,.height 8),(6631,.height 9),(45349,.vote 1 2),(14497,.vote 5 6),(30953,.vote 6 7),(2545,.vote 8 9),(8,.both 5 6)],0x100000008e81194010000000829de2c010000000829de2c01000000076baf128100000008e84c2c01000000076be55c01000000076be55c0100000006adb6428100000006adb6428100000005efca5e0100000005ef3fa581000000053146d581000000053146d581000000047352540100000003035db0010000000301e449010000000258fba9010000000257739c010000000249f339010000000248b8b881000000023a5f2f81000000023924af01000000017c696401000000017b6dca010000000002133601000000000108f6010000000001d487c10000000000f9060100000000007dcd01000000000000000,0x3358c30340dac210200020000000000000000000000000000000000092108181a0000000000000000000000000000000000000000000000000000000cd386181a06d3a1081800080000000000000000000090000080000000000000000012a084204000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,191],⟨[0,1],[2]⟩⟩,[(32388,.vote 5 6),(34886,.vote 6 7),(16363,.late 2 9),(16363,.late 2 10)],0x1000000266722050100000022bed5a3010000002073f3c9b10000001f16894101000000204a083a310000001f168941010000001d1f7e86c10000001b6e3cdf010000001b6e3cdf0100000017c5f07d0100000017c5f07d01000000141da41b01000000141da41b01000000107557b9010000000ea13188010000000c30fe9c01000000107557b9010000000c30fe9c010000000c30fe9c010000000924bef501000000075098c401000000057c729301000000057c72930100000003a84c6201000000057c72930100000003a84c6201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,191],⟨[0,1,2],[3]⟩⟩,[(36042,.vote 5 6),(34601,.vote 6 7),(14678,.late 3 9),(14678,.late 3 10)],0x10000001f2ae0c6010000001d1c6e43610000001be2ff02010000001cf6d3cc610000001be2ff02010000001a1fc16d81000000189b1d3e01000000189b1d3e0100000015533b7a0100000015533b7a01000000120b59b601000000120b59b6010000000ec377f2010000000d1f8710010000000aef9b38010000000ec377f2010000000aef9b38010000000aef9b38010000000833b46a01000000068fc3880100000004ebd2a60100000004ebd2a6010000000347e1c40100000004ebd2a6010000000347e1c401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,191],⟨[0,1,2,3],[]⟩⟩,[(1330,.height 8),(4245,.height 9),(70378,.vote 1 2),(8676,.vote 5 6),(13913,.vote 6 7),(1458,.slope 8 9)],0x100000005eb39f301000000054bb96e01000000068aba7801000000054bb96e01000000054bb96e0100000004ac38e90100000004ac38e901000000040cb86401000000040cb86401000000036d37df01000000036d37df0100000002cdb75a01000000024cf85e0100000001ad77d90100000001fd3bc501000000015dbb400100000001ad77d901000000010df75401000000013ef2640100000000ef35cb0100000000ef35cb01000000009f79320100000000ef4bc401000000009f87d801000000000000000,0x220006000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,223],⟨[0,1],[2]⟩⟩,[(6932,.vote 5 6),(14970,.vote 6 7),(24501,.wait 5 6 5),(26799,.late 2 9),(26799,.late 2 10)],0x10000003433123e610000002e359ec4610000002afdbf7f210000002879ebc3c10000002cecc25cd10000002af525f96100000027bd46b421000000253972f8c1000000253972f8c100000021f8fa2dc10000001bfb83dd0100000018bb0b120100000018bb0b1201000000157a92470100000020f1feab7100000013f780ec010000001bfb86b3c10000000f7d1ecd010000001af48be7210000000ef9a0b10100000013f7852e2100000008fc2d37010000000ef9a43d7100000005fd737a010000000ef9a43d7100000005fd737a0100000005fd7650c1000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,223],⟨[0,1,2],[3]⟩⟩,[(8331,.vote 5 6),(28378,.vote 6 7),(19855,.wait 5 6 5),(21718,.late 3 9),(21718,.late 3 10)],0x10000002572d7702100000022d72c3ba100000020cd694a4100000024684fcb8100000022d02f0921000000203483d4a10000001e2ac0e3410000001e2ac0e3410000001b88187c4100000016ad6a8601000000140ac21f01000000140ac21f01000000116819b8010000001ab2e234d1000000102e61380100000016ad61b8410000000c8d62f40100000015d8293d610000000c22c8ea01000000102e54036100000007481226010000000c22bde8d100000004dab6c4010000000c22bde8d100000004dab6c40100000004daadf641000000000000000,0x200000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,223],⟨[0,1,2,3],[]⟩⟩,[(2640,.height 8),(2640,.height 9),(87227,.vote 1 2),(412,.vote 5 6),(4668,.vote 6 7),(2414,.wait 5 6 5)],0x1000000048d4e9a4100000003fcb92c8100000005696f2441000000043b4f6441000000043b4f644100000003aab9f68100000003aab9f6810000000358bac08100000002c1a48801000000026fa55201000000026fa55201000000021da61c01000000033edf3ea100000001f78a400100000002c1aae0810000000186963c0100000002a7d0f4c10000000179a7b00100000001f793c4c100000000e297d0010000000179af9ea100000000970fe0010000000179af9ea100000000970fe0010000000097163881000000000000000,0x100001000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,255],⟨[0,1],[2]⟩⟩,[(56710,.vote 5 6),(8918,.vote 6 7),(17186,.late 2 9),(17186,.late 2 10)],0x100000028559a7e01000000247e3672010000002215cff8e100000020a6d2660100000021e9c8a72100000020a6d266010000001e967a90810000001ccf6e5a010000001ccf6e5a0100000018f80a4e0100000018f80a4e010000001520a642010000001520a6420100000011494236010000000f5d9030010000000ccdf828010000001520a642010000000d71de2a010000000ccdf82801000000099a7a1e0100000007aec8180100000005c316120100000005c316120100000003d7640c0100000003d7640c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,255],⟨[0,1,2],[3]⟩⟩,[(49886,.vote 5 6),(20063,.vote 6 7),(15025,.late 3 9),(15025,.late 3 10)],0x10000001fe78159010000001dcc9cc0710000001c8bc493010000001da61eb5910000001c8bc493010000001abddc1041000000193007cd01000000193007cd0100000015d44b070100000015d44b070100000012788e410100000012788e41010000000f1cd17b010000000d6ef318010000000b31ca940100000012788e41010000000bc114b5010000000b31ca9401000000086557ef0100000006b7798c0100000005099b290100000005099b2901000000035bbcc601000000035bbcc601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,255],⟨[0,1,2,3],[]⟩⟩,[(2585,.height 8),(2585,.height 9),(80741,.vote 1 2),(7216,.vote 5 6),(6872,.vote 6 7)],0x1000000057d31010100000004e946cb0100000006111b370100000004e946cb0100000004e946cb0100000004555c950100000004555c950100000003c1725f0100000003c1725f01000000032d882901000000032d88290100000002999df301000000024fa8d80100000001ed0cb401000000032d8829010000000205b3bd0100000001ed0cb4010000000171c987010000000127d46c0100000000dddf510100000000dddf51010000000093ea36010000000093ea3601000000000000000,0x20000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,351],⟨[0,1],[]⟩⟩,[(6837,.height 9),(42604,.vote 1 2),(10134,.vote 5 6),(16461,.vote 6 7),(22802,.vote 7 8),(581,.both 5 6),(581,.both 7 8)],0x100000009962a969100000008d28ee79100000008d28ee79100000008102bfda100000009a6c9f591000000081f929791000000081f929791000000075d2fada1000000075d2fada100000006b187fc01000000068683158100000005d386c58100000005d386c5810000000522fbffa100000004350947d100000003b8204b610000000429d7e47100000002befc303100000002853e8d71000000022c05d9210000000227d0a29100000001ce97ee4100000001ce97ee410000000187375e01000000005938b4510000000023b048210000000023b04821000000000000000,0xd8110410000100000000000000000000000005000020000000000000000000000000000000000cb011041a000001000000000000000044000000000000008800000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,383],⟨[0,1],[2]⟩⟩,[(17214,.vote 7 8),(26759,.wait 7 8 7),(56027,.late 2 10)],0x10000003a31144d2100000033ee224c21000000300163d9210000002dab304b210000002fb99f63310000002dab304b210000002a4dfac40100000027683e4a2100000027683e4a21000000216d1c08410000002966a178210000002323af77210000002323af77210000001d288d35410000001ea75797c100000019e32ff9410000001457988801000000101309b5010000001191d417810000000ccdac790100000020c5a4e56100000017d4d84cd100000012c8d603010000000c85e40201000000068ac90841000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,95,383],⟨[0,1,2],[]⟩⟩,[(5552,.height 9),(46100,.vote 1 2),(10464,.vote 5 6),(16368,.vote 6 7),(21513,.vote 7 8),(4,.both 7 8)],0x10000000771f53ac10000000771f53ac100000006d31d2ac10000000810cd4ac100000006d31d2ac100000006d31d2ac10000000634451ac10000000634451ac1000000059573808100000005956d0ac100000004f694fac100000004f694fac10000000457bf120100000003b8d52121000000031a0aa38100000003b8800b41000000027b0a8341000000027b1c642100000001dc51e68100000001dd257041000000013e2ded0100000001dc883001000000013db0200100000000003ee681000000000000000,0x401041000000000000000000000000000000005021041000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,479],⟨[0,1],[2]⟩⟩,[(57188,.vote 5 6),(186,.wait 5 6 5),(42626,.late 2 10)],0x100000034506018c10000002f8cd5f2c10000002c9420f8710000002ac9cb95810000002c5f227e510000002ace9e1ac1000000283f664c01000000260b93bd81000000260b93bd81000000214cb8bce10000002141b7b8010000001c837fe0010000001c837fe00100000017c54808010000001331152081000000130e2898010000001c8b97d981000000130383fc010000000e67b8e3c10000000e4a9e72010000000e67b8e3c10000000e4a9e7201000000099e5ca7010000000987144c01000000000ba42d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,479],⟨[0,1,2],[3]⟩⟩,[(57192,.vote 5 6),(162,.wait 5 6 5),(42645,.late 3 10)],0x10000002f952ec7c10000002c9ba7e4510000002ad188c4810000002c666e16210000002ad5bbfec10000002846396be1000000261215fb81000000261215fb81000000215215176100000021487f8f010000001c890cc6010000001c890cc60100000017c999fd01000000132ec026810000001310553c010000001c9019658100000013071030010000000e659905c10000000e4c3fed010000000e659905c10000000e4c3fed01000000099c71e50100000009882a9e01000000000a23a381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,479],⟨[0,1,2,3],[]⟩⟩,[(6161,.height 9),(90447,.vote 1 2),(448,.vote 5 6),(2943,.wait 5 6 5)],0x1000000057db53b2100000004d556984100000006822ceb210000000521a3e5210000000521a3e5210000000479454241000000047945424100000004131e54d1000000036501d2010000000308f07c010000000308f07c0100000002acdf260100000004879d1c3100000002c1120c0100000003890078410000000218abb201000000039a9bb2610000000210cd8901000000039a9bb2610000000210cd8901000000029ee9e851000000016089060100000000b8321a41000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,511],⟨[0,1],[2]⟩⟩,[(18672,.vote 5 6),(8611,.successor 1),(8611,.wait 5 6 5),(64107,.late 2 10)],0x10000004645507e3100000040118fa63100000040119bcbb100000039ce037c61000000406efae9710000003a3b2cd4e10000003a3b376bc1000000341e87d881000000360b418a810000002ff8ad5d910000002dfb3d800100000027c77ca80100000027c77ca8010000002193bbd00100000026fafe92e10000001ca876c40100000028e8918de10000001abbbd12010000001f4a248791000000157e5913010000001f4a248791000000157e59130100000017994a7c410000000e543b6201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,511],⟨[0,1,2],[3]⟩⟩,[(26628,.vote 5 6),(7768,.successor 1),(7768,.wait 5 6 5),(57836,.late 3 10)],0x10000003a5a114d010000003a5a07608100000034d67506010000003a5a04e56100000034c19c510100000034c19264810000002f3e000a0100000030fa7d1a010000002b476a0c81000000297bd9a40100000023e364a80100000023e364a8010000001e4aefac01000000232ac74b0100000019dace10010000002535697201000000181e5100010000001c3a88288100000013641a8c010000001c3a88288100000013641a8c01000000154a4906010000000ced670801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95,511],⟨[0,1,2,3],[]⟩⟩,[(6321,.height 9),(84511,.vote 1 2),(9169,.vote 5 6)],0x1000000071073de01000000065b9b7b0100000007c54c4101000000065b9b7b01000000065b9b7b0100000005a6c3180100000005a6c3180100000004f1eab50100000004f1eab501000000043d125201000000043d125201000000038839ef01000000038839ef0100000002d3618c01000000043d12520100000002d3618c0100000002d3618c01000000021e89290100000002d3618c01000000021e892901000000021e8929010000000169b0c601000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,2],⟨[0,1],[]⟩⟩,[(25775,.height 9),(49102,.vote 8 9),(6945,.wait 7 8 7),(15661,.nested 8 9),(2517,.slope 7 8)],0x10000001e319058a10000001ae01e75e100000019e07e05710000001791d5d62100000019c00827010000001786a0a2a100000016a698572100000014352ebfe100000014352ebfe100000010e2c30ee100000014697c5b0100000011180a784100000011180a78410000000dd93be1610000000dd93be1610000000a99962e110000000b4daacf01000000090aeeae41000000090aeeae4100000006c8328d8100000005a6c781b10000000242ba4c0100000011b89ba3610000000f8886e6a10000000d587229e10000000d587229e10000000b285d6d210000000b285d6d2100000008f93704e10000000b5e932b01000000092e7e6e41000000092e7e6e4100000007110cfd6100000007110cfd6100000004f2c4701100000004857beb0100000003641cf04100000003641cf0410000000242bdf5810000000242b21bc1000000000000000,0xc00000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,3],⟨[0,1],[]⟩⟩,[(24257,.height 9),(52098,.vote 8 9),(6526,.wait 7 8 7),(14739,.nested 8 9),(2380,.slope 7 8)],0x10000001b96f0ca91000000194a5d21d10000001859c95381000000162dea1ca1000000183b3f9af1000000162361e75100000015508a12d10000001303f66a110000001303f66a110000000fe39fffd100000013351cb8410000001015b13b010000001015b13b010000000d07c92e010000000d07c92e0100000009f8e200c10000000aa317d101000000088279d1c1000000088279d1c10000000661dbd2810000000551921ca100000002209fd4010000000e9e45a5810000000c8f2a12410000000c8f2a12410000000a800e7f010000000a800e7f0100000008717099d10000000ab29d684100000008a381d50100000008a381d50100000006a5e9b20100000006a5e9b20100000004a7526ec100000004413855010000000330ea3fc10000000330ea3fc100000002209c2a810000000220a1dc81000000000000000,0x1800000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,5],⟨[0,1],[]⟩⟩,[(10190,.height 9),(79252,.vote 1 2),(1405,.wait 7 8 7),(9153,.nested 8 9)],0x10000000b137a34c100000009eff06ac10000000a84ba8421000000091f8d35610000000ae4525ff1000000089d3ecbf100000009202e157100000007bb2ca6b100000007bb2ca6b1000000065b32387100000007b8a926710000000653a7b7b10000000653a7b7b100000004f26b895100000004f26b89510000000389a4da31000000052e920d0100000003f1c3254100000003f1c3254100000002b4f43d8100000000b8177bf1000000003b566e010000000954e415f1000000080d61fe31000000080e02de4100000006c6aca68100000006c6aca68100000005845d6f4100000006c4292641000000057cd2ee81000000057cd2ee81000000043941f721000000043941f72100000002ee267f01000000047c8ec301000000035d6b1241000000035d6b1241000000023e4761810000000057ef8ec1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,7],⟨[0,1],[]⟩⟩,[(14834,.height 9),(32504,.vote 1 2),(38226,.vote 8 9),(4248,.wait 7 8 7),(9006,.nested 8 9),(1181,.slope 7 8)],0x10000001099f3a5410000000ef18c2f410000000ef18c2f410000000d9da958110000001066c860410000000d15f974410000000d15f974410000000badfc78c10000000badfc78c100000009c491d3610000000bcdfa288100000009e528380100000009e52838010000000807bcb4810000000807bcb481000000062eee06410000000683761e010000000535f75c810000000535f75c8100000003e8789b010000000341a9e401000000014d7b180100000007aebcd501000000066ca87081000000066ca87081000000053562ff6100000006980dc8810000000555f964010000000555f96401000000041f4b6c81000000041f4b6c8100000002ed3a4a41000000029b04d60100000001f443a08100000001f443a081000000014d826b01000000014d733801000000000000000,0x600000000000000000000000000000000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,9],⟨[0,1],[]⟩⟩,[(7135,.height 9),(37535,.vote 1 2),(35620,.vote 2 3),(12773,.vote 8 9),(2106,.wait 7 8 7),(4330,.nested 8 9),(501,.slope 7 8)],0x10000000884d3a48100000007b8b1578100000007138d1bc10000000638770c510000000862a832a1000000068c72a9a1000000068c72a9a100000005a157e521000000055af4a70100000004b5f17ec10000000563c6ac4100000004c6191281000000048828238100000003e0a526c100000003e0a526c100000002feaf8921000000032292fc0100000002820e748100000002820e748100000001e189ed01000000019139cbe100000000a080de0100000004e7d53bc100000003b22090c100000003b22090c10000000317463b41000000028212be81000000029456098100000001ff228cc100000001ff228cc1000000016d6d5e21000000014110620100000000f0cc498100000000f0cc498100000000a088310100000000a07a2b81000000000000000,0x600000000000000000000000000040000000000000000000000000006000000000000000008000000000000000000080000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,11],⟨[0,1],[]⟩⟩,[(4560,.height 9),(24808,.vote 1 2),(50280,.vote 2 3),(1217,.vote 7 8),(16862,.vote 8 9),(850,.wait 7 8 7),(1424,.nested 8 9)],0x100000005eb7e8461000000056908146100000004ef7be781000000046b6e5bd1000000058a5d75d100000004857095d1000000047111bdd100000003f8cab9d100000003e1a4c4610000000369a693e100000003ec0f80810000000378e032810000000364815a8100000002ee824c4100000002ee824c410000000279dac8e10000000284c2980100000002106e520100000002106e5201000000019c1a0c01000000011dd7af0100000000b371800100000001386a7dc100000001057d61c100000000d4d83b8100000000eae1dbc100000000ba3cb58100000000ba3cb581000000009fa12f81000000006a6e1801000000004fd29201000000004fd292010000000035370c010000000035331781000000000000000,0x1f0080607818083e10e07003801e00000f00040c08018000001f00840e07801c0f0204081018001e00000000000700000000003c0010204081002004008007000004000400000000020000000000004000000000000008000000000000f0000c0e00103810204080801c000000000000070004080810000000000800000008000020000000000000000000f80420703c10181f0870381c0e003000f00040c0c00c004003e01840e07801c0f04081020380000f000810000800700000000003c001818181818018018018007800040c00818000000100300000000000018000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,13],⟨[0,1],[]⟩⟩,[(8608,.height 9),(54103,.vote 1 2),(814,.vote 7 8),(30855,.vote 8 9),(2101,.wait 7 8 7),(3519,.nested 8 9)],0x100000009fa431c910000000903fc3c91000000090b15a101000000080916da310000000a060522b100000008197762b1000000084bce5931000000073c5bfdf1000000070327b741000000062b0779c100000007117e25610000000640f87e41000000060ea187c10000000537298c610000000537298c610000000443a3aa1100000004708a9701000000039d346ac1000000039d346ac100000002c9de3e8100000002105d5c71000000012331e6010000000303fdef610000000286248721000000020dee88410000000244674de100000001cc314f0100000001cc314f01000000016ba6eb110000000106f4e50100000000c537abc100000000c537abc100000000837a728100000000837f30c1000000000000000,0x3c000000000000000000000000000000000000000000000000e000000000000000000000000000000020000000000000000008000000000000000001e0000040020200400000600000000030000000000700000000000000000000e000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,15],⟨[0,1],[]⟩⟩,[(7105,.height 9),(49425,.vote 1 2),(2700,.vote 7 8),(38851,.vote 8 9),(717,.wait 7 8 7),(1201,.nested 8 9)],0x100000008c1d87a6100000007f691e76100000007f691e761000000072a7ab1c100000008c3eb8cc1000000072d5e66c1000000072d5e66c1000000066aaeec81000000065728fa1100000005917320610000000668a7162100000005aa432841000000059914f6c100000004d85212e100000004d85212e10000000430a23351000000044f3d3301000000038fe2fe41000000038fe2fe4100000002d088c98100000001ab9495810000000151d4600100000000dc871ca100000000b380374100000000c61717e1000000009d103281000000009d1032810000000086a02dc10000000059c013010000000043500e410000000043500e41000000002ce00981000000002ce01ac1000000000000000,0x7e006181c0e01c00e000000070000070000000000600000000003800000000100000000060000000000000e00000000000000000000f80186070381c00e00000700000700000000007000000000000e000000000001e0108102040810030000800060000003c0210204081020030000c000300000fc00e1c0e07003801e00000007800000f00000000003c02408102004007c02102040c00c0001f00c30303030380038000380000000e0000380000000003f0030c0e070381c000e00000e00000000e0000000000e0000000000f0000000000000000000780000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,23],⟨[0,1],[2]⟩⟩,[(9046,.wait 7 8 7),(43220,.nested 8 9),(47734,.late 2 10)],0x1000000329137a7d10000002d3b8965d100000029f9bf4c91000000280b64ed2100000029424431510000002781c10b2100000024a404f4e1000000222c12c92100000024fd628c210000001e92f0622100000021e85df3210000001bf81e99a10000001e6262f7a100000017efd93be100000017efd93be1000000114cc215a10000001722514801000000119a4fb901000000119a4fb9010000000c124e2a01000000040693c92100000001024b0c0100000020a73e53810000001abdf1af810000001a8d644501000000149c000f41000000149c000f410000000e7a0e6f01000000141b7024010000000f14941b010000000f14941b010000000a0db8120100000002362b2e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,23],⟨[0,1,2],[3]⟩⟩,[(9050,.wait 7 8 7),(43220,.nested 8 9),(47730,.late 3 10)],0x10000002d3aca2f5100000029f911f901000000280ac2e2a1000000294198fcf100000027811f75e100000024a3731d21000000222b8e7fe100000024fcde42e10000001e928d0ee100000021e7d7d4e10000001bf7b5c7610000001e61fa256100000017ef90752100000017ef907521000000114c93db6100000017212c5001000000119965590100000011996559010000000c119e620100000004069aa7e1000000010210740100000020a785be810000001abe3cc4810000001a8da9db01000000149c4864c1000000149c4864c10000000e7a540501000000141afaf4010000000f143c37010000000f143c37010000000a0d7d7a0100000002366b4581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,23],⟨[0,1,2,3],[]⟩⟩,[(5430,.height 9),(81912,.vote 1 2),(7396,.vote 8 9),(1787,.wait 7 8 7),(3290,.nested 8 9),(186,.slope 7 8)],0x1000000055d186c7100000004c58cfe5100000005eec0ea7100000004b80be67100000004b80be671000000041cb1647100000004522cb011000000039f0983110000000424ce1901000000037daf814100000003acbfd84100000002fea8db6100000002fea8db610000000256f6ba51000000026433a20100000001e9c3a38100000001e9c3a381000000016f53a50100000001322c8111000000007a73a801000000025a9ee72100000001e9c1be4100000002002b0c41000000018f4de361000000018f4de3610000000124d5965100000000f4d8aa0100000000b7a27f8100000000b7a27f81000000007a6c5501000000007a7cbf41000000000000000,0x4000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,31],⟨[0,1],[2]⟩⟩,[(9113,.wait 7 8 7),(43282,.nested 8 9),(47605,.late 2 10)],0x100000031e057de010000002c8e5a6f01000000294ed12dc1000000272d2e1221000000292426ff910000002764da2531000000248919ae510000002212dcb6310000002212dcb6310000001e7e3fdfb100000021342c69f10000001be22efaf10000001be22efaf100000017de39fe5100000017de39fe51000000113e341cf10000001702bb5801000000117fe3ce81000000117fe3ce810000000bfd0c450100000003fe285a3100000000f75d32010000001acbb9d14100000014a76288e100000014a76288e10000000e830b4081000000141ca3c2010000000f157ad1810000000f157ad1810000000a0e51e101000000023a5cafc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,31],⟨[0,1,2],[3]⟩⟩,[(9116,.wait 7 8 7),(43280,.nested 8 9),(47604,.late 3 10)],0x10000002c8e717bc1000000294eecb341000000272d4c8481000000292442c5e10000002764f8534100000024893bcbc1000000221302374100000022130237410000001e7e6a9141000000213452fc410000001be25ce0410000001be25ce04100000017de6d9cc100000017de6d9cc1000000113e70a8410000001702462801000000117f8f9401000000117f8f94010000000bfcd9000100000003fe76bf4100000000f76bd8010000001acba8e30100000014a761da8100000014a761da810000000e831ad201000000141c02a0010000000f1501f8010000000f1501f8010000000a0e015001000000023a8cc101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,31],⟨[0,1,2,3],[]⟩⟩,[(5569,.height 9),(81458,.vote 1 2),(7556,.vote 8 9),(1616,.wait 7 8 7),(3380,.nested 8 9),(421,.slope 7 8)],0x1000000056a75019100000004caccb6b1000000060a9eae8100000004cbf5888100000004cbf58881000000042ca0f581000000042ca0f58100000003abd6fec1000000042737cd010000000387e33a010000000387e33a01000000030511d401000000030511d4010000000254106c01000000027229da0100000001f4efbf0100000001f4efbf010000000177b5a40100000001391be601000000007d416e0100000001f4d3a201000000018d4d8a01000000018d4d8a01000000011aecd90100000000fa65900100000000bbcc2c0100000000bbcc2c01000000007d32c801000000007d3b4a01000000000000000,0x6000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,39],⟨[0,1],[2]⟩⟩,[(38230,.vote 8 9),(7947,.wait 7 8 7),(19006,.nested 8 9),(31258,.late 2 10),(3559,.slope 7 8)],0x10000002155da32d10000001dd78dc4d10000001bb35143410000001a6bef78610000001b445113310000001a1e9d38e1000000183e23292100000016a050cae100000016a050cae100000012db62652100000018a56c93c1000000149f2f1f41000000149f2f1f4100000010ae4559610000000f7112f4e10000000cb2b06d510000000c5d6a11c10000000af437a38100000009e455968100000008372aa50100000006d89f2d9100000002bd10a8010000000db129f3c10000000b0974d3410000000b0974d341000000087713616100000005da06c951000000041b8dff8100000002bd09550100000002bd084941000000000000000,0x1800000000000000001000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,39],⟨[0,1,2],[3]⟩⟩,[(26883,.vote 4 5),(23510,.vote 8 9),(4748,.wait 7 8 7),(15264,.nested 8 9),(25026,.late 3 10),(4569,.slope 7 8)],0x100000017e0d7e88100000016200c00a10000001514d8028100000015fffd70110000001514d802810000001394293bc10000001248d81c8100000011ca9a9e810000000ec61bbd41000000131e416cc10000000fe5144ec10000000fe5144ec10000000cb8a51f410000000bde4aaf410000000972ba12c100000009d81a7c0100000008ba6e290100000007e013b901000000068bd0ca0100000005747dc0c1000000022e960c010000000a63e7e901000000084205d101000000084205d101000000062ce1a78100000003fe41a1010000000345f70b01000000022ea4b201000000022e9b5b01000000000000000,0x600000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,39],⟨[0,1,2,3],[]⟩⟩,[(4490,.height 9),(68603,.vote 1 2),(20675,.vote 4 5),(1748,.vote 8 9),(8,.successor 6),(214,.both 7 8),(2756,.nested 8 9),(1504,.slope 7 8)],0x1000000043a110a1100000003b99b4c1100000004ba86c81100000003b99b4c1100000003b99b4c110000000339258e1100000002cc41c8910000000242c50b9100000003071824510000000272ec03510000000272ec035100000001df6dae3100000001b7168831000000014a91c53100000001beb2b461000000018cf58ce100000001649e66e10000000129b3d9c100000000f80803b10000000063386401000000017a3792610000000117a7a3610000000117a7a36100000000b5c58041000000005285c9410000000094e892e100000000634311c10000000063346bc1000000000000000,0x4011006000404040000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,47],⟨[0,1],[2]⟩⟩,[(35699,.vote 1 2),(19137,.vote 8 9),(5202,.wait 7 8 7),(13896,.nested 8 9),(22826,.late 2 10),(3240,.slope 7 8)],0x10000001819afd831000000158ca13a3100000013fc486ca10000001304200e0100000016af3b9c6100000012f3fc062100000011951e60610000001066ed6821000000104bd20ad10000000da64ff1e100000010e3f262810000000eebfa45810000000e253199810000000c097d27410000000b21930941000000091300fb6100000009022f4d0100000007fbbe3e010000000734f5920100000005fcd2580100000004fd71686100000001fefa8c0100000007ef8d5b81000000060c8d834100000004158e9d6100000002fe4be00100000001fedd400100000001fef9c781000000000000000,0x10000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,47],⟨[0,1,2],[3]⟩⟩,[(47263,.vote 1 2),(15702,.vote 8 9),(4275,.wait 7 8 7),(11395,.nested 8 9),(18718,.late 3 10),(2646,.slope 7 8)],0x100000011ac5a7f4100000010640ea0210000000f98907951000000129aa58d410000000f8b5086810000000e6b9819410000000d73c9cc810000000d5d8f61510000000b31fbcfe10000000dda5f53610000000c3d19e6c10000000b9a182a4100000009df8b482100000009215e96e10000000771c7da310000000763570b61000000068c1489c100000005e912cd4100000004e90fdc8100000004177dde1100000001a30682010000000682831fc100000004f677c221000000035a37953100000002748444c100000001a302d88100000001a2f7c941000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,47],⟨[0,1,2,3],[]⟩⟩,[(4233,.height 9),(87976,.vote 1 2),(3596,.vote 8 9),(38,.successor 6),(1026,.both 7 8),(2570,.nested 8 9),(562,.slope 7 8)],0x100000004020d7f510000000389d80a210000000478df8fe10000000386a8b9e10000000386a8b9e1000000030d8d4ee1000000030889e7c1000000028b390f4100000003259b028100000002c8124ec100000002a34eafc1000000023fd3b9e1000000020fdcac6100000001b38ad0e100000001acabf2e1000000017c921b210000000153753421000000011d691a4100000000edec6791000000005f285a01000000017b0513c100000001225aabe100000000c5a5efe1000000008ead3a21000000005f186641000000005f2e5f41000000000000000,0x100400200020004000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,55],⟨[0,1],[2]⟩⟩,[(41614,.vote 1 2),(17108,.vote 8 9),(4913,.wait 7 8 7),(12701,.nested 8 9),(20869,.late 2 10),(2795,.slope 7 8)],0x10000001609ee1d7100000013b4dcfe710000001246d72061000000116b04746100000014ac9559d100000011433bd8b10000001002731bd10000000eee2ab9b10000000f06f155110000000c82bae9d10000000f7a66c8a10000000cf7e98cc10000000dad9a00410000000b0adff1610000000a36e76aa100000008590c2811000000083dccf2a1000000074d873e410000000697d6cac1000000057a24f98100000004908076b100000001d36070010000000749c878410000000590bea16100000003c89b101100000002bd16264100000001d364198100000001d36cbbc1000000000000000,0x1000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,55],⟨[0,1,2],[3]⟩⟩,[(51587,.vote 1 2),(14221,.vote 8 9),(4083,.wait 7 8 7),(10520,.nested 8 9),(17287,.late 3 10),(2300,.slope 7 8)],0x10000001053c168010000000f248eba910000000e6e787e410000001120f174d10000000e4d7f46710000000d43c5ead10000000c5ee981710000000c736ef7d10000000a5dcc2f310000000cd32a82410000000abef564410000000b5572c84100000009269362e100000008770118e100000006eb790c1100000006d3f12501000000060cd7e80100000005765a84010000000489a1ee0100000003c7f45d11000000018335fa01000000060a35dd41000000049cf174e10000000323721b110000000244d0f701000000018335fa010000000183271d41000000000000000,0x8000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,55],⟨[0,1,2,3],[]⟩⟩,[(4027,.height 9),(88467,.vote 1 2),(3517,.vote 8 9),(38,.successor 6),(1027,.both 7 8),(2443,.nested 8 9),(481,.slope 7 8)],0x100000003d17f45d1000000036081ae71000000043f0d71410000000358a02f410000000358a02f4100000002e5698e4100000002ea2d89a1000000026e34f7c1000000030173e841000000028580a52100000002a8732da100000002270277d100000001f92a049100000001a2b0cbd100000001985f09d1000000016a833b310000000143376ab1000000010fde296100000000e28e5f91000000005aa32001000000016b383da100000001171917d100000000c018fbd10000000087eb6b31000000005a97e961000000005a9b92e1000000000000000,0x8020000200001000200100100,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,63],⟨[0,1],[2]⟩⟩,[(46524,.vote 1 2),(15882,.vote 8 9),(4537,.wait 7 8 7),(11567,.nested 8 9),(19010,.late 2 10),(2480,.slope 7 8)],0x10000001409ec0c4100000011ea0aa641000000109c9fb2810000000fcf68910100000012d85b3c610000000fbccde7210000000e989870610000000d9cec81210000000d9cec81210000000b68a96aa10000000df3be44c10000000bd3dcdec10000000bd3dcdec10000000a12e440e10000000951d8b2a1000000079ff4b1d100000007827b74e100000006a775d0c10000000601fe324100000004fd9aa6810000000428b2f03100000001a9e452010000000515374ae1000000037739e4d1000000027ebb03c100000001a9d2028100000001a9de07c1000000000000000,0x8000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,63],⟨[0,1,2],[3]⟩⟩,[(54827,.vote 1 2),(13429,.vote 8 9),(3841,.wait 7 8 7),(9767,.nested 8 9),(16052,.late 3 10),(2084,.slope 7 8)],0x10000000f20ec80210000000e0762f9f10000000d5a1b9b710000000fea2505a10000000d4a61dd210000000c53a44da10000000b7f2181210000000b7f21812100000009a2aae7e10000000bc8844ec100000009fd43f2c100000009fd43f2c100000008822e4fe100000007df2d2fa1000000067106505100000006575cbfe1000000059e6a40c10000000512b26e410000000436d1fa81000000038318ceb10000000167a16e01000000044b4a05e100000002edf2bd51000000021b56adc100000001678f1e810000000167a59dc1000000000000000,0x2000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,63],⟨[0,1,2,3],[]⟩⟩,[(3032,.height 9),(84344,.vote 1 2),(4775,.vote 2 3),(2110,.vote 6 7),(2748,.vote 8 9),(41,.successor 6),(1122,.both 7 8),(1828,.nested 8 9)],0x1000000032a70840100000002d3e21a010000000380ade6b100000002d32fd6b100000002d32fd6b1000000027c70ceb1000000027c70ceb10000000227d58cb1000000027f39dbf100000002287ad3f100000002287ad3f100000001e25743910000000190669d61000000015888b22100000001369ecd210000000113964ba100000000f4bec9a100000000ceb4ff4100000000ac4459110000000044e4b8010000000113a765c100000000ac4ce62100000000675a7fa10000000044eb8f410000000044eb8f41000000000000000,0x80004000302100181603030226018000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,95],⟨[0,1],[2]⟩⟩,[(37354,.vote 1 2),(27963,.vote 5 6),(4188,.vote 8 9),(4100,.wait 7 8 7),(9383,.nested 8 9),(15440,.late 2 10),(1572,.slope 7 8)],0x100000010da07e4610000000f2049f4610000000e129790210000000d69fc28a10000000fe3878b410000000d5d60f9410000000c700bab410000000ba3a309410000000ba3a3094100000009dbaf7a010000000b13e5f101000000095a280101000000095a28010100000007ab6ad08100000008480350c100000006546f7b61000000071305374100000004e4174741000000056a50d9c1000000040fbd188100000003626e4641000000015a9596010000000438428ec100000002f1f984610000000207dae2c1000000015a91ec81000000015a8f6f01000000000000000,0x10000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,95],⟨[0,1,2],[3]⟩⟩,[(45567,.vote 1 2),(24159,.vote 5 6),(3677,.vote 8 9),(3578,.wait 7 8 7),(8184,.nested 8 9),(13467,.late 3 10),(1369,.slope 7 8)],0x10000000d317e6cd10000000c46429d210000000bb332c7b10000000ddbc949e10000000ba83437010000000ad932c7e10000000a26e8f6010000000a26e8f60100000008993ab46100000009a9a0c6810000000828558581000000082855858100000006b0a4654100000007393a37410000000585885061000000062ba0c40100000004441c140100000004b92ec801000000038ae3160100000002f3b636e1000000012e4bb20100000003ae5721410000000291cb136100000001c5718b01000000012e4bb201000000012e461381000000000000000,0x10000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,95],⟨[0,1,2,3],[]⟩⟩,[(3899,.height 9),(85113,.vote 1 2),(5933,.vote 5 6),(1165,.vote 8 9),(98,.wait 5 6 5),(1458,.both 7 8),(2333,.nested 8 9)],0x100000003cbe597f1000000035d23f441000000043a079f61000000035aed5d61000000035aed5d6100000002eba3902100000002eba390210000000279fb925100000002d92d04c1000000026c6da9c1000000026c6da9c10000000202bf31610000000237618ce100000001bfef310100000001c57762e1000000013943e5610000000166615861000000010cc9c2c100000000dff54e9100000000599b7401000000012a8f30e100000000dfea8f0100000000865cb661000000005992dac100000000598f3141000000000000000,0x1082000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,127],⟨[0,1],[2]⟩⟩,[(69565,.vote 1 2),(8449,.vote 8 9),(2597,.both 7 8),(6394,.nested 8 9),(11596,.late 2 10),(1399,.slope 7 8)],0x10000000c407969610000000af4b5c5610000000a2953b2f100000009aa8aa7210000000b8a2a98d100000009a4e2415100000008f2a350d100000008591e9d5100000008591e9d510000000708ea5221000000087385cde10000000727c229e10000000727c229e100000005e17490f100000005e17490f100000004db0fbc9100000004c29b3a9100000003e92b2a9100000003e92b2a910000000342ece921000000029f8b84a10000000129a92c0100000001f2e8ce9100000000ef9a912100000000ef933e21000000000000000,0x80000004000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,127],⟨[0,1,2],[3]⟩⟩,[(73800,.vote 1 2),(6078,.vote 8 9),(3816,.both 7 8),(6105,.nested 8 9),(10201,.late 3 10)],0x100000009b40f72c100000008fd1fa8f100000008903517c10000000a3b1c456100000008903517c100000007f3678f61000000076c5abcc1000000076c5abcc1000000064633ac11000000079374e101000000066f9a8601000000066f9a86010000000553c66f810000000553c66f810000000493e3b2e100000003f8c567410000000342184441000000034218444100000002bf1bfc810000000249f8b74100000000ea6000010000000249f3b2e100000000ea5bfc8100000000ea66f901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,127],⟨[0,1,2,3],[]⟩⟩,[(1352,.height 7),(2434,.height 9),(89649,.vote 1 2),(3421,.vote 2 3),(2062,.vote 8 9),(1082,.nested 8 9)],0x1000000037e8434d10000000312f693a100000003e8e323b100000003104027b100000003104027b100000002a3eea9b100000002a3eea9b10000000232ddeee100000002b0974c01000000024445ce01000000024445ce0100000001d7f4500100000001d7f450010000000182d897c1000000016ba67b810000000126035581000000012603558100000000e81d630100000000c167b801000000004d5cb00100000000c170dfc1000000004d640301000000004d5cb001000000000000000,0x1c00,11⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,159],⟨[0,1],[2]⟩⟩,[(52664,.vote 6 7),(23668,.late 2 9),(23668,.late 2 10)],0x10000003241ca94010000002cf77f5c0100000029bca8faf100000027ad3424010000002969f9f14100000027ad34240100000024d59635010000002262e8ec010000002262e8ec010000001d189db4010000002262e8ec010000001d189db4010000001d189db40100000017ce527c0100000016ec9b480100000011a250100100000015292ce00100000011a250100100000011a25010010000000d39bc0c0100000007ef70d401000000054a4b38010000000a9496700100000007ef70d40100000007ef70d401000000054a4b3801000000000000000,0x2000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,159],⟨[0,1,2],[]⟩⟩,[(6034,.height 9),(54686,.vote 1 2),(4802,.vote 5 6),(33264,.vote 6 7),(646,.vote 7 8),(569,.slope 8 9)],0x1000000065146c581000000065146c581000000059b466b810000000716e3d10100000005bd9f250100000005bd9f25010000000510fccf010000000510fccf01000000048799e901000000048799e90100000003daf7930100000003daf79301000000032e553d0100000001e5580c0100000001d5109101000000015944ac010000000138b5b6010000000138b5b60100000001286e3b0100000001d51091010000000138b5b60100000000516567010000000030d671010000000030d6710100000000208ef601000000000000000,0xed1da691c00001000000000000000000000000000000000000000000000000003ba1ed1a1170402018000000000001000000120f00000000006443fc4000000000000000000000768da2870c000000000000000000000000000100000000000000008000000000000002,15⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,191],⟨[0,1],[2]⟩⟩,[(55215,.vote 6 7),(22393,.late 2 9),(22393,.late 2 10)],0x10000002f8cb561010000002a8b5eeb01000000277d1343f1000000258a087501000000272ed88011000000258a08750100000022d99cec410000002088b1ff010000002088b1ff010000001b875b89010000002088b1ff010000001b875b89010000001b875b890100000016860513010000001605e2d40100000010af2034010000001605e2d40100000010af2034010000001184ae9d010000000c83582701000000078201b1010000000501567601000000078201b1010000000501567601000000000000000,0x400000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,191],⟨[0,1,2],[3]⟩⟩,[(58270,.vote 6 7),(15948,.late 3 9),(22504,.late 3 10),(3278,.slope 8 9)],0x10000002487064e0100000021e75e2171000000203ae7720100000021a433b6a1000000203ae772010000001debd892810000001beec896010000001beec8960100000017a2a9ba010000001beec8960100000017a2a9ba0100000017a2a9ba0100000013568ade01000000122cf634010000000db6c2e20100000011819eec010000000d1a743c010000000e1ff6090100000009d3d72d0100000006722e4a01000000044c1edc0100000006722e4a01000000044c1edc01000000000000000,0x2000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,191],⟨[0,1,2,3],[]⟩⟩,[(221,.height 8),(5109,.height 9),(76573,.vote 1 2),(15653,.vote 6 7),(2444,.slope 8 9)],0x100000004974ee80100000003fed0d201000000052fccfe0100000003fed0d20100000003fed0d201000000036652bc01000000036652bc0100000002cdd4a601000000036652bc0100000002cdd4a60100000002cdd4a6010000000235569001000000019cd87a0100000001045a64010000000150996f0100000000b81b590100000001045a6401000000006bdc4e0100000000e4bd210100000000987e160100000000e4bd210100000000987e1601000000000000000,0x601000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,223],⟨[0,1],[2]⟩⟩,[(64499,.vote 6 7),(7106,.late 2 9),(21299,.late 2 10),(7096,.slope 8 9)],0x10000001d5df049010000001a3143da010000001833df49f10000001704976b01000000180f7cad610000001704976b01000000154ff8142100000013d7eafc0100000013d7eafc0100000010ab3e8d0100000014a26bce010000001175bf5f010000001175bf5f010000000e4912f0010000000a51e5af0100000008bb9321010000000a51e5af0100000008bb9321010000000725394001000000058ee6b20100000004c30da301000000032cb3c20100000004c2f7aa01000000032ca51c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,223],⟨[0,1,2],[3]⟩⟩,[(68167,.vote 6 7),(4045,.late 3 9),(19874,.late 3 10),(7914,.slope 8 9)],0x100000014f8f79101000000134c05c9f1000000124ca39401000000132d623bb1000000124ca3940100000010dcf8e9610000000fa04f97010000000fa04f97010000000cf3fb9a0100000010f67d3f010000000e4a2942010000000e4a2942010000000b9dd54501000000079b53a00100000006452d4b01000000079b53a00100000006452d4b0100000004eeffa3010000000398d94e01000000040288f80100000002ac5b5001000000040272ff0100000002ac4caa01000000000000000,0x400000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,223],⟨[0,1,2,3],[]⟩⟩,[(2324,.height 8),(2324,.height 9),(87853,.vote 1 2),(7499,.vote 6 7)],0x1000000046a553c0100000003e55a440100000004ef50340100000003e55a440100000003e55a440100000003605f4c0100000003605f4c0100000002db64540100000003605f4c0100000002db64540100000002db6454010000000256695c0100000002403f880100000001bb44900100000002491d100100000001d16e640100000001bb449001000000014c736c0100000000c77874010000000084faf80100000000c77874010000000084faf801000000000000000,0x200000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,255],⟨[0,1],[2]⟩⟩,[(62303,.vote 6 7),(8433,.late 2 9),(22320,.late 2 10),(6944,.slope 8 9)],0x100000020a68928010000001d36af75010000001b1d8292f100000019c6d5c2010000001ae7cae2c100000019c6d5c20100000017ee1ee6a10000001656fc0f010000001656fc0f0100000012e7225c010000001656fc0f0100000012e7225c0100000012e7225c010000000f7748a9010000000d4deef20100000009de153f010000000d4deef20100000009de153f0100000009de153f01000000066e3b8c010000000527bb9001000000036fd26001000000036fe10601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,255],⟨[0,1,2],[3]⟩⟩,[(65462,.vote 6 7),(4723,.late 3 9),(21451,.late 3 10),(8364,.slope 8 9)],0x10000001893f6300100000016be93ed3100000015a71e1601000000169d0ce87100000015a71e16010000001414c9dcc100000012ba45fc0100000012ba45fc010000000fcd6de20100000012ba45fc010000000fcd6de2010000000fcd6de2010000000ce095c80100000009f3bdae010000000706e5940100000009f3bdae010000000706e594010000000706e59401000000041a0d7a01000000046344270100000002ecd81a0100000002ecd81a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,255],⟨[0,1,2,3],[]⟩⟩,[(524,.height 8),(4138,.height 9),(80437,.vote 1 2),(13095,.vote 6 7),(1807,.slope 8 9)],0x1000000043350c30100000003adef410100000004b8b2450100000003adef410100000003adef410100000003288dbf0100000003288dbf0100000002a32c3d0100000003288dbf0100000002a32c3d0100000002a32c3d01000000021dcabb010000000198693901000000011307b7010000000198693901000000011307b701000000011307b701000000008da6350100000000c812430100000000856182010000000085618201000000000000000,0x20000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,383],⟨[0,1],[2]⟩⟩,[(73698,.vote 1 2),(14768,.vote 7 8),(44,.wait 7 8 7),(11489,.late 2 10)],0x10000000e1ad09b810000000cd21ca8810000000c0413c9e10000000b8968b5810000000d6a36b8210000000b8968b5810000000ad8ced2210000000a40b4c2810000000a40b4c28100000008f81f0a010000000a41f7068100000008f943138100000008f943138100000007b0ad5b0100000007b0ad5b0100000006693bac0100000006667aaf01000000051f090001000000051f09000100000003d79751010000000296e9e001000000029167e6010000000002c0fd01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,383],⟨[0,1,2],[3]⟩⟩,[(77905,.vote 1 2),(12417,.vote 7 8),(41,.wait 7 8 7),(9636,.late 3 10)],0x10000000ac04cb6e10000000a137ec92100000009ac9c8ae10000000b3fdea96100000009ac9c8ae100000009187e51610000000898ec5ee10000000898ec5ee10000000785585dc1000000089a18a9e10000000786687de10000000786687de10000000672d47cc10000000672d47cc10000000560509bc1000000055dbfb001000000044b3bcf01000000044b3bcf010000000338b7ee01000000022c822f810000000227605801000000000290ebc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,383],⟨[0,1,2,3],[]⟩⟩,[(4364,.height 9),(92031,.vote 1 2),(1521,.vote 7 8),(2084,.wait 7 8 7)],0x100000003f7a5f381000000037acb0f81000000047480d781000000037acb0f81000000037acb0f8100000002fdf02b8100000002fdf02b810000000286ad030100000003398fd78100000002bcb4f38100000002bcb4f381000000024571cb01000000024571cb0100000002043693010000000181c7c40100000001408c8c0100000001408c8c0100000000ff51540100000001db2dbcc100000000f9b5c80100000000826ecf01000000000000000,0x2000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,511],⟨[0,1],[2]⟩⟩,[(65824,.vote 1 2),(3618,.successor 1),(3618,.nested 6 7),(26940,.late 2 10)],0x10000001c2beefa010000001990af8c0100000019909f223100000017065bb0410000001c00cec64100000016ca5e4cc100000016ca4fea41000000142f1edec100000014fe24eac1000000121a43009100000014f0d02a0100000011ee0db60100000011ee0db6010000000f052c03810000000dd74332010000000b08424101000000105145b6c10000000d0dd15f010000000c0b09d0010000000908475c010000000839415001000000060584e801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,511],⟨[0,1,2],[3]⟩⟩,[(72802,.vote 1 2),(2880,.successor 1),(2880,.nested 6 7),(21439,.late 3 10)],0x100000014583678b100000014584357410000001252b450010000001648f327e10000001222f386810000001222fecde1000000100ff9598100000010b4c4d9810000000e67f9180100000010aa283b010000000e44c84e010000000e44c84e010000000bf401d1010000000b03ae610100000008c78154010000000cfc5d99010000000a637e140100000009957fb40100000007301fc701000000068b54470100000004cabfda01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,511],⟨[0,1,2,3],[]⟩⟩,[(4355,.height 9),(95645,.vote 1 2)],0x1000000046160c10100000003e4c7c80100000004ddf9ba0100000003e4c7c80100000003e4c7c80100000003682ecf0100000003682ecf0100000002eb95d60100000003682ecf0100000002eb95d60100000002eb95d601000000026efcdd01000000026efcdd0100000001f263e401000000026efcdd0100000001f263e40100000001f263e4010000000175caeb010000000175caeb0100000000f931f201000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,159],⟨[0,1],[]⟩⟩,[(20766,.height 8),(53496,.vote 6 7),(8818,.both 5 6),(14109,.nested 6 7),(2810,.successor 7)],0x10000001399a5cb01000000114787110100000011478711010000000f07f355a10000001227c338c10000000fd5a47ec10000000fd5a47ec10000000d9610c3610000000d9610c3610000000c9625ec010000000a3e9fe46100000008e8ca206100000008e8ca2061000000085acec2c1000000085170fae1000000041f6e6e010000000c5e2a3e0100000007a966a57100000007a96211910000000403735801000000054a285b01000000021dab92c1000000021da7e941000000000000000,0x76800000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,191],⟨[0,1],[]⟩⟩,[(17321,.height 8),(14701,.vote 1 2),(11116,.vote 5 6),(42015,.vote 6 7),(9898,.nested 6 7),(4949,.successor 7)],0x1000000139eb48b5100000011af25c05100000011af25c0510000000fa84bf66100000013dcd1de010000000ffdb448010000000ffdb448010000000e0e257d010000000e0e257d010000000d9dcaabc10000000cb88436810000000ac8f56b810000000ac8f56b8100000009adc9f7010000000587dcf0010000000425e5b4010000000a75d8908100000006e9dd53c10000000425e5b40100000002c3ee780100000002c3f5cb01000000000000000,0x74c000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,223],⟨[0,1],[]⟩⟩,[(11250,.height 8),(33424,.vote 1 2),(49953,.vote 6 7),(5373,.wait 5 6 5)],0x10000000b7c0b46610000000a3a2dd0610000000a3a2dd0610000000906bbaac10000000c15c44d6100000009920961610000000992096161000000085e973bc1000000085e973bc100000007af3d0cf100000006662a1e0100000005be05af0100000005be05af010000000515e140010000000694990c2100000003c5986201000000052de95121000000029226540100000004c90481710000000283baec01000000015048aec1000000000000000,0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,255],⟨[0,1],[]⟩⟩,[(11363,.height 8),(40627,.vote 1 2),(5822,.vote 5 6),(42188,.vote 6 7)],0x10000000d3b438f410000000bf62a76410000000bf62a76410000000aa5b5fb810000000d598c94010000000acf5a62010000000acf5a6201000000098a414901000000098a414901000000089870fd0100000008e3afaf01000000079e969601000000079e96960100000006597d7d01000000051464640100000003cf4b4b01000000060e3ecb0100000003cf4b4b0100000003cf4b4b01000000028a323201000000000000000,0x19000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,39],⟨[0,1],[2]⟩⟩,[(26895,.vote 1 2),(49296,.vote 4 5),(599,.late 2 7),(15673,.late 2 8),(7537,.slope 6 7)],0x10000000b3ef62901000000096d6a790100000008734b3301000000079bdec9010000000b2d9cbb010000000884a4a101000000078a855b0100000006b318f10100000003f8c769010000000310019101000000031001910100000002273bb90100000002273bb901000000013e75e10100000002ba51880100000001d18bb00100000003a317600100000002ba51880100000002ba51880100000001d18bb001000000000000000,0x70004001000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,39],⟨[0,1,2],[3]⟩⟩,[(38629,.vote 1 2),(41386,.vote 4 5),(764,.late 3 7),(13068,.late 3 8),(6152,.slope 6 7)],0x10000000827f97c0100000007535bc101000000069c3ce40100000009a4f6a50100000007621b3001000000068d7d750100000005d65e98010000000384c3b40100000002bee5680100000002bee5680100000001f9071c0100000001f9071c01000000013328d00100000002519ae401000000018bbc9801000000031779300100000002519ae40100000002519ae401000000018bbc9801000000000000000,0xe0008000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,39],⟨[0,1,2,3],[]⟩⟩,[(1454,.height 6),(3860,.height 7),(78085,.vote 1 2),(15766,.vote 4 5),(835,.slope 6 7)],0x100000003dd3a30010000000345314a010000000493d8ad010000000363c6e1010000000363c6e10100000002cbbdfb0100000002151f7e0100000001d3a25b0100000001be93bb01000000017d169801000000017d169801000000013b9975010000000103a3490100000000ad1786010000000105f48c0100000000c477690100000000c47769010000000082fa4601000000000000000,0xe0808e03a4388c00,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,47],⟨[0,1],[2]⟩⟩,[(33899,.vote 1 2),(44263,.vote 4 5),(969,.late 2 7),(14236,.late 2 8),(6634,.slope 6 7)],0x10000000b9631b40100000009e32cf50100000008d2804bf100000008302836010000000aac792321000000083028360100000007466fa521000000067d23770100000004ca1eb801000000031719f90100000003f0a00201000000023d9b4301000000031719f9010000000164153a01000000028c7c220100000001b2fd6c01000000028c921b0100000001b30c1201000000000000000,0x30200000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,47],⟨[0,1,2],[3]⟩⟩,[(42922,.vote 1 2),(38259,.vote 4 5),(964,.late 3 7),(12224,.late 3 8),(5630,.slope 6 7)],0x100000008a51d9e0100000007b89cce41000000072bcdd2010000000953b5dc81000000072bcdd201000000066116448100000005b27e060100000004392e3a0100000002bfde6e01000000037c865401000000020336880100000002bfde6e0100000001468ea2010000000235f7b20100000001794fcc010000000235f7b20100000001794fcc01000000000000000,0x18100000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,47],⟨[0,1,2,3],[]⟩⟩,[(1669,.height 6),(3225,.height 7),(79166,.vote 1 2),(2930,.vote 2 3),(12231,.vote 4 5),(778,.slope 6 7)],0x1000000038e1eb901000000030219ff01000000041a237301000000030219ff01000000030219ff010000000276154501000000023b90500100000001ada15a010000000206ca0f01000000017ac5550100000001b26af001000000012666360100000000d2071701000000008c04ba0100000000d2071701000000008c04ba01000000000000000,0xc208e074e98a00,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,55],⟨[0,1],[2]⟩⟩,[(46796,.vote 1 2),(6414,.vote 3 4),(32776,.vote 4 5),(9403,.late 2 8),(4611,.slope 6 7)],0x10000000793eaa7010000000686e5060100000005bb5666c100000005cf637c01000000064bdfc1e100000004c25ddb010000000431d47fe100000003b5583a01000000021f38f101000000019b4cf80100000003b5583a01000000019b4cf8010000000112335001000000008e475701000000019b4cf8010000000112335001000000018bc3eb010000000107d7f201000000000000000,0x3000000800000000000000001800000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,55],⟨[0,1,2],[3]⟩⟩,[(51947,.vote 1 2),(6117,.vote 3 4),(29176,.vote 4 5),(85,.late 3 7),(8478,.late 3 8),(4197,.slope 6 7)],0x100000005fe911f01000000053d4c58c1000000054f8ee00100000005c0ec40e1000000045a91970100000003d6f1aee10000000365944e0100000001f61c0a01000000017b99bc010000000365944e01000000017b99bc0100000001011ec10100000000869c7301000000016f70f10100000000f4f5f601000000016f86ea0100000000f5049c01000000000000000,0xc000000000010000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,55],⟨[0,1,2,3],[]⟩⟩,[(523,.height 6),(1416,.height 7),(61376,.vote 1 2),(18477,.vote 2 3),(9675,.vote 3 4),(8534,.vote 4 5)],0x100000001c6633e01000000018ee9950100000001c6633e0100000001576fec0100000001576fec01000000011ff6430100000000d350ae0100000000c16f0b0100000001311d218100000000c229cf81000000009bd70501000000008ab0268100000000798948010000000051063001000000002ce3b301000000001ded2201000000000000000,0x80022030068430382000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,63],⟨[0,1],[2]⟩⟩,[(46502,.vote 1 2),(6246,.vote 3 4),(33719,.vote 4 5),(9342,.late 2 8),(4191,.slope 6 7)],0x100000007a5327b010000000699eba10100000005d34cc68100000005e7388f010000000662e617c100000004dbf1b501000000044c5863c100000003d0aadb0100000002c564010100000001ba1d270100000003d0aadb0100000001ba1d270100000001ba1d270100000000aed64d0100000001ba1d27010000000126be1a0100000000efcf9a01000000000000000,0x31040000000000000000000001000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,63],⟨[0,1,2],[3]⟩⟩,[(52156,.vote 1 2),(5844,.vote 3 4),(29508,.vote 4 5),(169,.late 3 7),(8351,.late 3 8),(3972,.slope 6 7)],0x10000000606435601000000054ce58c01000000055f109a0100000005cfdc3f01000000046b4e420100000003e8578f0100000003778bea010000000283c992010000000190073a0100000003778bea010000000190073a010000000190073a01000000009c44e2010000000177da430100000000fa91820100000000ecf32e01000000000000000,0x1802000000000c000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,63],⟨[0,1,2,3],[]⟩⟩,[(1721,.height 6),(1721,.height 7),(81328,.vote 1 2),(10117,.vote 2 3),(4488,.vote 4 5),(624,.vote 6 7)],0x1000000028018bf01000000021d9ec90100000002e292b501000000021d9ec901000000021d9ec90100000001bb24d30100000001bb24d3010000000158aadd0100000001d5ec4b01000000017372550100000001737255010000000110f85f010000000093b6f101000000006279f601000000006279f601000000000000000,0x40010221886220f800,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,2],⟨[0,1],[]⟩⟩,[(25017,.height 8),(16032,.vote 5 6),(34782,.vote 7 8),(9035,.wait 5 6 5),(15134,.nested 7 8)],0x10000001b3baeda210000001803b1b0a1000000172b3353a100000014e3f3adc100000017f7920d6100000015ce32d82100000014f5b47b2100000012ae74d54100000012ae74d5410000001078f5fcc10000000e437b0d810000000c0dfc35010000000c0dfc350100000009d87d5c810000000d91b5b55100000008a57cd5010000000585bccd9100000002358282010000000f15610f210000000cf82526a10000000af32864c10000000bdd678f2100000009d86acd4100000009d86acd4100000008bdad35c10000000688324681000000056d74af01000000056d74af010000000452b71781000000080bef7051000000043a77d10100000002357aef41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,3],⟨[0,1],[]⟩⟩,[(23996,.height 8),(17174,.vote 5 6),(35646,.vote 7 8),(8667,.wait 5 6 5),(14517,.nested 7 8)],0x1000000194f6860e10000001708b5d8a100000016390b012100000014099acd8100000016fd174c4100000014ea4f79e1000000141aa4a26100000011eb346ec100000011eb346ec10000000fccce10010000000dae5b64c10000000b8ff506010000000b8ff5060100000009718ea7410000000d03f671f1000000084b1f4981000000054c0d0291000000021e648a010000000c70bf26a10000000a80d660810000000b618b0ce10000000971a246c10000000971a246c100000008626e2d010000000643fb81c10000000534c768010000000534c768010000000425934e4100000007b7fb18f1000000040e563581000000021e72ab41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,5],⟨[0,1],[]⟩⟩,[(9106,.height 8),(62982,.vote 1 2),(19600,.vote 5 6),(42,.vote 7 8),(83,.wait 5 6 5),(8186,.nested 7 8)],0x10000000aa188fe01000000099d02a8010000000a23f8bda100000008e51e69c10000000a7b37f22100000008722b462100000008e7454d2100000007a86af94100000007a86af941000000066bb788c1000000066685ab810000000529d23b010000000529d23b0100000003ed1eca8100000002c260dac100000002b2cb4301000000003f084a810000000034a49001000000091cc1eda100000007f839e1c100000007fa60c52100000006d5d8b94100000006d5d8b94100000005b37790c100000005ae45b381000000048be48b01000000048be48b0100000003698362810000000253e5dd810000000249822301000000000531dd41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,7],⟨[0,1],[]⟩⟩,[(17752,.height 8),(7728,.vote 1 2),(16283,.vote 5 6),(41086,.vote 7 8),(6411,.wait 5 6 5),(10739,.nested 7 8)],0x1000000126cad9e210000001070ca16210000001070ca16210000000ed2eaaf0100000012270c4ce10000000edf826ce10000000edf826ce10000000d41a305c10000000d41a305c10000000bb05b5c810000000a1f1b5d41000000088dd3b401000000088dd3b40100000006fc8c0ac100000009a0ebee310000000622aff28100000003eb2bdc910000000191497e0100000007c51ff80100000006fc7d0dc100000006fc7d0dc10000000633da238100000004a29a244100000003d9f73a0100000003d9f73a010000000311544fc100000005b5b4333100000003001cf68100000001913fff41000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,95,9],⟨[0,1],[]⟩⟩,[(10824,.height 8),(48291,.vote 1 2),(6252,.vote 5 6),(19890,.vote 7 8),(1442,.successor 4),(4326,.wait 5 6 5),(2884,.successor 6),(6092,.nested 7 8)],0x10000000a56b90be100000009210bb3e100000009210bb3e100000008203be5210000000c64d6ea4100000009a256a84100000009a256a8410000000875f41081000000067d9cbc81000000076736fb8100000005c24554810000000549b8bc01000000044d8d1201000000043afba7010000000549bfaba1000000032c3e920100000002a4e6f721000000010ec4680100000006939eae4100000004dfe2d44100000004dfe2d441000000043ae2708100000003b3878f81000000021d6b8401000000019610a30100000002a4d4a7a1000000010eb5c201000000010ec12a81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,11],⟨[0,1],[]⟩⟩,[(7769,.height 8),(42445,.vote 1 2),(5046,.vote 4 5),(11226,.vote 5 6),(25326,.vote 7 8),(801,.successor 4),(2403,.wait 5 6 5),(1602,.successor 6),(3384,.nested 7 8)],0x100000008bf8a47f100000007e1446cf100000007e1446cf100000007205c289100000009d8fa9ef1000000081c6ee8f100000007ec0654f10000000743525a91000000052d051941000000057c871a410000000492b3b501000000041d7c620100000003916902010000000354d7a30100000003eb3f1491000000028c32e40100000001f5a3371100000000fae966010000000396c421e1000000033b1c4681000000020e563541000000012cc0300100000000e19024010000000177f795910000000096601801000000009665f941000000000000000,0x2000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,13],⟨[0,1],[]⟩⟩,[(10603,.height 8),(52017,.vote 1 2),(5617,.vote 5 6),(17320,.vote 7 8),(1413,.successor 4),(4238,.wait 5 6 5),(2825,.successor 6),(5968,.nested 7 8)],0x10000000a209c276100000008f141766100000008f141766100000007f5b372a10000000b79501541000000091a9ab341000000096ffa2b410000000849bc6b81000000065b94838100000007406ef08100000005a4214401000000052e0e37010000000436fa43010000000424cf6201000000052e1f2421000000031ba686010000000297145f21000000010937820100000004c68062410000000424de638100000003a02ca981000000021267b101000000018dc49d010000000297145f21000000010937820100000001093f3081000000000000000,0x20000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,15],⟨[0,1],[]⟩⟩,[(8547,.height 8),(44531,.vote 1 2),(5132,.vote 4 5),(10968,.vote 5 6),(21121,.vote 7 8),(949,.successor 4),(2846,.wait 5 6 5),(1897,.successor 6),(4008,.nested 7 8)],0x1000000096a40a6610000000875b88d610000000875b88d6100000007a3fa5fa10000000a7e3db9e100000008952d87e100000008952d87e100000007e01a3821000000058b7e738100000005fc5c7e8100000004e780b101000000046f659f0100000003c9752701000000039471600100000004469fc82100000002b9931a0100000002234f7a210000000103b9420100000003d1353021000000026f541781000000016439d901000000010b223b0100000001bd50a32100000000b220960100000000b21fec81000000000000000,0x2000000000000000000000000000008000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,23],⟨[0,1],[2]⟩⟩,[(14465,.vote 7 8),(15712,.wait 5 6 5),(26318,.nested 7 8),(43504,.late 2 9)],0x10000002a93ff6e4100000025b7569e41000000231a9fd4410000002104d8224100000023d6d96881000000223e1515010000001fa15e4b010000001d8b9699010000001da74b51810000001aab6fa88100000016f731da41000000137df0510100000014f66bb601000000111f0b53810000001798b677410000000f09311101000000099a76310100000003d7640c01000000111efd33010000000f2543848100000009703f920100000007849135810000000dfe3c5941000000075a68f90100000003d760e801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,23],⟨[0,1,2],[]⟩⟩,[(6636,.height 8),(50222,.vote 1 2),(5835,.vote 3 4),(8729,.vote 5 6),(24716,.vote 7 8),(378,.successor 3),(1133,.wait 5 6 5),(756,.successor 6),(1596,.nested 7 8)],0x100000006b345228100000006b345228100000005f38ead71000000072f376b6100000005c9217f6100000005c9217f61000000051920ebc1000000059d4ecfc100000004e9a2b7c100000004fd79b10100000003acf63b0100000003ef0d2d01000000033b611501000000035c6a02410000000287adaa0100000001ae3705810000000120642001000000011bbe4fc100000000f84447c1000000008de0cd01000000006a66c50100000000b14293f10000000046e56a010000000046e972c1000000000000000,0x2000000000000000000000180040020002000800080000010000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,31],⟨[0,1],[2]⟩⟩,[(19141,.vote 7 8),(16186,.both 5 6),(7498,.successor 6),(19899,.nested 7 8),(37275,.late 2 9)],0x10000002384ab73c10000001f5a3932c10000001d1d41e3a10000001b51d05ae10000001e5d19ddd10000001cfedcbfc10000001ac1e570a100000018f673e7e100000018f673e7e10000001898ebaf4100000012b8d906a1000000105d7c93a1000000105d7c93a10000000f8902b001000000136b45a5f10000000ba6c6168100000009b5a219d100000003e24340010000000cf221ef4100000005d35a900100000009b59d85f100000003e23f968100000003e23e6e41000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,95,31],⟨[0,1,2],[3]⟩⟩,[(22913,.vote 7 8),(15431,.both 5 6),(7148,.successor 6),(18971,.nested 7 8),(35536,.late 3 9)],0x10000001de3be9be10000001bc1825de10000001a0b8024910000001cf26f53610000001ba48930e100000019824cf2e100000017cc4ab99100000017cc4ab991000000177322044100000011d93753310000000f9a01e8310000000f9a01e8310000000ecf71ea21000000128359d6510000000b1b9d16810000000941a7afb100000003b3db5e010000000c578fea41000000058dcd7f210000000941b56b5100000003b3e65a8100000003b3ddfb61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,31],⟨[0,1,2,3],[]⟩⟩,[(6596,.height 8),(73896,.vote 1 2),(2781,.vote 5 6),(9014,.vote 7 8),(2864,.both 5 6),(1327,.successor 6),(3521,.nested 7 8)],0x1000000058c4fe98100000004d59f2481000000069af70581000000052189ed81000000052189ed81000000046ad92881000000046ad9288100000004cf97a6c10000000350267e8100000002e560828100000002e560828100000002bfc6af41000000036face961000000020fd0d98100000001b7d8c80100000000aff3f2010000000267c1d7c10000000107e4d24100000001b7cb0c6100000000afe8f58100000000afecae01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,39],⟨[0,1],[2]⟩⟩,[(67556,.vote 1 2),(5641,.vote 5 6),(13911,.vote 7 8),(6446,.late 2 8),(6446,.late 2 9)],0x10000000d9f9214910000000c2eba40910000000b4c4039210000000ab2af84010000000cf56693810000000ad9e1b2010000000a13b6eb81000000096909de01000000096909de01000000083985ac0100000008a50ef8010000000734372401000000073437240100000005c35f5001000000050af366010000000452877c01000000022943be010000000170d7d401000000039a1b920100000002e1afa80100000002e1afa801000000022943be010000000170d7d401000000000000000,0x20001000c0500800,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,39],⟨[0,1,2],[3]⟩⟩,[(74122,.vote 1 2),(3881,.vote 5 6),(10541,.vote 7 8),(5728,.late 3 8),(5728,.late 3 9)],0x10000000aa9b6d99100000009e076d061000000095ac77a010000000b5351e0810000000973e5688100000008c3cd6081000000082c232881000000082c232881000000070e3d760100000007ae8d80010000000666cb40010000000666cb4001000000051f090001000000047b27e00100000003d746c00100000001eba360010000000147c24001000000033365a001000000028f848001000000028f84800100000001eba360010000000147c24001000000000000000,0x40060108080,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,39],⟨[0,1,2,3],[]⟩⟩,[(2196,.height 7),(2196,.height 8),(81457,.vote 1 2),(4070,.vote 4 5),(4268,.vote 5 6),(5813,.vote 7 8)],0x100000004e0975e91000000045e5b5101000000056637a801000000046ae7b801000000046ae7b80100000003ed3fc001000000036f97c80100000002f1efd00100000002f1efd001000000027447d801000000027447d80100000001f69fe00100000001b7cbe4010000000178f7e80100000000bc7bf401000000007da7f801000000013a23ec0100000000fb4ff00100000000fb4ff00100000000bc7bf401000000007da7f801000000000000000,0x200c18382600e861c09180,11⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0,1],[2]⟩⟩,[(70142,.vote 1 2),(4610,.vote 5 6),(11985,.vote 7 8),(6631,.late 2 8),(6631,.late 2 9)],0x10000000dd7c899c10000000c5c5acfc10000000b7360d0a10000000ad854b9010000000d216a9a810000000af669c5c10000000a2a8f0681000000097afbfbc1000000097afbfbc10000000831b1470100000008e492bc01000000076924f201000000076924f20100000005edb7280100000005300043010000000472495e01000000023924af01000000017b6dca0100000002f6db9401000000023924af01000000017b6dca01000000000000000,0x2001006008200,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0,1,2],[3]⟩⟩,[(73577,.vote 1 2),(4008,.vote 5 6),(10634,.vote 7 8),(5890,.late 3 8),(5890,.late 3 9)],0x10000000af78ce9010000000a289bc741000000099f19b6010000000ba60ef90100000009b9135e81000000090400610100000008680c128100000008680c128100000007424f8a0100000007e62bc8010000000695247c010000000695247c0100000005441d3001000000049b998a0100000003f315e40100000001f98af2010000000151074c0100000002a20e980100000001f98af2010000000151074c01000000000000000,0x400c01020,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0,1,2,3],[]⟩⟩,[(2038,.height 7),(2038,.height 8),(73964,.vote 1 2),(10626,.vote 4 5),(7598,.vote 5 6),(3736,.vote 7 8)],0x1000000048e272801000000041989a4010000000502c4ac01000000041989a401000000041989a40100000003a4ec200100000003304e9c0100000002bbb1180100000002bbb118010000000247139401000000024713940100000001d27610010000000198274e01000000015dd88c0100000000aeec460100000000749d840100000000e93b080100000000aeec460100000000749d8401000000000000000,0x2180380603060800,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,1],⟨[0],[]⟩⟩,[(21209,.height 8),(13397,.vote 6 7),(34049,.vote 7 8),(6410,.wait 5 6 5),(10737,.nested 6 7),(14198,.nested 7 8)],0x100000017a83d6de100000016d846d74100000014df08ccc100000014df08ccc1000000122362f24100000014f5b5f18100000012315d460100000012315d46010000000f7e385941000000103169c3010000000d51eea6c10000000d5a8106210000000b272694410000000bc0bea5c10000000966fe2f8100000007d5d88ba100000004b37d4301000000089e82c8e1000000070d520a81000000053944b2c100000003eaf310e100000003eaf3366100000001912c32010000000f09ca5ae10000000d092bd2c10000000d092bd2c10000000b161c11410000000d1fd8f7810000000b241665010000000b24166501000000093987914100000009ecb8fb0100000007d5d3f7c10000000715d03e2100000005ab0be5410000000644a3f6c100000004b379998100000003eaea0ea1000000019124df0100000005394a5e0100000003eaf7ca410000000259c7c94100000001912fdb8100000001912ff981000000000000000,0x8200000000000000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,2],⟨[0],[1]⟩⟩,[(3052,.vote 7 8),(5999,.wait 5 6 5),(31187,.nested 6 7),(29215,.nested 7 8),(30548,.late 1 9)],0x10000001c595f6b310000001cf1d8e8f10000001a8c76953100000018a4e2a2f1000000168c28c7d1000000182cf84d9100000015fc6d7671000000145a80eff100000011d1945951000000138fb68dd10000000e6599923100000011557e3ae10000000d56a52b810000000f14c760010000000aa665c38100000004115f9af100000001c9a28a810000000fc4b9b7610000000b3327a3010000000bcdca7dc100000007f7f3c8810000000210037a41000000004c465e010000001b4e55e3f1000000190f16bf310000001534ec20d100000014a530cf7100000010a07ae151000000125e9d15d10000000d5aa34931000000102464c2e10000000c4baee2810000000e09d1170100000009c192a9810000000352afaff1000000013115ce810000000eb9c36e610000000a4e5489010000000b0f1a92c1000000075f670c81000000017776be41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,3],⟨[0],[1]⟩⟩,[(6128,.wait 5 6 5),(31755,.nested 6 7),(30220,.nested 7 8),(31897,.late 1 9)],0x10000001dc9e16c710000001cb2619ea10000001be4400d0100000019ebe6480100000017b74d2c610000001971337bc10000001724d8964100000015748ba44100000012cc8f84410000001492d1ccc10000000f368392810000001252b53a610000000e27bc64410000000fedfeacc10000000b51754481000000047de71e010000000218627401000000104fabcac10000000b9f995c810000000c30de42c1000000084090a681000000023f748001000000005ff56e010000001a0474e70100000016077cbd610000001575082741000000114cb9cc410000001312fc14c10000000de6a8918100000010d2df82610000000cd7e163410000000e9e23abc10000000a3194fa81000000038e018b0100000001587798010000000effd0c9c10000000a7fb912810000000b40f8afc10000000780a5ca81000000017f89a401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,5],⟨[0],[1]⟩⟩,[(6138,.wait 5 6 5),(31771,.nested 6 7),(30218,.nested 7 8),(31873,.late 1 9)],0x10000001dc23cf5c10000001b8aed90c100000019e4f6dd210000001bdd4816a100000017b116b281000000196a3654a1000000156e4019e1000000171e85b8e100000012c6f6f721000000148d73d7a10000000f31b4e421000000124b5ae7610000000e21501ac10000000fe7ccfb410000000b4c22f681000000047a36fd210000000214ceed01000000104db026810000000b9da57f810000000c2e9452c1000000083e9e9a81000000023d903181000000005eb32a010000001a03c844a10000001606f0758100000015745f7be1000000114c2a4f210000001312a72fa10000000de641d12100000010d08e3f610000000cd5dd07c10000000e9c59e8410000000a30097881000000038d77142100000001576899010000000f023d13810000000a818c01810000000b41d469c10000000781384681000000018029dd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,7],⟨[0],[1]⟩⟩,[(8916,.vote 6 7),(5665,.wait 5 6 5),(26531,.nested 6 7),(28710,.nested 7 8),(30178,.late 1 9)],0x10000001c7b697bb10000001ae01bd831000000195095c4f1000000195095c4f10000001736e21dd1000000187e4b87f1000000151ee541f1000000151ee541f1000000129c0c7c51000000141793e8d10000000f1ddc6c310000001206b81a610000000e1d2a17c10000000f98b184410000000b5041a681000000052a6d72f100000002bf61eb010000000dd4a25b2100000009e69bec010000000a0a3c58c100000006cd7d8881000000020a8f0dc10000000053ffe80100000015bce289d1000000114c0cdc5100000012c79448d10000000df7dcc03100000010b6b87a610000000cf72a6bc10000000e72b1d8410000000a5441ee8100000004586daef10000000217621b010000000caea2af2100000008ea9c340100000009383c94c100000006257db88100000001628f3dc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,9],⟨[0],[1]⟩⟩,[(17053,.vote 6 7),(24016,.vote 7 8),(2608,.both 5 6),(9060,.nested 6 7),(16738,.both 7 8),(6109,.late 1 6),(24416,.late 1 9)],0x10000001d95a624710000001ba5ea9fa10000001a11cc82810000001a11cc8281000000168cbd6a010000001ab0c511e100000017243eb94100000017243eb941000000139d3457a1000000143468d6a100000010ecccf1810000001089357a210000000e1c12ce410000000e9dad84410000000bf26d904100000009f4b35a3100000005f93385c10000000b573fb74100000008f5e0d6e100000006a6bfc87100000004fa5dc01100000004fa5dc01100000001fdbbd74100000010bc19dda10000000e2e7170a10000000e2e7170a10000000ba644faa100000009f4bb80210000000724015ce100000005f93a0a8100000004fa5dc01100000001fdbbd74100000004fa65e60100000001fdc25c0100000001fdc25c01000000000000000,0x22000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,11],⟨[0],[1]⟩⟩,[(24698,.vote 6 7),(23735,.vote 7 8),(6841,.nested 6 7),(14338,.both 7 8),(8551,.late 1 6),(21836,.late 1 9)],0x10000001ceb85dff10000001b0bd90a5100000019798ea171000000197155908100000015f2d8439100000019c35ee4d1000000168b37b941000000164eea92010000001307b01ca10000001379dc0461000000103f25c1610000001022be6cc10000000db7b23d010000000e198eba810000000b77e4d7c1000000098e91f13100000005bbf6c3c10000000af6e19c410000000899e89121000000067454a09100000004c74efc7100000004c74a689100000001e95723410000000df12f9aa10000000b62538fa1000000098e74c60100000007070141a100000005bbdf6e0100000004c738191100000001e9487d4100000004c73f8ce100000001e94e738100000001e94aca01000000000000000,0x800000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,13],⟨[0],[1]⟩⟩,[(29319,.vote 6 7),(19548,.vote 7 8),(6784,.nested 6 7),(14218,.both 7 8),(8479,.late 1 6),(21652,.late 1 9)],0x10000001cad1553c10000001ac94bb2c1000000193a64e9e100000019428c5cb100000015c370f541000000198bbd0611000000161ebc0001000000165a87f44100000012de93f121000000134fcc5121000000101c0b32010000000fffdfff210000000d9a0b0d410000000dfb16cd410000000b5f18f1410000000979ddc57100000005af8550c10000000adf3c8e3100000008875cef61000000066668a03100000004bd00fc5100000004bceeacd100000001e52c70410000000dd33ffb210000000b49e230210000000979efa92100000006f7ef846100000005af93a08100000004bceeacd100000001e52c704100000004bd00908100000001e53ac00100000001e52c1a01000000000000000,0x19000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,15],⟨[0],[1]⟩⟩,[(27032,.vote 6 7),(16751,.vote 7 8),(2907,.both 5 6),(8842,.nested 6 7),(16024,.both 7 8),(5239,.late 1 6),(23205,.late 1 9)],0x10000001b9241282100000019d09ffe6100000018580eb8e100000018580eb8e1000000151aaaf2210000001891f5b82100000015642ba42100000015642ba421000000125e30b09100000012f1c1ca110000000fe1b883f10000000f77ebebb10000000d354409710000000db3c068710000000b35e427e1000000095798f591000000059aef25010000000aa088c98100000008686d54a1000000063a71ece100000004abc269d100000004abcb919100000001de4ad5010000000ae5055c910000000957b29a7100000006ab3e1ff1000000059b03a8e100000004abdde11100000001de597b0100000004abd2e6f100000001de50b2e100000001de5805e1000000000000000,0xd0000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,23],⟨[0],[1]⟩⟩,[(14835,.vote 6 7),(11521,.vote 7 8),(561,.wait 3 4 3),(8348,.both 5 6),(14302,.nested 6 7),(19555,.nested 7 8),(1180,.late 1 6),(29697,.late 1 9)],0x10000001f4c6c89e10000001d799155510000001be24ba6110000001be24ba611000000188b3831e10000001b9e74b1c1000000183b1badc1000000183b1badc100000014e950a481000000176cc774a10000001344d0b54100000011d8bd39110000000ed8fe290100000011008892410000000d9a032f810000000b5599f60100000006ccf9b2810000000c77f9be010000000a338a7401000000078e8c8ae100000005aae6df2100000005aacb67e100000002445474010000000e5b75a4a10000000b55a91f41000000091160fc4100000006cd05d38100000005aac6d401000000024450ca81000000078e83452100000005aadf250100000003669702010000000244643e8100000002444e4581000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,31],⟨[0],[1]⟩⟩,[(26261,.vote 6 7),(12723,.vote 7 8),(7203,.both 5 6),(11524,.nested 6 7),(17938,.both 7 8),(24351,.late 1 9)],0x1000000185150640100000016d635e4910000001593d474310000001593d4743100000012e1e531b100000015aa3696a100000012f18689a100000012f18689a10000001047fc1411000000116053e7310000000eb0955d310000000dc2c4c1410000000b9c163b710000000c8c6182b10000000a5e7e532100000008a42001c1000000052f3f53c100000009b039304100000007c6de008100000005a2a691910000000451fd7ca100000004520fcc2100000001ba658f4100000008a431e7d1000000052f4da5610000000452221ba100000001ba74354100000004520f62b100000001ba653ae100000001ba73e0e1000000000000000,0x34000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,39],⟨[0],[1]⟩⟩,[(14552,.vote 3 4),(26025,.vote 6 7),(8829,.vote 7 8),(605,.successor 5),(7854,.nested 6 7),(16461,.both 7 8),(25674,.late 1 9)],0x10000001aba7299c100000019a256d1b1000000184e718571000000184e71857100000016664881c100000016844ddec100000013a5c3e0c100000013a5c3e0c100000010d88909c1000000118e1e25e10000000e437a72d1000000134a43bf110000000fbf9ebd21000000107533d9410000000d2a9100a100000007ae330cb100000006954b4f6100000009825b997100000007509668410000000750928b31000000057c6e9c21000000034aaeaf910000000231c8a7210000000bbf486231000000081160743100000008c6f590510000000695370b410000000231ba0121000000034aa48d810000000231c30901000000000000000,0x4800000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,47],⟨[0],[1]⟩⟩,[(21547,.vote 1 2),(26744,.vote 6 7),(8930,.vote 7 8),(512,.successor 5),(6641,.nested 6 7),(13919,.both 7 8),(21708,.late 1 9)],0x100000017e3fe1c81000000144c98bc51000000132d34d8d1000000132d34d8d100000010e07636f10000001576ebf881000000109cc7b081000000109cc7b0810000000e3e5b8c810000000ed7e5a6610000000c0f6875710000000fa99a72d10000000d50b34ea10000000dafb360210000000b21c73361000000067e6e13910000000590dac921000000081e374dd1000000062f4672810000000643d84fe100000004a36ad15100000002c874093100000001daeeb66100000006d26fd0510000000590fb104100000001dafd5c6100000001db005781000000000000000,0x44000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,55],⟨[0],[1]⟩⟩,[(30318,.vote 3 4),(24504,.vote 6 7),(6639,.vote 7 8),(8564,.nested 6 7),(19269,.late 1 8),(10705,.late 1 9)],0x10000001f506851410000001e435cf7c10000001cb68a48010000001cb68a4801000000195cfa2601000000195cfa260100000016036a040100000016036a040100000012a9d9e20100000013245c30010000000f8d8ae70100000017fffd5401000000114cdd10010000001161481d010000000e308e1501000000085fe855010000000718470a810000000a5e5c9a0100000007f9d1140100000007f9d1140100000005fb5ccf010000000396d1490100000002648b860100000009922e1801000000072da2920100000002648b86010000000396d1490100000002648b8601000000000000000,0x48000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,63],⟨[0],[1]⟩⟩,[(23240,.vote 1 2),(26544,.vote 6 7),(8803,.vote 7 8),(495,.successor 5),(6429,.nested 6 7),(13474,.both 7 8),(21015,.late 1 9)],0x10000001720b43d4100000013a6a549c100000012906e166100000012906e16610000001056747ff100000014c775c8410000001014f8de410000001014f8de410000000dc9e3e6410000000e5e8685010000000baccd43a10000000f1b9c14710000000cab5e74c10000000d400113810000000ac6f041c100000006495ac0e1000000056378c7c100000007dbf016a100000005fcc79dc10000000610c62211000000047d99e4f100000002b1bebfa100000001cbd7cf41000000056368d40100000001cbc9294100000001cbd68181000000000000000,0x110000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,95],⟨[0],[1]⟩⟩,[(33792,.vote 1 2),(6954,.vote 3 4),(6318,.vote 5 6),(24447,.vote 6 7),(11154,.vote 7 8),(4140,.wait 5 6 5),(4528,.late 1 8),(8668,.late 1 9)],0x100000010aced0a010000000e688b9d810000000db9d842010000000db9d842010000000c39866c410000000f5729fe810000000c641536810000000c641536810000000af5a70d010000000af5a70d0100000009f28eed0100000009f28a100100000007ec59d00100000007ec59d00100000006e941b001000000075fba084100000004e31170010000000482d7a10100000004014b9101000000027ca2840100000001fb16740100000003afe00e4100000001effca8010000000287c26441000000010318200100000001031cfd01000000000000000,0x4000000000041000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,127],⟨[0],[1]⟩⟩,[(36532,.vote 1 2),(23776,.vote 3 4),(19586,.vote 6 7),(8202,.vote 7 8),(5952,.late 1 8),(5952,.late 1 9)],0x10000000df80cc0010000000d4111d0010000000ca37940010000000ca37940010000000b4ee5c0010000000ca379400100000009fa52400100000009fa52400100000008a5bec00100000008a5bec00100000007512b40010000000aa49c000100000007fb75000100000007fb75000100000006a6e1800100000004a804400100000003fdba8001000000035370c00100000002a927000100000002a927000100000001fedd400100000001fedd400100000001549380010000000154938001000000000000000,0x80000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,151],⟨[0],[1]⟩⟩,[(18104,.nested 6 7),(9052,.successor 7),(28807,.late 1 6),(6178,.late 1 7),(37859,.late 1 9)],0x10000003f5d40c9a10000003afd8b612100000037392b65a100000037392b65a10000002f151601a100000038bd90ec0100000030997b880100000030997b880100000028756624010000002bffd40a010000002369fec6810000001ecceb39a100000018de0626010000001be6f91301000000157695c50100000015767fcc0100000009a8864f01000000236a1869010000001cf9a8e60100000015769aa7010000001018f228810000001018dfd9010000000670598a0100000015769aa7010000001018f2288100000009a89c480100000006706830010000000670598a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,159],⟨[0],[1]⟩⟩,[(17346,.nested 6 7),(8673,.successor 7),(28997,.late 1 6),(7315,.late 1 7),(37670,.late 1 9)],0x10000004074f8a8410000003c03c527010000003830544e410000003830544e410000002febaff441000000396edf8c01000000312a3b3201000000312a3b320100000028e596d8010000002c4a112a8100000023a5c13cc10000001f62674041000000192d9baf010000001c84a2a581000000159ac82081000000159abd240100000009b8d51d010000002613fc77710000001d2a8a538100000016af536a4100000010341702c100000010340ddb01000000067b38be0100000010341702c1000000067b401101000000067b38be01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,183],⟨[0],[1]⟩⟩,[(11715,.nested 6 7),(5857,.successor 7),(30964,.late 1 7),(51464,.late 1 9)],0x10000004ce3246e1100000048050fd10100000043c1ce1f8100000043c1ce1f810000003ab56a3661000000436e0489c10000003a37bbd5c10000003a37bbd5c100000031017321c100000032f82ca44100000028c6872f010000003413a3fbd10000002a35c3a2810000002c2c83dbc100000021fad7afc100000014633c44810000000f4a6c49010000002c2c9763c100000021fae8c6c100000021faec7041000000197c2ff4a10000000f4a7aef010000000a31a74a010000000f4a8b69c10000000a31b24681000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23,191],⟨[0],[1]⟩⟩,[(11215,.nested 6 7),(5608,.successor 7),(31775,.late 1 7),(51402,.late 1 9)],0x10000004d6be288910000004881664a2100000044343a1d8100000044343a1d810000003b109fd26100000043e4019dc10000003a984b12c10000003a984b12c1000000314c9487c1000000332de7864100000028f1877c0100000034c8e80bf10000002a799bcc810000002d099b3941000000221e8ec0c10000001478c767810000000f5a9678010000002d0986b741000000221e7da9c100000023d33681610000001996ddca210000000f5a87d2010000000a3c5a8c010000000a3c56e281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,223],⟨[0],[1]⟩⟩,[(22821,.gap 5 7),(15768,.late 1 6),(61411,.late 1 9)],0x100000040f817eb010000003c55c007e10000003857fc0a010000003857fc0a010000002fb7e029010000003be426848100000033440aa38100000033440aa3810000002aa3eec2810000002bea63c2010000002653dd28810000001e77a867010000001963b700810000001aaa2c00010000001513a566810000002026ecb3010000000f7d1ecd010000002fb1cf0f41000000261a6406010000001b73ee64010000001496f2cb010000001bf08eb0010000000db9f7320100000008a0148e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,23,255],⟨[0],[1]⟩⟩,[(8516,.successor 0),(12659,.nested 6 7),(78825,.late 1 9)],0x10000004e3d7abe710000004ce2c2039100000045f44452f100000047db8e6af10000003f474a818100000047236192310000003e542e07310000003e542e07310000003584fa7c3100000037916163410000002d1ba3adc1000000363346adc10000002c93d2b2610000002e49741541000000241f2a79a10000001fb35cf5810000001799400f010000003287fbf04100000027a89bb021000000288af7fdc10000001df70bd7810000001a6d9aa101000000119e671601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,1],⟨[0],[]⟩⟩,[(22880,.height 8),(12708,.vote 6 7),(30660,.vote 7 8),(7123,.both 5 6),(11396,.nested 6 7),(15234,.nested 7 8)],0x10000001976d95911000000188e8bfe11000000166ce82791000000166ce82791000000136728e69100000016b001222100000013b470b8a100000013b470b8a100000010c7dad59100000010c7dad5910000000e86e465310000000e40226a710000000c105c69f10000000c105c69f10000000a4113a2e1000000088b9cd15100000005208d2f0100000007b0ca91a10000000445bc78110000000445cec79100000001b581f4010000000ffc52dee10000000ddb836f610000000ddb836f610000000bb6601c910000000e24775e210000000c03a7eea10000000c03a7eea100000009f1d3059100000009f1d30591000000088b9d8f31000000076a1a9a7100000006151593f100000006151593f100000005208dc6e10000000445d7ef5100000001b58947010000000445c65db100000001b57b38e100000001b589dee1000000000000000,0x2200000000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,2],⟨[0],[1]⟩⟩,[(3383,.vote 7 8),(6518,.gap 5 7),(27200,.nested 6 7),(30769,.nested 7 8),(32130,.late 1 9)],0x10000001ce5ee29b10000001d70c56e210000001aeb53fe2100000018e9d0a4610000001678011f6100000018c522b0410000001678011f6100000014bfd9ade10000001204ae40a10000001204ae40a10000000e53e811e100000011511562810000000d983dc5c10000000d983dc5c10000000aa1f2d90100000003e828f46100000001ab2a3f810000000b6d0d7a0100000008353fec010000000210b79001000000004de086010000001bc4728d210000001965f1602100000015198ec46100000015198ec46100000010cd2c28a100000010cd2c28a10000000d43563ce10000001019934a810000000c87abf0c10000000c87abf0c100000009b8514701000000032577a561000000010f6933810000000a836be80100000007997ee0010000000174f68401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,3],⟨[0],[1]⟩⟩,[(5387,.gap 5 7),(28095,.nested 6 7),(32404,.nested 7 8),(34115,.late 1 9)],0x10000001ee9db92210000001da843db210000001ccc6427410000001aaf975441000000181494ef410000001a88f669c1000000181494ef41000000164509f141000000135cc5b741000000135cc5b7410000000f6de9fa8100000013955d05410000000f77ad5e410000000f77ad5e410000000c22f13281000000046c6494010000000255aaee010000000b67b78281000000089d51c48100000001f80e16010000000061e77a010000001ae2dec541000000165c034a41000000165c034a4100000011d527cf4100000011d527cf410000000e173fcf81000000120dbf1d410000000e210333410000000e210333410000000afd3ac4810000000377a1e3010000000191dbfa010000000a4201148100000007d982d08100000001343f2201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,5],⟨[0],[1]⟩⟩,[(7487,.vote 6 7),(6237,.gap 5 7),(23683,.nested 6 7),(30516,.nested 7 8),(32077,.late 1 9)],0x10000001dbf9144210000001b6e76586100000019c5cc41410000001bc316ac410000001753173e4100000019a16b82c1000000159e8e50410000001753173e4100000012e317d04100000012e317d0410000000f1c7d40810000001228e5cc410000000e6b5785410000000e6b5785410000000b572e1c8100000004e9b4a801000000028947d2010000000a73abec810000000750951a81000000021786ba0100000000595236010000001a047b9e4100000015c1254b4100000015c1254b41000000117dcef841000000117dcef8410000000de3dd838100000010c39cf4410000000d32b7c8410000000d32b7c8410000000a4b377a81000000040a67210100000001d6a366010000000967b54a81000000069df0ae810000000164e24e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,7],⟨[0],[1]⟩⟩,[(8973,.vote 6 7),(13290,.vote 6 8),(4203,.vote 7 8),(10357,.nested 6 7),(18642,.nested 7 8),(12946,.late 1 6),(31589,.late 1 9)],0x10000002a605ce34100000027b29ff071000000256507b111000000256507b11100000020ee182041000000256a52b47100000020702a9f7100000020702a9f710000001bfb590ff10000001bfb590ff100000017350cd04100000017c93806e100000013bc1cc26100000013bc1cc2610000000ff915b9a10000000db9e88c0100000007f0595f410000000e780a8ee100000008ae74f981000000073c02fd8100000002e4d55201000000150d131e7100000011a6abc90100000011a6abc9010000000e77d3a0610000000d999602c10000000afee567410000000afee5674100000008ae490781000000073be7864100000002e4bf5901000000073bf541e100000002e4ca558100000002e4c6ac01000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,9],⟨[0],[1]⟩⟩,[(16666,.vote 6 7),(17880,.vote 7 8),(9219,.nested 6 7),(16594,.nested 7 8),(11524,.late 1 6),(28118,.late 1 9)],0x10000002693e71d2100000023df50ae8100000021d27f984100000021d27f98410000001cff2ca44100000023cda15e010000001ee8c62a810000001ee8c62a810000001a03eaf70100000018eef9bf8100000015e4e228a1000000154005438100000012cd97a9c100000011e0369ec10000000f746140810000000ce101d04100000007ba3275010000000b97512dc1000000067080e8210000000670857c01000000029368980100000016ec96660100000013516f7e8100000013516f7e810000000fb64897010000000ce0f414a100000009c9a995c100000007ba27788100000006707c54410000000293614501000000067080e821000000029364ee810000000293689801000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,11],⟨[0],[1]⟩⟩,[(17408,.vote 6 7),(19041,.vote 7 8),(602,.both 5 6),(9240,.nested 6 7),(16186,.nested 7 8),(10347,.late 1 6),(27178,.late 1 9)],0x100000024747ceac10000002214ae99110000002023e45cf10000002004516c010000001b91e667c100000020ee6e3c010000001d6a7d1a410000001c82f2334100000018c6626ae100000017b8405d6100000014e2667aa1000000143153256100000011e6a2e2a100000010ff17fba10000000ebde004410000000c48f61d11000000075eee33010000000b0e7b23c100000006246f95d1000000062481e5510000000274f7a001000000125c22ca410000000ef283eae10000000c4903caa1000000094d4032a1000000075ef9244100000006248b0d110000000274fef3010000000624866b210000000274fb3e41000000027509e441000000000000000,0x20000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,13],⟨[0],[1]⟩⟩,[(17335,.vote 6 7),(18839,.vote 7 8),(1146,.both 5 6),(9540,.nested 6 7),(16322,.nested 7 8),(9633,.late 1 6),(27186,.late 1 9)],0x100000023e2bde1c1000000216e3525f10000001f86c3a9110000001fa69a84610000001b2a0aef4100000020706b8b010000001c18a5e5410000001d0222d841000000187266e2e10000001761ffc76100000014a3a4382100000013e2a56d6100000011a8c07ba100000010bf4388a10000000e91a48a410000000c240d94110000000748d7e7010000000aed4304c100000006120d7b5100000006120d7b51000000026da4a0010000001214be08410000000ebbd462e10000000c23e408210000000929004ba10000000748b6aa410000000611f20411000000026d8ea7010000000611ff66a1000000026d995c41000000026d995c41000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,15],⟨[0],[1]⟩⟩,[(17136,.vote 6 7),(18450,.vote 7 8),(2541,.both 5 6),(10293,.nested 6 7),(16643,.nested 7 8),(7783,.late 1 6),(27154,.late 1 9)],0x100000022416a50a1000000200368ec810000001e34e1d5e10000001e34e1d5e10000001a11f590e10000001ee171aa210000001af9e36f210000001af9e36f21000000178eb757f10000001678f4c6b100000013f84bbf71000000130e93cf310000001100f42d910000001012dfb1110000000e18b1e1a10000000bbf2fb981000000070c5184810000000a9290d7a100000005dfaedfc100000005df97fc61000000025971ba010000000e28f06ff10000000bbf3db47100000008c7e62291000000070c5cb3a100000005df93688100000002596e108100000005dfaa8b3100000002598092a100000002596e4321000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,23],⟨[0],[1]⟩⟩,[(15169,.vote 6 7),(15151,.vote 7 8),(8764,.both 5 6),(14022,.nested 6 7),(18744,.nested 7 8),(28151,.late 1 9)],0x10000001cacaffa210000001af3daf1a1000000197f2ab241000000197f2ab241000000165dfd70f100000019a5084a81000000167fa03581000000167fa03581000000136ca60d4100000014a5790f4100000011df97770100000010395da0410000000dcbaa5a410000000ed7ccee410000000c9dc9fc810000000a8384b2e1000000064ee034010000000976620f010000000541ba9aa10000000541c3c261000000021a45da010000000c3c61a7410000000a83a2fc01000000077bd87341000000064ef86e810000000541d611e1000000021a5480010000000541cfbc01000000021a4f6e81000000021a56c181000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,31],⟨[0],[1]⟩⟩,[(27914,.vote 6 7),(14535,.vote 7 8),(7238,.both 5 6),(11581,.nested 6 7),(15481,.nested 7 8),(23251,.late 1 9)],0x1000000178773b0310000001610913b6100000014dcbfde8100000014dcbfde810000001234272d31000000152e59c7010000001295225e010000001295225e01000000100b2363e1000000100b2363e10000000ec32d88010000000d2f2608e10000000b650351e10000000b650351e10000000a6ba90a4100000008af083f110000000535d2bd8100000007d0bbcd810000000457865911000000045781c53100000001bc9a5c0100000008af1146010000000535d9f641000000045786591100000001bc9e0581000000045786384100000001bc9deb4100000001bc9a41c1000000000000000,0x1a0000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,39],⟨[0],[1]⟩⟩,[(44741,.vote 1 2),(11269,.vote 6 7),(11868,.vote 7 8),(4809,.nested 6 7),(10080,.both 7 8),(17234,.late 1 9)],0x1000000131fa954c10000001029aef2010000000f458628c10000000f458628c10000000d587492c1000000113297bec10000000d587492c10000000d587492c10000000b6b62fcc10000000b6b62fcc100000009b5e94f810000000d2027aec10000000b1de3bac10000000b1de3bac1000000095337af81000000056c96520100000004df7ff601000000050eb24f4100000003e2a4d861000000027b3ac00100000001c3bfa8010000000611290ec100000004f0c4eec100000004f0c4eec10000000407f8b781000000015800a6010000000157f76b81000000000000000,0x400032800000400000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,47],⟨[0],[1]⟩⟩,[(45425,.vote 1 2),(12456,.vote 6 7),(9379,.vote 7 8),(4830,.nested 6 7),(10124,.both 7 8),(17787,.late 1 9)],0x100000013d90fa18100000010cac2dd610000000fdf47df810000000fdf47df810000000de263fe8100000011dc2bc0810000000de263fe810000000de263fe810000000be5801d810000000be5801d810000000a207248c10000000d66f3bf610000000b89fef3010000000b5f6ad78100000009afa7108100000005b6fe6e41000000051b9f1a810000000546781b81000000040928c82100000002a70284c100000001e10f158100000004f64a27c1000000040c79d001000000015980ef81000000015977f101000000000000000,0x44001100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,55],⟨[0],[1]⟩⟩,[(44964,.vote 1 2),(13183,.vote 6 7),(10578,.vote 7 8),(4479,.nested 6 7),(9387,.both 7 8),(17409,.late 1 9)],0x100000013a1eaba0100000010a43df7a10000000fbdc414010000000fbdc414010000000dcbb0c10100000011afd767010000000dcbb0c1010000000dcbb0c1010000000bd99d6e010000000bd99d6e010000000a1b50b4310000000d3f01bdb10000000b430fc3c10000000b6a8a5fa100000009988057e100000005cf9cdbd1000000052551e3a1000000054467b80100000003ff94a47100000002c445f3f100000001f2805fe10000000499c9101100000003c0ff384100000001405123e100000001405cf081000000000000000,0x440008800000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,63],⟨[0],[1]⟩⟩,[(44732,.vote 1 2),(13605,.vote 6 7),(10879,.vote 7 8),(4366,.nested 6 7),(9151,.both 7 8),(17268,.late 1 9)],0x100000013896fe0410000001091f6acc10000000fad5aa8410000000fad5aa8410000000dbf500c41000000119b6544410000000dbf500c410000000dbf500c410000000bd14570410000000bd14570410000000a15b378f10000000d240e66010000000b3603ca010000000b3603ca01000000098db014e100000005d4acf79100000005262d0f21000000054195f4c100000003fb082a3100000002cbee4f3100000001f6f1e26100000003a8da6dc10000000138494a61000000013847d901000000000000000,0x22001100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,95],⟨[0],[1]⟩⟩,[(49823,.vote 1 2),(22483,.vote 5 6),(7881,.vote 7 8),(332,.both 5 6),(356,.late 1 8),(19125,.late 1 9)],0x100000017b5c1baf1000000145cf3bf91000000135b0b84f1000000135b0b84f1000000112d630f41000000158b11814100000011305b4b4100000011305b4b410000000f03b2ea010000000f03b2ea010000000cd9f9ff210000000d08cead010000000ae4f336010000000ae4f3360100000008c1ca78c100000006f696d8c100000006c39b04010000000aa10b7d810000000657e93881000000046f20d5010000000446575e010000000032f4786100000000145ed801000000001464bb81000000000000000,0x10000000000008,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,1],⟨[0],[]⟩⟩,[(47563,.height 9),(5207,.wait 7 8 7),(47229,.nested 8 9)],0x100000036a4d264010000003400d7b5f10000003001dcc6b10000003001dcc6b1000000295ea1799100000030038e62810000002960f5afc10000002960f5afc100000022be5cfd0100000022be5cfd010000001c2e65fbc100000022b50c24410000001c127371810000001c12737181000000157dd403e1000000157dd403e10000000ecd420c0100000018499a8b01000000123bfb0d41000000123bfb0d410000000c2e5b8f81000000016c1e1c4100000000131c9401000000363226ec010000002f98bf98b10000002f98bf98b100000028ff1295910000002f9a713481000000290166cbc1000000290166cbc100000022685c630100000022685c63010000001be1f3abc1000000225f0b8a410000001bc60121810000001bc6012181000000153aeffde1000000153aeffde10000000e93ec5001000000181044cf01000000120c339b41000000120c339b410000000c082267810000000145e4f441000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,2],⟨[0],[1]⟩⟩,[(6284,.wait 7 8 7),(46529,.nested 8 9),(47187,.late 1 10)],0x100000032eba6965100000033c0dc7f6100000030035b0dc10000002d0efd2ea1000000296fc1c3c10000002cc5657d610000002972914b8100000026d8f7020100000022dfbc3dc100000022dfbc3dc10000001c63636e0100000022d47e1ec10000001c41a911010000001c41a9110100000015bfb131c100000015bfb131c10000000f1bfef58100000017a1d5530100000011c2c9a94100000011c2c9a9410000000be3bdff8100000001d49a7d010000000025a6ac0100000032def477610000002f34465bc100000028b38067c100000028b64fef8100000022364e37c100000022364e37c10000001bccc8be01000000222b1018c10000001bab0e61010000001bab0e6101000000153be9d7c1000000153be9d7c10000000eab0af1810000001730e14f010000001164a8fb410000001164a8fb410000000b9870a78100000001894d2501000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,3],⟨[0],[1]⟩⟩,[(6324,.wait 7 8 7),(45871,.nested 8 9),(47805,.late 1 10)],0x100000033f58894b10000003223c5f07100000030f2fb72910000002e094fd5b10000002a526760410000002dc0cd4ca10000002a553b7c8100000027c50ade0100000023b56ce64100000023b56ce6410000001d2c3f320100000023aa1c75410000001d0a4ddf010000001d0a4ddf01000000167b77f241000000167b77f2410000000fcab0b281000000181a2afd01000000122f4ac2c1000000122f4ac2c10000000c446a88810000000269223301000000006eaa14010000002e92540491000000282914fc41000000282be9188100000021c36f8c4100000021c36f8c410000001b7196e20100000021b81f1b410000001b4fa58f010000001b4fa58f0100000014f824ac4100000014f824ac410000000e7eb2768100000016ce2cc101000000111aa190c1000000111aa190c10000000b67166081000000018bce0b01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,5],⟨[0],[1]⟩⟩,[(6343,.wait 7 8 7),(45855,.nested 8 9),(47801,.late 1 10)],0x100000033f6b80b6100000030837eb9010000002e0aa97a6100000030f41281c10000002a53b86f910000002dc22f2ee100000027c698b2410000002a568eb8c100000023b6faba8100000023b6faba810000001d2e1905c100000023aba195c10000001d0c0d97810000001d0c0d9781000000167d7f5061000000167d7f50610000000fcce59b010000001817c3c101000000122da947c1000000122da947c10000000c438ece81000000026bb23041000000006f59dc010000002e8fa447c10000002826f723910000002829cd6cc100000021c1e65c8100000021c1e65c810000001b70b195c100000021b68d37c10000001b4ea627810000001b4ea6278100000014f7c4ce6100000014f7c4ce610000000e7ed8070100000016c9b62d01000000111748a1c1000000111748a1c10000000b64db1681000000018cfe7841000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,7],⟨[0],[1]⟩⟩,[(7668,.wait 7 8 7),(44910,.nested 8 9),(47422,.late 1 10)],0x10000003356c9da4100000030af6027310000002e3b8f66710000002e3b8f66710000002a86b299c10000002d54705f010000002807af45010000002807af450100000023fc26d58100000023fc26d5810000001d899d130100000023ee6ed4810000001d607510010000001d6075100100000016e70f4d0100000016e70f4d010000001044818701000000175a1b820100000011a783d98100000011a783d9810000000bf4ec310100000002ff65fb01000000008fbce00100000027b80239c1000000217554e581000000217554e5810000001b4aa9930100000021679ce4810000001b218190010000001b2181900100000014effa3d0100000014effa3d010000000e954ae70100000015aae4e20100000010402ba98100000010402ba9810000000ad572710100000001dfec3b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,9],⟨[0],[1]⟩⟩,[(7695,.wait 7 8 7),(44870,.nested 8 9),(47435,.late 1 10)],0x100000032d6da9b810000002f5aa093410000002ce6a3c3610000002ce6a3c36100000026f475cea10000003120a6fbc10000002a92973e410000002a92973e4100000024048780c10000002117ae2e410000001d920080c100000020d46c92c10000001d68b364810000001ae6d48b8100000016ef4a352100000016ef4a3521000000104c93e981000000175a64c00100000011a87cdf8100000011a87cdf810000000bf694ff0100000003072752410000000092c53e010000002df96a26c100000027b4bd084100000027b4bd084100000021700fe9c10000001b46eb88c10000001b1d9e6c8100000014ed97dc2100000014ed97dc210000000e94442f8100000015a215060100000010398fc48100000010398fc4810000000ad10a830100000001e19cd641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,11],⟨[0],[1]⟩⟩,[(7722,.wait 7 8 7),(44921,.nested 8 9),(47357,.late 1 10)],0x1000000322fecf9a10000002f3e694cf10000002ccb74d7d10000002c73d4426100000026db5194710000002de37466e10000002a7a82960100000027f7e8f88100000023ee50c04100000021009d88810000001d7dc0638100000020bd3ffee10000001d544e2e010000001ad1b4908100000016dcd5730100000016dcd57301000000103bea828100000017487477010000001199303f410000001199303f410000000be9ec078100000002fa14a181000000008b63980100000027c1909e01000000217b1094410000001b503203810000001b26bfce0100000014f4f8df0100000014f4f8df010000000e99bfba8100000015a649af01000000103cb74341000000103cb743410000000ad324d78100000001e34d7181000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,13],⟨[0],[1]⟩⟩,[(7721,.wait 7 8 7),(44932,.nested 8 9),(47347,.late 1 10)],0x1000000322b74d3610000002ee270df910000002c6f9e4eb10000002cc744626100000026d76018510000002ddf55414100000027f408fec10000002a76cae4c100000023eace28c100000020fcebf1c10000001d7a71fb4100000020b98b82010000001d510125810000001ace3f3f8100000016d9bcd46100000016d9bcd461000000103907ad81000000174689be010000001197734d010000001197734d010000000be85cdc0100000002f79d5fc1000000008a2ffa0100000027c3db02c1000000217cf643c10000001b51b213410000001b28413d8100000014f614e96100000014f614e9610000000e9a77bf8100000015a7f9d001000000103dfb5c01000000103dfb5c010000000ad3fce80100000001e33d6bc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,15],⟨[0],[1]⟩⟩,[(7736,.wait 7 8 7),(44958,.nested 8 9),(47307,.late 1 10)],0x100000031d79306c10000002ed403a2610000002c61b8a2810000002c61b8a28100000026ca938fd10000002d30dea70100000027e767d60100000027e767d60100000023df81938100000020f13047010000001d7028800100000020adc109410000001d46a30e010000001ac381f10100000016d05e678100000016d05e67810000001030944f01000000173d360c01000000118f82d481000000118f82d4810000000be1cf9d0100000002f1001e010000000086692e010000002182a844810000001b5683c8010000001b2cfe560100000014f9ee468100000014f9ee46810000000e9d58c50100000015a9fa8201000000103f7be181000000103f7be1810000000ad4fd410100000001e42dc201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,23],⟨[0],[1]⟩⟩,[(9074,.wait 7 8 7),(43221,.nested 8 9),(47706,.late 1 10)],0x10000003275b054e10000002fadd55d310000002d364216f10000002d364216f10000002806ea0cf10000002cd229b6e1000000277d4888e1000000277d4888e10000002228675ae100000024f9bb63a10000001e902e1ee100000021e4a563c10000001bf53233e10000001e5f7a3b6100000017edcefb6100000017edcefb61000000114b6fd7e1000000171a472d010000001193ddf1410000001193ddf1410000000c0d74b5810000000406b190e10000000100a23e0100000020a96007410000001ac023e1810000001a8f6ffe01000000149e15dd01000000149e15dd010000000e7c07d88100000014186073010000000f124856410000000f124856410000000a0c3039810000000237ebcf81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,31],⟨[0],[1]⟩⟩,[(9135,.wait 7 8 7),(43266,.nested 8 9),(47599,.late 1 10)],0x100000031e9f0a9310000002f059b12a10000002c8f7270410000002c8f727041000000272e72aa610000002cb7eddd5100000027661c605100000027661c605100000022144ae35100000022144ae3510000001e7fc715d10000002135a40b910000001be3d28e910000001be3d28e9100000017dffb553100000017dffb553100000011402f949100000016ffa45401000000117db72a81000000117db72a810000000bfbca0101000000040098135100000000f7efae010000001acb0cd4c100000014a738eb2100000014a738eb210000000e836501810000001417d54a010000000f11dff7810000000f11dff7810000000a0beaa501000000023bbd2e41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,39],⟨[0],[1]⟩⟩,[(8276,.wait 7 8 7),(43632,.nested 8 9),(48092,.late 1 10)],0x100000031c84c06210000002efccce6b10000002c801d69310000002c801d69310000002749bd15810000002c1152bdc100000026b16669c100000026b16669c100000021517a15c100000021517a15c10000001b732069c100000024eae958c10000001e52e870c10000001e52e870c100000017d11d3e410000001560f416410000001122e6a0c1000000149fe746010000001200e10c010000000f90b7e4010000000c55a7600100000003c67965c100000000ff34080100000020ac67c2010000001a9400de010000001a9400de010000001491cfaf810000000e633316010000000f82def8010000000a573f50010000000205f9e301000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,47],⟨[0],[1]⟩⟩,[(33016,.vote 8 9),(14885,.nested 8 9),(18607,.late 1 8),(33492,.late 1 10)],0x100000036595a8e01000000333f4b28a1000000308d8f4dc1000000308d8f4dc10000002ac715ded1000000306ec905c10000002a9c388cc10000002a9c388cc100000024c9a813c100000024ac9ed3d10000001e8427934100000025c6ec87e100000020940eee810000001fbf206f010000001a570735c1000000195e9ba10100000014cb73a66100000013c14149a100000010a2bd6d410000000fcdceedc10000000c7a0f71810000000a65c0b1010000000428b37a0100000012059ac3810000000ddcecc7c10000000a65b2f561000000063cfcbc410000000428a87d810000000428b37a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,55],⟨[0],[1]⟩⟩,[(23959,.vote 8 9),(20061,.nested 8 9),(10844,.late 1 8),(38021,.late 1 10),(7116,.slope 7 8)],0x100000032462f5bc10000002f6231c0410000002cdb4670a10000002cdb4670a100000027791c0bd10000002ca8b04ca10000002732a659a10000002732a659a100000021bc9c66a100000021e3be6f210000001c0113478100000022bdadebe10000001cffe594010000001e1edf27810000001819586ac100000016ca8a940100000012157069e100000012abb50aa1000000100ebd3e410000000eefc3aac10000000c0b0d79810000000a0932d8010000000403adf0010000001011fe5f810000000c0e4e9ac1000000080c3d91e100000006058a66410000000403b199810000000403adf001000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,63],⟨[0],[1]⟩⟩,[(26251,.vote 8 9),(19704,.nested 8 9),(9711,.late 1 8),(36874,.late 1 10),(7459,.slope 7 8)],0x10000002fccde61010000002d06ae3d610000002a9df236c10000002a9df236c10000002573a5c7610000002a83323051000000254e637551000000254e637551000000201994ba51000000201994ba510000001aa391efc1000000208f134c010000001b5a4491010000001b5a44910100000016b264f001000000159886bc0100000010f0a71b0100000011d027e7010000000f59fca9010000000e401e75010000000b837baa010000000998302e0100000003d679ac010000000b2ef7ec01000000075876ed0100000005c1cc7b0100000003d688520100000003d679ac01000000000000000,0x1000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,127,95],⟨[0],[1]⟩⟩,[(39579,.vote 5 6),(11097,.vote 8 9),(12521,.nested 8 9),(8632,.late 1 8),(24662,.late 1 10),(3510,.slope 7 8)],0x100000023d059f3e100000021d5170e31000000201c505b71000000201c505b710000001c6ba8f8410000002007429ec10000001c4eb614c10000001c4eb614c10000001896298ac10000001896298ac100000014a3b739c10000001728b9e80100000013702d5e0100000013702d5e010000000fb7a0d4010000001088984fc10000000c969a44610000000ee216b0c10000000a27c2f0c10000000adae03641000000082427b38100000006c8db028100000002b6b6ae0100000008647445c100000005cdd19161000000041217834100000002b6ba578100000002b6c55401000000000000000,0x40000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,127],⟨[0],[1]⟩⟩,[(71053,.vote 1 2),(4706,.vote 8 9),(8080,.late 1 8),(8080,.late 1 9),(8080,.late 1 10)],0x10000001b6b2e82e1000000174bd89691000000160aef5891000000160aef58910000001359a8292100000018b5ab72e1000000134aa552e1000000134aa552e100000010952242e100000010952242e10000000dc55a3c0100000010d13d1d010000000e1bba0d010000000e1bba0d010000000b6636fd010000000b6636fd0100000008ea7ed90100000008ea7ed901000000071c277901000000071c277901000000054dd019010000000483da700100000001ce5760010000000483da700100000001ce57600100000001ce576001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,159],⟨[0],[1]⟩⟩,[(14975,.vote 6 7),(14253,.vote 8 9),(35386,.late 1 9),(35386,.late 1 10)],0x10000004b23a14a0100000046e3c55281000000433ad3ae01000000433ad3ae010000003b52061201000000433ad3ae010000003b520612010000003b52061201000000336938760100000033693876010000002b806ada0100000033693876010000002b806ada010000002b806ada0100000023979d3e0100000023979d3e010000001baecfa2010000002435d257410000001d8ce836010000001d8ce836010000001629ae28810000000bdd346a0100000007e8cd9c010000000fd19b38010000000bdd346a010000000bdd346a0100000007e8cd9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,191],⟨[0],[1]⟩⟩,[(27159,.vote 6 7),(36421,.late 1 9),(36421,.late 1 10)],0x10000004d56400d0100000048f69283410000004532394f010000004532394f010000003d0e3291010000004532394f010000003d0e3291010000003d0e32910100000034ea2bd30100000034ea2bd3010000002cc625150100000034ea2bd3010000002cc62515010000002cc625150100000024a21e570100000023d1b744010000001b22c1240100000023d1b744010000001b22c124010000001c7e179901000000145a10db010000000c360a1d01000000082406be010000000c360a1d01000000082406be01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,223],⟨[0],[1]⟩⟩,[(21355,.vote 6 7),(12227,.vote 8 9),(33209,.late 1 9),(33209,.late 1 10)],0x1000000468439a10100000042874ae8410000003f17fdab010000003f17fdab0100000037abc1b5010000003f17fdab0100000037abc1b50100000037abc1b501000000303f85bf01000000303f85bf0100000028d349c901000000303f85bf0100000028d349c90100000028d349c90100000021670dd30100000021670dd30100000019fad1dd01000000231eb3a1010000001c078bb2810000001b79bfa601000000149b4fbc810000000b2259f101000000076c3bf6010000000b2259f101000000076c3bf601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,255],⟨[0],[1]⟩⟩,[(33342,.vote 6 7),(33329,.late 1 9),(33329,.late 1 10)],0x100000046c574d90100000042c4d5b6410000003f525b13010000003f525b130100000037df414d010000003f525b130100000037df414d0100000037df414d01000000306c278701000000306c27870100000028f90dc101000000306c27870100000028f90dc10100000028f90dc1010000002185f3fb0100000020c73e340100000018d50094010000002185f3fb010000001a12da35010000001a12da3501000000129fc06f010000000b2ca6a901000000077319c601000000077319c601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,383],⟨[0],[1]⟩⟩,[(56039,.vote 7 8),(95,.wait 7 8 7),(43866,.late 1 10)],0x100000035e2900a21000000334048c26100000030fb8bdc2100000030fb8bdc210000002c1487ae2100000030fb8bdc210000002c1487ae210000002c1487ae21000000272d838021000000272d8380210000002246c0964100000027303b4d210000002249371f210000002249371f210000001d627435410000001d62743541000000187e27d441000000187835b2010000001393e951010000001393e951010000000eaf9cf00100000009d9eca08100000009ce085c010000000005f22241000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,127,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f0001000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e2340010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb417800100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,159],⟨[0],[1]⟩⟩,[(21524,.nested 6 7),(10762,.successor 7),(27952,.late 1 6),(1047,.late 1 7),(38714,.late 1 9)],0x10000003a2dd8b501000000361d0215a1000000329c8fe201000000329c8fe2010000002b0b470f01000000359e51fd010000002e0d092a010000002e0d092a01000000267bc05701000000267bc05701000000225cd830010000001be8b569010000001777232601000000177723260100000014d36bc00100000014d36bc001000000095f23b0010000001c1d6b10010000000f9e90d0010000000f9e90d001000000063f6d20010000000f9e90d001000000063f6d2001000000063f6d2001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,191],⟨[0],[1]⟩⟩,[(16163,.nested 6 7),(8081,.successor 7),(23736,.late 1 7),(52020,.late 1 9)],0x100000047cb8885c1000000433f1039410000003f542301c10000003f542301c100000036dcbd7dc10000003f542301c100000036dcbd7dc100000036dcbd7dc10000002e6557f9c10000002e6557f9c10000002748c0cf010000003050af0e8100000027d9498a8100000027d9498a8100000020bcb25fc100000013a45914810000000ebb41e50100000020bcc376c1000000188d93f8a10000000ebb508b0100000009d235b20100000009d240ae81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,31,223],⟨[0],[1]⟩⟩,[(26056,.gap 5 7),(10915,.late 1 6),(63028,.late 1 9)],0x10000003e36f8b00100000039c65ea66100000035f371fb0100000035f371fb010000002dafeb46010000003a1531ac0100000031d1aaf70100000031d1aaf701000000298e244201000000298e244201000000256c5d3e010000001d28dddc01000000190716d801000000190716d80100000014e54fd4010000001f6db897010000000f4ecce4010000002639258f010000001521bc94010000001bf07c60810000000e167db80100000008437f6201000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,31,255],⟨[0],[1]⟩⟩,[(1930,.successor 0),(19245,.nested 6 7),(78825,.late 1 9)],0x10000004fc1435b310000004bbf1b50810000004705e589e100000047745505e10000003ea22e5dc1000000477bb4cec10000003eac8143c10000003eac8143c100000035dd4db8c100000035dd4db8c10000002da8f5a84100000035a9af3aa10000002cda7bafa10000002cda7bafa10000002494eeca610000001ddc4bb281000000162065730100000029f57143e10000001fce1d1a810000001a6d9aa101000000119e671601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,39],⟨[0],[1]⟩⟩,[(61653,.vote 4 5),(5177,.late 1 7),(23839,.late 1 8),(9331,.slope 6 7)],0x10000001659809701000000149b7cee01000000131b590f01000000131b590f010000000fdd31870100000014ba6cd301000000117c454b01000000117c454b010000000e3e1dc3010000000960e2770100000007c1ceb30100000007c1ceb3010000000622baef010000000622baef010000000483a72b0100000004dd3b4c01000000033e278801000000067c4f100100000004dd3b4c0100000004dd3b4c01000000033e278801000000000000000,0x200000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,47],⟨[0],[1]⟩⟩,[(62238,.vote 4 5),(4608,.late 1 7),(23638,.late 1 8),(9515,.slope 6 7)],0x10000001717fd3d010000001565cf92c100000013efdd5b0100000013efdd5b0100000010c7bd790100000013efdd5b0100000010c7bd790100000010c7bd79010000000d9f9d97010000000a777db501000000074f5dd30100000008e36dc40100000005bb4de201000000074f5dd30100000004273df10100000004bc2fd30100000003281fe20100000004bc2fd30100000003281fe201000000000000000,0x200000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,55],⟨[0],[1]⟩⟩,[(21076,.vote 1 2),(8277,.vote 3 4),(48715,.vote 4 5),(420,.late 1 7),(14481,.late 1 8),(7030,.slope 6 7)],0x10000000cb98839010000000b16f84a210000000a51b26a010000000a51b26a01000000091dc782810000000b0f360a0100000007ba91ac0100000007ba91ac0100000006103f7d010000000390c08d0100000002bb9b1f0100000005f87b810100000002bb9b1f0100000001e66e5e01000000011148f001000000027f86430100000001aa598201000000027f704a0100000001aa4adc01000000000000000,0x180000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,63],⟨[0],[1]⟩⟩,[(34475,.vote 1 2),(43548,.vote 4 5),(2428,.late 1 7),(13842,.late 1 8),(5707,.slope 6 7)],0x10000000efe7dcf010000000c32e95dc10000000b5b83bb010000000b5b83bb01000000098a06b1010000000d2d00c501000000098a06b101000000098a06b10100000007b889a70100000005e70c9d0100000004158f930100000005e70c9d0100000004158f930100000004158f9301000000024412890100000002ba3b8f0100000001d17d0a0100000001d17d0a01000000000000000,0x400000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,1],⟨[0],[]⟩⟩,[(25609,.height 8),(50034,.vote 5 6),(210,.wait 5 6 5),(24147,.nested 7 8)],0x10000002010b781010000001eb74a8c810000001c87531bc10000001c87531bc100000018fe7efc410000001c8d5531c10000001903f0cc810000001903f0cc81000000157b1cad01000000157b1cad0100000011f7ba5dc100000011ea95a6410000000e673357010000000e673357010000000ae3d107c1000000078ddef501000000076670ce81000000006df173010000000053a804010000001e449b6b010000001ae50b07c10000001ae50b07c100000017860aea410000001aeb0d1dc1000000178b7cba81000000178b7cba81000000142c7c9d01000000142c7c9d0100000010d2ee4fc100000010c5c998410000000d6c3b4b010000000d6c3b4b010000000a12acfdc100000006d96a358100000006bf20c681000000000d24b781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,2],⟨[0],[1]⟩⟩,[(8262,.wait 5 6 5),(45067,.nested 7 8),(46671,.late 1 9)],0x10000002dab30a6610000002e803af3e10000002ad403514100000027e3e052010000002477f6af01000000279f5ee721000000244b9e808100000021c6ee38010000001de82dd6810000001de82dd681000000175864fe010000001d0a551641000000177d190701000000177d19070100000011efdcf7c100000011b4fcd7810000000d4f019a8100000002bca9c281000000005bc818010000002c876e6fe100000029091ad94100000022daf2430100000022ae9a14810000001c790d76810000001c790d7681000000161728aa010000001bc918c2410000001669c0bf010000001669c0bf01000000110a68bbc100000010a1a48f810000000c97716a810000000205199281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,3],⟨[0],[1]⟩⟩,[(7570,.wait 5 6 5),(44929,.nested 7 8),(47501,.late 1 9)],0x10000002e768390310000002cb8ef26210000002b856e1bc1000000289798b6010000002510252d0100000028547e596100000024e783d1810000002264cce8010000001e6b7553810000001e6b75538100000017c6c57a010000001e02b64ac1000000184aeb7501000000184aeb75010000001293209f4100000011faa9f6810000000db3ea1f81000000030021978100000000932bc80100000028a59333c10000002279e0290100000022513ecd810000001c1ec633810000001c1ec6338100000015c3ac3e010000001bff9d0ec10000001691681d010000001691681d010000001123332b410000001041269e810000000c8d928f8100000001d9ca0781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,5],⟨[0],[1]⟩⟩,[(7541,.wait 5 6 5),(44958,.nested 7 8),(47501,.late 1 9)],0x10000002e712235610000002b06f831c100000028921bb2a10000002b806cff21000000250ad46621000000284f05c4a1000000225f39c66100000024e25ae3610000001e66035f410000001e66035f4100000017c13258610000001e05689981000000184c944301000000184c9443010000001293bfec8100000011f42140810000000db2ab850100000002faff54c1000000009182fa0100000028a8de1d21000000227c07012100000022538d7e610000001c1ff777410000001c1ff7774100000015c3e7ed610000001c081e2e8100000016980b550100000016980b55010000001127f87b81000000103f9852810000000c8fa5910100000001d7f960c1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group55 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,95,7],⟨[0],[1]⟩⟩,[(7594,.wait 5 6 5),(44992,.nested 7 8),(47414,.late 1 9)],0x10000002d8f1133210000002aef485401000000287b92b041000000287b92b04100000024f74c2741000000279772b3c1000000224aec31c1000000224aec31c10000001e5495aa810000001e5495aa8100000017b1df2dc10000001ded30a60100000018381f720100000018381f720100000012830e3e0100000011e86ccf010000000da741280100000002f0779981000000008a9684010000002287a6d5410000001c2a3b9a810000001c2a3b9a8100000015ccd05fc10000001c0821d80100000016985be60100000016985be601000000112895f4010000001048a943010000000c9214200100000001db4a9181000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,9],⟨[0],[1]⟩⟩,[(14579,.vote 7 8),(8366,.wait 5 6 5),(22875,.nested 7 8),(11077,.late 1 6),(43103,.late 1 9)],0x100000031e5d569a10000002e9fe0e9810000002bd29837010000002bd2983701000000257cd659810000002c830d27d100000026c636a70100000026c636a70100000020f35795e100000022349859c10000001de1a3af010000001a770361a1000000177c27c93100000016435f4e810000001305274bc100000018f19f7f410000000f6f0ef2810000000b4d9e8e2100000004857498010000001bcca4d241000000175da79201000000175da7920100000013051ddc01000000105145e70100000009fa3c470100000007b783cfc10000000da3fc0341000000066425c281000000048570a681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,11],⟨[0],[1]⟩⟩,[(13655,.vote 7 8),(9088,.wait 5 6 5),(23416,.nested 7 8),(10243,.late 1 6),(43599,.late 1 9)],0x100000031962c2ac10000002e3a6b2c410000002b719c03010000002b6bc74a9100000025262a45010000002bde428dc10000002674101f0100000025edb3b40100000020a924a80100000022320bd1810000001decdb6b010000001a72706c01000000174fc5a2410000001643545201000000130f722f0100000019186354810000000f909a98010000000b473bdb010000000482e16a010000001761792901000000130f62de010000001064372d010000000a09a8080100000007c83ea6010000000dd12fcb81000000068ad7c4010000000482e81201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,13],⟨[0],[1]⟩⟩,[(13367,.vote 7 8),(9231,.wait 5 6 5),(23547,.nested 7 8),(10105,.late 1 6),(43749,.late 1 9)],0x100000031884824c10000002e26415cd10000002b5d4988110000002b6370db210000002517ac7b210000002bd034603100000025deed9fb10000002666d9ed81000000209b58cc11000000223d855b510000001df954b4a10000001a79b3fd11000000174711b2b1000000164b2ed18100000013180947c1000000192822a4710000000f9c25ea810000000b49e8ea510000000483f7bc01000000176a8878e1000000131817d2c1000000106d6d80a10000000a101f4e0100000007ce1df1c10000000dde374e7100000006943672810000000483f5cc41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,15],⟨[0],[1]⟩⟩,[(12925,.vote 7 8),(9645,.wait 5 6 5),(23838,.nested 7 8),(9603,.late 1 6),(43990,.late 1 9)],0x10000003144007b010000002de5f402010000002b2070bf610000002b2070bf6100000024e3c212a10000002ba653d19100000025a904f69100000025a904f69100000020701904710000002231e0b3910000001df70c98a10000001a59d1ee81000000172d961ba1000000164487f00100000013186a538100000019377bc7310000000fab3d71010000000b42d11df100000004811b500100000013187f94c10000001073baa8a10000000a16375d0100000007d5a60b810000000df4b77f3100000006a906d10100000004812594c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,23],⟨[0],[1]⟩⟩,[(48452,.vote 5 6),(200,.wait 5 6 5),(24232,.nested 7 8),(27116,.late 1 9)],0x10000001d33e4fac10000001b92a74f810000001a2baad8010000001a2baad80100000017238b7d810000001a2d655301000000172599cf01000000172599cf01000000141e57b20100000016d3a02a0100000013243b600100000011666997010000000e0daddc010000000f685218010000000bb8ed4e010000000834ced601000000080f415c0100000000be0f140100000000a5061801000000143f87ca0100000010e2a60c010000000d793fd0010000000a1c5e120100000006de3e280100000006c5352c01000000000c847e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,31],⟨[0],[1]⟩⟩,[(11989,.vote 7 8),(19113,.both 5 6),(8854,.successor 6),(13536,.nested 7 8),(12452,.late 1 8),(34055,.late 1 9)],0x10000002b8341821100000028b861bcf10000002650ae11110000002650ae111100000021464bba61000000287381dc110000002340ee6b110000002340ee6b110000001e368c14610000001e368c14610000001cab0743910000001690c2a3c1000000138102fdc1000000138102fdc100000011f7963c1100000016a5cdab710000000d79b500010000000b772e59c100000004961b4a010000000f4977df0100000006e1101ca10000000b771c0a4100000004960ca401000000049609caa1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,39],⟨[0],[1]⟩⟩,[(44729,.vote 1 2),(8797,.vote 5 6),(22164,.vote 7 8),(12155,.late 1 8),(12155,.late 1 9)],0x10000001c2438a83100000017f7079ff100000016b531243100000016b531243100000013ed128301000000199638144100000014273090410000001427309041000000116facce41000000116facce410000000f1905cd01000000104d168c010000000d9592ca010000000d9592ca010000000ade0f080100000009824d270100000008268b4601000000041345a30100000002b783c20100000006cac96501000000056f078401000000056f078401000000041345a30100000002b783c201000000000000000,0x80400000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0],[1]⟩⟩,[(43743,.vote 1 2),(8988,.vote 5 6),(22466,.vote 7 8),(12401,.late 1 8),(12401,.late 1 9)],0x10000001cb68057510000001873abbe91000000172b51cb51000000172b51cb510000001454c17b010000001a1b57ab410000001490291f410000001490291f4100000011ca91d94100000011ca91d9410000000f67fca50100000010a18ba4010000000ddbf45e010000000ddbf45e010000000b165d180100000009b39175010000000850c5d201000000042862e90100000002c5974601000000058b2e8c01000000042862e90100000002c5974601000000000000000,0x8080000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated55 : group55.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,7,31,23,0,0,0,0,0] [0,0,1,1,7,7,31,95,47,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated2) (Vetted.join (Vetted.all validated3) (Vetted.all validated4))) (Vetted.join (Vetted.all validated5) (Vetted.join (Vetted.all validated6) (Vetted.all validated7)))) (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.join (Vetted.all validated11) (Vetted.all validated12)) (Vetted.join (Vetted.all validated13) (Vetted.all validated14))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated15) (Vetted.join (Vetted.all validated16) (Vetted.all validated17))) (Vetted.join (Vetted.join (Vetted.all validated18) (Vetted.all validated19)) (Vetted.join (Vetted.all validated20) (Vetted.all validated21)))) (Vetted.join (Vetted.join (Vetted.all validated22) (Vetted.join (Vetted.all validated23) (Vetted.all validated24))) (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.all validated26)) (Vetted.join (Vetted.all validated27) (Vetted.all validated28)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated29) (Vetted.join (Vetted.all validated30) (Vetted.all validated31))) (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34)))) (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.all validated39)) (Vetted.join (Vetted.all validated40) (Vetted.all validated41))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44))) (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.all validated46)) (Vetted.join (Vetted.all validated47) (Vetted.all validated48)))) (Vetted.join (Vetted.join (Vetted.all validated49) (Vetted.join (Vetted.all validated50) (Vetted.all validated51))) (Vetted.join (Vetted.join (Vetted.all validated52) (Vetted.all validated53)) (Vetted.join (Vetted.all validated54) (Vetted.all validated55)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H1_R1.H1 := by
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
