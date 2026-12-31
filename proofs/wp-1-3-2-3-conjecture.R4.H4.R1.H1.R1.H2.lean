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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,1,7,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,1,7,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,7,23,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,23,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,13],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,7,31,95,47,0,0,0,0] [0,0,1,1,7,23,13,11,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,95],⟨[],[0]⟩⟩,[(39181,.height 8),(30624,.vote 2 3),(11482,.vote 6 7),(18713,.wait 6 7 6)],0x1000000270a9ea6e1000000239e75c6e10000001f3d7b8fe10000001adc8158e10000001adc8158e100000016adbf2ec10000002154ddaae10000001892e93ce10000001892e93ce100000014642712c100000014642712c1000000121a8ef6c10000000d875aa7010000000b3dc28b010000000b3dc28b0100000008f42a6f0100000010aa72ed3100000008c1f46e010000000493344fc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,127],⟨[],[0]⟩⟩,[(37169,.height 8),(62831,.vote 2 3)],0x1000000298a22de010000002562b8fb01000000213b4f18010000001d13e535010000001d13e5350100000018ec7b5201000000213b4f180100000018ec7b520100000018ec7b520100000014c5116f0100000014c5116f01000000109da78c0100000014c5116f01000000109da78c01000000109da78c010000000c763da9010000000c763da901000000084ed3c601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,39],⟨[],[0]⟩⟩,[(14747,.height 4),(40022,.height 7),(10198,.gap 4 6),(19956,.nested 5 6),(15077,.successor 6)],0x1000000295f31370100000023403d14010000002609ebb7010000001feaf794010000001feaf794010000001eaa810101000000170254ce0100000013ad0f4e0100000013ad0f4e010000001295e194010000001295e19401000000085d0be901000000191723bb010000000df0692f010000000df0692f0100000005935d46010000000df0692f0100000005935d460100000005935d4601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,47],⟨[],[0]⟩⟩,[(10663,.height 5),(53026,.height 7),(24207,.nested 5 6),(12104,.successor 6)],0x100000037e9728dc100000030cb4a62c100000030cb4a62c100000029ad2237c100000029ad2237c100000024966abc010000002ab22bc7810000002394039c810000002394039c810000001e7d4c20c1000000124b3907810000000db86bb0010000001e7d3b09c100000016ddebd2210000000db85d0a010000000925935c0100000009258fb281000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,55],⟨[],[0]⟩⟩,[(59572,.height 7),(10642,.vote 5 6),(29786,.gap 4 6)],0x10000002e9a94840100000027f23628010000002b46655601000000249e06fa01000000249e06fa010000001f9fc035010000001aa1797001000000174d4a4201000000174d4a420100000013f91b14010000001aa17970010000000d50bcb8010000002265e7860100000013f91b140100000018f761d9010000000d50bcb80100000006a85e5c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 5 6)],0x100000037f6dbc80100000031befc400100000031befc40010000002b871cb8010000002b871cb801000000254f3d30010000002b871cb801000000254f3d3001000000254f3d30010000001f175da80100000018df7e200100000012a79e980100000018df7e200100000012a79e980100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,9],⟨[],[0]⟩⟩,[(1259,.height 5),(21282,.height 6),(3103,.vote 2 3),(64345,.vote 3 4),(10012,.slope 5 6)],0x10000000e56ebdc010000000bd204a5010000000c0a1f7001000000098538390100000005bde11001000000047b69cb0100000005009bb1810000000338f9d9010000000338f9d90100000001f682940100000003c74fd6010000000284dfe401000000058f07a78100000003c765cf0100000003c765cf010000000284ee8a01000000000000000,0x60400000,5⟩,
  ⟨⟨[0,0,1,1,7,11],⟨[],[0]⟩⟩,[(50,.height 5),(20031,.height 6),(7696,.vote 2 3),(62232,.vote 3 4),(9991,.slope 5 6)],0x10000000d3b2a42010000000b6abc37010000000a20756f0100000007e1efcc0100000005a36a29010000000364e4860100000004842b01010000000245a55e010000000364e4860100000001265ee301000000035dbd7801000000023e7e5001000000035dd37101000000023e8cf601000000000000000,0x31080000000,5⟩,
  ⟨⟨[0,0,1,1,7,13],⟨[],[0]⟩⟩,[(1373,.height 5),(15853,.height 6),(32095,.vote 2 3),(43438,.vote 3 4),(7240,.slope 5 6)],0x10000000d47de36010000000b5b073801000000096e303a010000000781593c01000000049e16bf0100000003a7ab40010000000781593c0100000003a7ab400100000002b13fc10100000001bad4420100000002e3427d0100000001ecd6fe0100000002e3427d0100000001ecd6fe01000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,1,7,15],⟨[],[0]⟩⟩,[(13572,.height 6),(32474,.vote 2 3),(47622,.vote 3 4),(6332,.slope 5 6)],0x10000000a02e78401000000087e9b380100000006fa4eec01000000057602a00100000003f1b65401000000026d6a0801000000057602a001000000026d6a0801000000026d6a080100000000e91dbc01000000026d6a0801000000019e46b001000000016a51e801000000000000000,0x1880000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,0],⟨[],[0]⟩⟩,[(47559,.height 7),(7504,.wait 4 5 4),(44937,.nested 6 7)],0x10000002b8ec8888100000025178bb0c100000024ef4504c10000001e7151bb010000001e7151bb0100000017cb17c5410000001e15b592c1000000185a4fe301000000185a4fe301000000129eea334100000011fb8ebf810000000dba3573810000000301b8f401000000009608340100000028a09f8481000000227466c6c1000000224c201ac10000001c1930eb010000001c1930eb0100000015bdfb0f410000001c0898dcc1000000169837470100000016983747010000001127d5b14100000010397623810000000c8e250b8100000001d5a88c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,23,0],⟨[0],[]⟩⟩,[(25198,.height 6),(50915,.vote 3 4),(82,.wait 3 4 3),(23805,.nested 5 6)],0x100000018a5130bc100000018a7334c01000000152c3bb601000000152c3bb60100000011b364604100000011ae4288c10000000e356b33010000000e356b33010000000abc93dd4100000007557aa4010000000746151d810000000059f8f501000000004fb546010000001a918043c1000000173e6350c1000000174083910100000013ed669e0100000013ed669e01000000109c69eb4100000010974813c10000000d464b61010000000d464b610100000009f54eae4100000006b0ee408100000006a6aa9181000000000521d781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,1],⟨[],[0]⟩⟩,[(47462,.height 7),(7522,.wait 4 5 4),(45016,.nested 6 7)],0x1000000287fe9fd4100000024fa3c8841000000224de79cc10000001e562c00810000001e562c008100000017b21b78c10000001dfe8720010000001845db12010000001845db1201000000128d2f040100000011e53fb7010000000dabb7bc0100000002eeb51b81000000008bf614010000002284692e410000001c2653b0810000001c2653b08100000015c83e32c10000001c14a9da0100000016a1f8d60100000016a1f8d601000000112f47d20100000010415d7b010000000c93cb940100000001d6c8f381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,23,2],⟨[],[0]⟩⟩,[(27431,.height 7),(48124,.vote 4 5),(93,.wait 4 5 4),(24352,.nested 6 7)],0x10000001a8a0f30110000001779806f710000001ae15a646100000017229dcbc10000001469e66bc100000013664a75c100000011ad05c3010000000fa42509010000000e47c959010000000be7d1b301000000083f9dc841000000082e27840100000000bbd2b78100000000b02e8a0100000017c888f7610000001461e3a3c100000010fda792c10000000d93996b010000000a2f5d5a0100000006d96e9d8100000006cdca70010000000005d216c1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,23,3],⟨[],[0]⟩⟩,[(27151,.height 7),(48534,.vote 4 5),(85,.wait 4 5 4),(24230,.nested 6 7)],0x10000001a3ff48a9100000017376312f100000019402e1fe100000016e4eb1cc1000000142fb14ac100000013313f5a41000000117aa94e410000000f7841af010000000e1da4c6010000000bc495ec8100000008234e7341000000081358b90100000000b1c7e78100000000a724160100000014485ac4c100000010e8410d410000000d82d56d010000000a22bbb58100000006cfb45e8100000006c5108d01000000000551e8c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,5],⟨[],[0]⟩⟩,[(45444,.height 7),(10651,.vote 6 7),(16413,.wait 4 5 4),(27492,.nested 6 7)],0x100000025f20fe4c10000002109f2052100000023c4f2c1610000001edcd4e1c10000001d7b218a710000001b79852a7100000017ee983401000000145c6971010000001574a62a0100000011e277670100000018a618a1f10000000fb4d30e010000000a0817c071000000040338c00100000011e27f4dc10000000fd2398e2100000009dc05e70100000007da6987010000000e9e0ac1f100000007ae618e01000000040340a6c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,7],⟨[],[0]⟩⟩,[(38895,.height 7),(15628,.vote 6 7),(16889,.both 4 5),(7824,.successor 5),(20764,.nested 6 7)],0x100000020b7178ea10000001c81cfecf10000001e417ecca10000001a0c372af10000001a0c372af100000019aa9290010000001389313c510000001113987a510000001113987a510000001035e048a10000001443460b410000000c286476010000000a219cfe41000000040d76d2010000000d822e1a010000000614373ba10000000a219cfe41000000040d76d201000000040d6d2ca1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,9],⟨[],[0]⟩⟩,[(8461,.height 6),(8461,.height 7),(53851,.vote 2 3),(10727,.vote 4 5),(18500,.vote 6 7)],0x1000000110547de010000000f212370010000000eccd4cbc10000000ce8b05dc10000000ce8b05dc10000000b58da94010000000d3cff02010000000974b626010000000974b62601000000079091b801000000069e7f810100000005ac6d4a0100000002d636a50100000001e4246e0100000005ac6d4a0100000003c848dc0100000003c848dc0100000002d636a50100000001e4246e01000000000000000,0x40002000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,11],⟨[],[0]⟩⟩,[(5326,.height 6),(5326,.height 7),(1046,.vote 2 3),(52180,.vote 3 4),(30054,.vote 4 5),(6068,.vote 6 7)],0x10000000c057cea010000000ae3b1e7010000000ab6ce340100000009860ca00100000008554b0c01000000072489780100000007516d2b0100000005f3c7e40100000005f3c7e40100000004c3065001000000042aa58601000000039244bc0100000001c9225e010000000130c19401000000026183280100000001c9225e010000000130c19401000000000000000,0x400040000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13],⟨[],[0]⟩⟩,[(11367,.height 6),(11367,.height 7),(67559,.vote 2 3),(142,.vote 4 5),(9563,.vote 6 7)],0x100000015a4ccd301000000131a600901000000108ff33f010000000e058675010000000e058675010000000b7b19ab0100000011c8f986010000000cb41ff2010000000cb41ff2010000000a29b3280100000008e47cc301000000079f465e0100000003cfa32f01000000028a6cca010000000514d9940100000003cfa32f01000000028a6cca01000000000000000,0x48800,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,7,31,95,47,0,0,0,0] [0,0,1,1,7,23,13,11,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,7,31,95,47,0,0,0,0] [0,0,1,1,7,23,13,11,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,7,31,95,47,0,0,0,0] [0,0,1,1,7,23,13,11,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,31,95,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,223],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,127,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,127,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]]],.leaf ⟨[0,0,1,1,7,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,15],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,9,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,41],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,23,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,41],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,9,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,15],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,11,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,11,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,11,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,11,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,15],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,13,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,45],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,13,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,13,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,13,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,5],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,15,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,7,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,15],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,15,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,15,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,15,63],false⟩ [⟨[0,1],[]⟩]],.split [.split [.leaf ⟨[0,0,1,1,7,23,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,66],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,2,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,3,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,23,5],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,23,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,7,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,73],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,9,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,11],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,31,95,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,223],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,95,255],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,7,31,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,7,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,63],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,11],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,13,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,13,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,15],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,13,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,13,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,23,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,13,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,13,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,15,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,15,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,15],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,15,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,15,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,23,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,15,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,15,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,11],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,23,13,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,11],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,7,31,95,47,0,0,0,0] [0,0,1,1,7,23,13,11,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0,1],[2]⟩⟩,[(70142,.vote 1 2),(4610,.vote 5 6),(11985,.vote 7 8),(6631,.late 2 8),(6631,.late 2 9)],0x10000000dd7c899c10000000c5c5acfc10000000b7360d0a10000000ad854b9010000000d216a9a810000000af669c5c10000000a2a8f0681000000097afbfbc1000000097afbfbc10000000831b1470100000008e492bc01000000076924f201000000076924f20100000005edb7280100000005300043010000000472495e01000000023924af01000000017b6dca0100000002f6db9401000000023924af01000000017b6dca01000000000000000,0x2001006008200,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0,1,2],[3]⟩⟩,[(73577,.vote 1 2),(4008,.vote 5 6),(10634,.vote 7 8),(5890,.late 3 8),(5890,.late 3 9)],0x10000000af78ce9010000000a289bc741000000099f19b6010000000ba60ef90100000009b9135e81000000090400610100000008680c128100000008680c128100000007424f8a0100000007e62bc8010000000695247c010000000695247c0100000005441d3001000000049b998a0100000003f315e40100000001f98af2010000000151074c0100000002a20e980100000001f98af2010000000151074c01000000000000000,0x400c01020,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0,1,2,3],[]⟩⟩,[(2038,.height 7),(2038,.height 8),(73964,.vote 1 2),(10626,.vote 4 5),(7598,.vote 5 6),(3736,.vote 7 8)],0x1000000048e272801000000041989a4010000000502c4ac01000000041989a401000000041989a40100000003a4ec200100000003304e9c0100000002bbb1180100000002bbb118010000000247139401000000024713940100000001d27610010000000198274e01000000015dd88c0100000000aeec460100000000749d840100000000e93b080100000000aeec460100000000749d8401000000000000000,0x2180380603060800,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,55],⟨[0,1],[2]⟩⟩,[(67773,.vote 1 2),(7627,.vote 5 6),(12082,.vote 7 8),(6259,.late 2 8),(6259,.late 2 9)],0x10000000d89781f110000000c23538d110000000b476b7a810000000aad09b7010000000cf16a39010000000ae58c25410000000a25211501000000097f679341000000097f6793410000000864db6c010000000864db6c0100000006feb6da0100000006feb6da01000000059892480100000004e57fff0100000004326db601000000021936db01000000016624920100000002cc492401000000021936db010000000166249201000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,55],⟨[0,1,2],[3]⟩⟩,[(73933,.vote 1 2),(4286,.vote 5 6),(10420,.vote 7 8),(5681,.late 3 8),(5681,.late 3 9)],0x10000000aa362a0c100000009dbc954810000000956208f010000000b4e4701810000000972c9984100000008c4237581000000082db7d241000000082db7d24100000007186a7101000000079e6aa401000000065958de01000000065958de0100000005144718010000000471be350100000003cf35520100000001e79aa901000000014511c601000000028a238c0100000001e79aa901000000014511c601000000000000000,0x1002002020,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,55],⟨[0,1,2,3],[]⟩⟩,[(2130,.height 7),(2130,.height 8),(84408,.vote 1 2),(6125,.vote 5 6),(5207,.vote 7 8)],0x10000000448ea8c0100000003cf09600100000004c2cbb80100000003cf09600100000003cf0960010000000355283401000000035528340100000002db47080100000002db470801000000026165dc01000000026165dc0100000001e784b00100000001aa941a01000000016da3840100000000b6d1c2010000000079e12c0100000000f3c2580100000000b6d1c2010000000079e12c01000000000000000,0x2001e000,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,63],⟨[0,1],[2]⟩⟩,[(69190,.vote 1 2),(6477,.vote 5 6),(11428,.vote 7 8),(6452,.late 2 8),(6452,.late 2 9)],0x10000000dc1602b010000000c503073010000000b6d8074210000000ad1c19e010000000d1c23f4810000000b001e83810000000a39c48481000000098eeecb81000000098eeecb81000000086b04920100000008a71e50010000000735ee98010000000735ee980100000005c4bee001000000050c27040100000004538f28010000000229c7940100000001712fb8010000000229c7940100000001712fb801000000000000000,0x1000800,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,63],⟨[0,1,2],[3]⟩⟩,[(72680,.vote 1 2),(5676,.vote 5 6),(10165,.vote 7 8),(5739,.late 3 8),(5739,.late 3 9)],0x10000000af0b5e6110000000a2712eca1000000099cbfa9010000000ba599d18100000009c541a7c10000000914d30d81000000087cde45c1000000087cde45c10000000777fe370100000007b2544c010000000669f0ea010000000669f0ea0100000005218d8801000000047d5bd70100000003d92a260100000001ec951301000000014863620100000001ec9513010000000148636201000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,63],⟨[0,1,2,3],[]⟩⟩,[(2212,.height 7),(2212,.height 8),(85416,.vote 1 2),(5279,.vote 5 6),(4881,.vote 7 8)],0x1000000047325180100000003f492c00100000004f1b7700100000003f492c00100000003f492c0010000000376006801000000037600680100000002f76e100100000002f76e10010000000278dbb8010000000278dbb80100000001fa49600100000001bb003401000000017bb7080100000000bddb8401000000007e92580100000000bddb8401000000007e925801000000000000000,0x2010201001e00,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,95],⟨[0,1],[2]⟩⟩,[(28068,.vote 1 2),(8078,.vote 5 6),(18594,.vote 7 8),(13047,.wait 5 6 5),(4895,.nested 7 8),(8152,.late 2 8),(19166,.late 2 9)],0x1000000191bad0c61000000160e1a0a61000000146a301c2100000013238a798100000018ed0a33210000001475ce1d6100000012d1e42f21000000118b3e8c81000000118b3e8c810000000ff2f29f810000000cc25d93410000000b2a11a6410000000b2a11a6410000000991c5b9410000000ff2ef2cf10000000991c3e48100000007f9781fd1000000033097da0100000007f9738bf100000003309430810000000330950c41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,95],⟨[0,1,2],[3]⟩⟩,[(43808,.vote 1 2),(6032,.vote 5 6),(14627,.vote 7 8),(10243,.wait 5 6 5),(3843,.nested 7 8),(6400,.late 3 8),(15047,.late 3 9)],0x10000001150af29e1000000100703f6410000000f0691b4810000001391ac74410000001010229de10000000ec6776a410000000dc60528810000000dc60528810000000c85789c810000000a04628b4100000008c3d5ff4100000008c3d5ff4100000007834973410000000c85751bb10000000783479e810000000642baf39100000002811918010000000642b65fb10000000281156e810000000281161141000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,95],⟨[0,1,2,3],[]⟩⟩,[(2731,.height 7),(2731,.height 8),(87174,.vote 1 2),(709,.vote 5 6),(4159,.vote 7 8),(2496,.wait 5 6 5)],0x1000000046779ba0100000003d1e7a001000000054b27dc0100000004129e180100000004129e1801000000037d0bfe01000000037d0bfe010000000328305c01000000028bf84c0100000002371caa0100000002371caa0100000001e2410801000000030d48638100000001d4cea60100000001869c2e81000000009c44e20100000001869c2e81000000009c44e201000000009c381001000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,95,127],⟨[0,1],[2]⟩⟩,[(50976,.vote 1 2),(25117,.vote 5 6),(9094,.vote 7 8),(7407,.late 2 8),(7407,.late 2 9)],0x1000000108e51c4010000000ee67cca010000000ddcd32be10000000d3ea7d0010000000faa9bcec10000000d3ea7d0010000000c5af1dac10000000b96d2d6010000000b96d2d60100000009eefddc0100000009eefddc01000000084728e201000000084728e201000000069f53e80100000005cb696b0100000004f77eee01000000027bbf770100000001a7d4fa0100000001a7d4fa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,127],⟨[0,1,2],[3]⟩⟩,[(57403,.vote 1 2),(21720,.vote 5 6),(7928,.vote 7 8),(6474,.late 3 8),(6474,.late 3 9)],0x10000000d0601dc010000000c1dcedd410000000b938fe0010000000db16cb4810000000b938fe0010000000acc88bc810000000a211de4010000000a211de40100000008aeabe80100000008aeabe801000000073c39ec01000000073c39ec0100000005c9c7f00100000005108ef201000000045755f401000000022baafa01000000017271fc01000000017271fc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,127],⟨[0,1,2,3],[]⟩⟩,[(2362,.height 7),(2362,.height 8),(85624,.vote 1 2),(6858,.vote 5 6),(2795,.vote 7 8)],0x100000004c0647c0100000004393ce00100000005478c180100000004393ce00100000004393ce00100000003b215440100000003b2154401000000032aeda801000000032aeda80100000002a3c60c0100000002a3c60c01000000021c9e700100000001d90aa201000000019576d40100000000cabb6a010000000087279c010000000087279c01000000000000000,0x4000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,223],⟨[0,1],[2]⟩⟩,[(56454,.vote 5 6),(61,.wait 5 6 5),(43484,.late 2 9)],0x100000030920e14610000002bb5f7c06100000028ab60cd9100000026da0b54c10000002874346b4100000026dba03361000000243f381ce100000021ffb3c7c100000021ffb3c7c10000001d255c3ac10000001d218adc010000001847334f010000001847334f01000000136cdbc2010000000e9dce68e10000000e9442fc0100000009bfcf658100000009b82ca8010000000003d15ec1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,223],⟨[0,1,2],[3]⟩⟩,[(65801,.vote 1 2),(7654,.vote 4 5),(16922,.vote 5 6),(51,.wait 5 6 5),(9572,.late 3 9)],0x10000000aae9ab9e10000000a047f8231000000099ce257810000000b2ec94d61000000099e34d6e1000000090b127561000000088c7c74810000000778e56c4100000006687f894100000006654e64010000000554e881010000000554e881010000000444829e01000000033d8d21210000000335924401000000022a1922810000000223b6d8010000000003312541000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,223],⟨[0,1,2,3],[]⟩⟩,[(5552,.height 8),(91205,.vote 1 2),(592,.vote 5 6),(2651,.wait 5 6 5)],0x1000000046d53d0a100000003d599054100000005580461a1000000041a5441a1000000041a5441a100000003829976410000000382997641000000032f99e7410000000289ae5c010000000236aecd010000000236aecd0100000001e3af3e01000000033f4ee0e100000001dc883001000000025c829611000000013db0200100000000a5eb8b41000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,255],⟨[0,1],[2]⟩⟩,[(51448,.vote 5 6),(5140,.successor 1),(5140,.wait 5 6 5),(38271,.late 2 9)],0x1000000263ac31f810000002286e06e810000002286d3bde10000001ee0c8fb010000002286d091b10000001ed2fdbd810000001ed2f10ce10000001b2ce64a010000001c53034201000000189f209101000000175d6d1e0100000013a98a6d0100000013a98a6d010000000ff5a7bc0100000012ade503c10000000cd4d387010000000e1686fa01000000088de25a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,255],⟨[0,1,2],[3]⟩⟩,[(73617,.vote 1 2),(16016,.vote 5 6),(10367,.late 3 9)],0x10000000a6d6b950100000009b381b4410000000944d168010000000af6ab01610000000944d1680100000008a576a761000000081c373b01000000081c373b0100000006f39d0e0100000006f39d0e0100000005cb02e10100000005cb02e10100000004a268b40100000004a268b4010000000379ce87010000000379ce87010000000251345a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,255],⟨[0,1,2,3],[]⟩⟩,[(5404,.height 8),(86995,.vote 1 2),(7601,.vote 5 6)],0x1000000056f7cb40100000004d4e0a001000000060a18c80100000004d4e0a00100000004d4e0a001000000043a448c01000000043a448c01000000039fa87801000000039fa8780100000003050c640100000003050c6401000000026a705001000000026a70500100000001cfd43c0100000001cfd43c010000000135382801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,2],⟨[0,1],[]⟩⟩,[(51503,.height 8),(48497,.nested 7 8)],0x1000000398f2062010000003272bc7c410000002f5e60ce210000002b565896810000002f0f8ad6610000002b5658968100000028a09745010000002439f4b0c10000002439f4b0c10000001d1d90cb010000002439f4b0c10000001d1d90cb010000001d1d90cb0100000016012ce54100000016012ce5410000000ee4c8ff8100000000ac01340100000036331a5e010000002f6cb7124100000028a653c68100000028a653c68100000021dff07ac100000021dff07ac10000001b198d2f0100000021dff07ac10000001b198d2f010000001b198d2f01000000145329e341000000145329e3410000000d8cc69781000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,3],⟨[0,1],[]⟩⟩,[(51462,.height 8),(48538,.nested 7 8)],0x100000036cd0dfd010000003267e2c6810000002f52dc79710000002b4c6019010000002f03f571c10000002b4c601901000000289608a2010000002430dd6b810000002430dd6b810000001d155abe010000002430dd6b810000001d155abe010000001d155abe0100000015f9d8108100000015f9d810810000000ede55630100000000a75008010000002f76faa28100000028af1ff90100000028af1ff90100000021e7454f8100000021e7454f810000001b1f6aa60100000021e7454f810000001b1f6aa6010000001b1f6aa60100000014578ffc8100000014578ffc810000000d8fb55301000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,127,5],⟨[0,1],[]⟩⟩,[(10249,.height 8),(80626,.vote 1 2),(9125,.nested 7 8)],0x10000000a9ea93a7100000009796f4f710000000a0dc4e34100000008a74698810000000a6f31af010000000824bdd90100000008a74698810000000740c84dc10000000740c84dc100000005da4a03010000000740c84dc100000005da4a030100000005da4a03010000000473cbb8410000000473cbb841000000030d4d6d81000000004050d80100000008ec59174100000007a603388100000007a6033881000000065fad59c1000000065fad59c10000000519577b01000000065fad59c10000000519577b010000000519577b0100000003d3019c4100000003d3019c41000000028cabbd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,7],⟨[0,1],[]⟩⟩,[(23418,.height 8),(66174,.vote 7 8),(10408,.nested 7 8)],0x100000019384f29d1000000169a509bd1000000169a509bd1000000145b11340100000016642c860100000013c62df80100000013c62df8010000001172a108010000001172a108010000000e8a30dc010000001172a108010000000e8a30dc010000000e8a30dc010000000ba1c0b0010000000ba1c0b00100000008b950840100000002e8702c0100000008b95084010000000745186e010000000745186e0100000005d0e058010000000745186e0100000005d0e0580100000005d0e05801000000045ca84201000000045ca8420100000002e8702c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,9],⟨[0,1],[]⟩⟩,[(10621,.height 8),(54621,.vote 1 2),(30037,.vote 7 8),(4721,.nested 7 8)],0x10000000b4b5837110000000a1b79b0110000000a1b79b01100000008da56b9510000000bdeb14601000000093b6b6681000000093b6b668100000007e9c876c1000000079afe2d01000000069825870100000007955d70e1000000069825870100000006549cb5810000000546829741000000054682974100000003f4dfa781000000015199c8010000000546b05e0100000003f504468100000003f5044681000000034c2e3ac100000002a3582f0100000002a3582f0100000001fa82234100000001fa8223410000000151ac1781000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,11],⟨[0,1],[]⟩⟩,[(7393,.height 8),(36014,.vote 1 2),(34277,.vote 4 5),(19030,.vote 7 8),(3286,.nested 7 8)],0x1000000089951990100000007c5cda60100000007c5cda60100000006f249b30100000008ff2a9881000000075822b2810000000729210181000000066d1de701000000054b41cd010000000497145001000000054756fe4100000004971450010000000468129f0100000003ac0f848100000003ac0f848100000002c10ab90100000000eb01220100000003369d998100000002c1195f0100000001d610ea0100000001d610ea0100000001608caf8100000001608caf8100000000eb087501000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,13],⟨[0,1],[]⟩⟩,[(10140,.height 8),(51228,.vote 1 2),(15516,.vote 4 5),(18610,.vote 7 8),(4507,.nested 7 8)],0x10000000bcb41b0010000000aa9261c010000000aa9261c0100000009870a88010000000c1679ab4100000009d24283410000000a12bba3c100000008d0637f810000000742d36001000000064bb33701000000073d73f2a1000000064bb33701000000060b3a168100000005095b12c100000005095b12c100000003c702ee81000000014252a601000000046847b8c100000003c718e7810000000284bb45010000000284bb450100000001e38c73c100000001e38c73c100000001425da281000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,15],⟨[0,1],[]⟩⟩,[(7891,.height 8),(44599,.vote 1 2),(26600,.vote 4 5),(17403,.vote 7 8),(3507,.nested 7 8)],0x1000000092d9d7701000000084bda0e01000000084bda0e01000000076a16a501000000096824fc4100000007a49e2a4100000007a49e2a4100000006dbf0438100000005a68fd30100000004e63e6d0100000005a26192a100000004e63e6d0100000004b413688100000003eb6581c100000003eb6581c100000002f08c968100000000fadac00100000002f085438100000001f5ae2d0100000001f5ae2d01000000017842a1c1000000017842a1c100000000fad71681000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,23],⟨[0,1],[2]⟩⟩,[(47388,.nested 7 8),(52612,.late 2 9)],0x1000000342dafdf010000002e4c7213010000002ab5733ae100000028959287a100000029e8919b2100000027fa38f00100000024d181a2810000002218fb2401000000252fda85010000001dfbaab40100000021e07d78810000001b55c6aa010000001dfbaab40100000016c77ae30100000016c77ae3010000000f934b1201000000012aeb70010000002119a27d010000001a7ae864010000001a7ae8640100000013dc2e4b0100000013dc2e4b010000000d3d743201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,23],⟨[0,1,2],[3]⟩⟩,[(47390,.nested 7 8),(52610,.late 3 9)],0x10000002e4bdbed810000002ab4e606e100000028950b7d5100000029e804139100000027f9b0380100000024d100c9410000002218811201000000252f68fe810000001dfb442a0100000021e002ca410000001b5558cd010000001dfb442a0100000016c71f558100000016c71f55810000000f92fa8101000000012ab0d8010000002119fe0a810000001a7b31a2010000001a7b31a20100000013dc65398100000013dc6539810000000d3d98d101000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,127,23],⟨[0,1,2,3],[]⟩⟩,[(6670,.height 8),(76451,.vote 1 2),(13915,.vote 7 8),(2965,.nested 7 8)],0x1000000064b6f7741000000058f418fb100000007033250010000000585893c010000000585893c0100000004c6b4b20100000004f8308ac1000000042426ed0100000004c32bd96100000003f9bcc581000000042426ed0100000003501d4f4100000003501d4f41000000027c13b18100000000d400760100000002122eedc100000001a8258b0100000001a8258b01000000013e1c2841000000013e1c284100000000d412c581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,31],⟨[0,1],[2]⟩⟩,[(47543,.nested 7 8),(52457,.late 2 9)],0x100000033613a57210000002d846bcc2100000029f0220f71000000279828432100000029bdb9110100000027d0d53c0100000024aa7fdda100000021f406b10100000021f406b1010000001ddc9fed01000000211152cd810000001b348442810000001b3484428100000016abc38cc100000016abc38cc10000000f7ae72c8100000001192e6c010000001a9114a90100000013eccf7ec100000013eccf7ec10000000d488a5481000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,31],⟨[0,1,2],[3]⟩⟩,[(47542,.nested 7 8),(52458,.late 3 9)],0x10000002d84b7b40100000029f0697e8100000027986ced4100000029bdffd4d100000027d119980100000024aac04a4100000021f443ba0100000021f443ba010000001ddcd332010000002111910f010000001b34bb31010000001b34bb310100000016abf1538100000016abf153810000000f7b0f750100000001194bb8010000001a90f00a0100000013ecb4078100000013ecb407810000000d48780501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,31],⟨[0,1,2,3],[]⟩⟩,[(6265,.height 8),(80928,.vote 1 2),(10023,.vote 7 8),(2784,.nested 7 8)],0x100000005e092ad21000000052c6cbc0100000006963ace01000000052fbe5801000000052fbe5801000000047c801d01000000047c801d0100000003e3cec201000000046f39ad0100000003bbfb720100000003bbfb7201000000031ca6df01000000031ca6df0100000002557efc0100000000c72f3601000000018e412001000000012ab0d801000000012ab0d80100000000c7209001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,39],⟨[0,1],[]⟩⟩,[(11270,.height 8),(12636,.vote 1 2),(7241,.vote 3 4),(52929,.vote 4 5),(10916,.vote 7 8),(5009,.nested 7 8)],0x10000000daf2fcbc10000000c6cbfd9c10000000c6cbfd9c10000000b91e53d410000000ce00520c10000000a5b253cc10000000a5b253cc10000000918b54ac100000007fa19198100000006a5bf4721000000099c545c4100000006ff50a90100000006ff50a90100000005990cf64100000005516574c10000000432c94381000000016641de010000000432d0968100000002cc8b0f0100000002cc8b0f010000000219684b410000000166458781000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,47],⟨[0,1],[]⟩⟩,[(7766,.height 8),(46649,.vote 1 2),(33000,.vote 4 5),(9133,.vote 7 8),(3451,.nested 7 8)],0x100000008df45ec410000000801160a410000000801160a410000000722e6284100000008df45ec410000000722e628410000000722e628410000000644b646410000000576fb09c10000000494adfe61000000058b8cd8a100000004d2636b0100000004a1057a8100000003db8490c100000003aa26a04100000002e4a5b68100000000f6e8020100000001edab65010000000172408bc100000000f6d5b281000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,55],⟨[0,1],[]⟩⟩,[(5187,.height 8),(35812,.vote 1 2),(6092,.vote 3 4),(39196,.vote 4 5),(13111,.vote 7 8),(601,.nested 7 8)],0x100000006d6b96cc1000000064252b3c1000000064252b3c100000005adebfac1000000064252b3c100000005198541c100000005198541c100000004851e88c100000003f5044681000000035e77522100000004896aff8100000003609d8d810000000369367b0100000002d0834b4100000002c7ea5dc10000000237d01b81000000010669bc010000000055f9470100000000407af541000000002afca381000000000000000,0x2008000400000000000000000000000000000000000200800010000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,63],⟨[0,1],[2]⟩⟩,[(27061,.vote 4 5),(19055,.vote 7 8),(12679,.nested 4 5),(12679,.nested 7 8),(28527,.late 2 9)],0x10000001c56bef741000000192694fa4100000017270053310000001623c2f5e1000000175d25a63100000016511aee81000000149a9b83e1000000137ba0e2c10000000fd28c4ec10000000d48a4e161000000189e9d8b21000000148bbbb3010000001100dc46810000000e2b623ac10000000aa082ce410000000aa0884c81000000038ad4700100000005504f22c1000000038adf6c81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,63],⟨[0,1,2],[]⟩⟩,[(4775,.height 8),(40842,.vote 1 2),(6909,.vote 3 4),(32282,.vote 4 5),(15191,.vote 7 8)],0x100000005dec0970100000005dec09701000000055623720100000005dec0970100000004cd864d0100000004cd864d010000000444e9280100000003bc4c03010000000333aede010000000444e928010000000333aede010000000333aede0100000002ab11b90100000002ab11b901000000022274940100000001113a4a0100000000000000010000000000000001000000000000000,0x40002000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,95],⟨[0,1],[2]⟩⟩,[(65779,.vote 1 2),(12538,.vote 7 8),(6672,.nested 7 8),(15011,.late 2 9)],0x10000000f85a4c0810000000dd82ce7810000000cd1f8da910000000c299f67010000000ea1cbffe10000000c2d9978010000000b46dc4de10000000a80219f010000000a80219f0100000008da9de8010000000a70395b0100000008c2c1820100000008c2c18201000000071549a9010000000774bb410100000005978a9c0100000001dd29520100000002cbd3f40100000001dd37f801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,95],⟨[0,1,2],[3]⟩⟩,[(70138,.vote 1 2),(10931,.vote 7 8),(5825,.nested 7 8),(13106,.late 3 9)],0x10000000c166886010000000b317afb010000000a9e7ee7f10000000cc67146410000000aa1f7bb0100000009d882da41000000092b008501000000092b00850100000007bafaf521000000091d1d38c100000007a62602c100000007a62602c1000000062f2eccc1000000068282964100000004e1e17b8100000001a09f46010000000270f4674100000001a0a2ef81000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,127,95],⟨[0,1,2,3],[]⟩⟩,[(1849,.height 7),(2890,.height 8),(91209,.vote 1 2),(3590,.vote 7 8),(462,.nested 7 8)],0x1000000044439600100000003bc90ad2100000004cc021e0100000003bcd72c0100000003bcd72c01000000033541b301000000033541b30100000002ae3937c1000000033427b78100000002ac923e8100000002ac923e810000000224fcc581000000022b98aa8100000001a0b53f01000000008aee680100000000d044a681000000008ad86f01000000000000000,0x60,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,127],⟨[0,1],[2]⟩⟩,[(72377,.vote 1 2),(5022,.vote 7 8),(7534,.nested 4 5),(7534,.late 2 8),(7534,.late 2 9)],0x10000000e504ff7010000000ca136a3010000000b92feee110000000b0d0ee4410000000d9e95ab010000000b280079810000000a4063030100000009aeca50010000000793eaa701000000065097a8010000000cbc2838410000000a8656fa01000000086b77510100000006bc5dfd01000000050d44a901000000050d44a90100000001af19540100000001af195401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,127],⟨[0,1,2],[3]⟩⟩,[(75946,.vote 1 2),(4373,.vote 7 8),(6560,.nested 4 5),(6560,.late 3 8),(6560,.late 3 9)],0x10000000aff3b76810000000a13f2d521000000099f5392810000000bdbd8f68100000009b6c96e8100000008ed1d7681000000086e5766810000000699223681000000057f9be6810000000b16b15281000000092a0646810000000754d1168100000005dd7356810000000466159681000000046615968100000001775dc00100000001775dc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,127],⟨[0,1,2,3],[]⟩⟩,[(2355,.height 7),(2355,.height 8),(80757,.vote 1 2),(10606,.vote 4 5),(1570,.vote 7 8),(2355,.nested 4 5)],0x100000003f2a807010000000374530621000000048a413b41000000037cbf1741000000037cbf17410000000306d62781000000025e64d10100000001f954038100000003fb141821000000034a36b08100000002a1c55a01000000021b044801000000019443360100000001944336010000000086c112010000000086c11201000000000000000,0x1000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,255],⟨[0,1],[2]⟩⟩,[(73017,.vote 1 2),(9482,.vote 4 5),(1853,.successor 1),(1853,.nested 4 5),(13796,.late 2 9)],0x10000000dd49eed010000000c7eedc8010000000c7eeca9910000000b38b312610000000dd032fc410000000b24d1a7c10000000b24d0b24100000009dc61748100000008a13233010000000730ff2a8100000009e5e955e1000000083a120d8100000007b5889c01000000062ad3b00100000005c0cc220100000004a01ec401000000031569d801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,255],⟨[0,1,2],[3]⟩⟩,[(80756,.vote 1 2),(1519,.vote 4 5),(2993,.both 1 2),(1386,.successor 2),(1386,.nested 4 5),(11960,.late 3 9)],0x10000000a4c11a1c10000000a4c24b2710000000931adf6310000000b5f77f6e100000009027854a10000000902891ba100000007ddeabe81000000078e1bd601000000064bc1dd010000000880fcf5c1000000071206b30100000006aee448010000000558b6a001000000050967e401000000040288f80100000002ac5b5001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127,255],⟨[0,1,2,3],[]⟩⟩,[(4238,.height 8),(85231,.vote 1 2),(10530,.vote 4 5)],0x10000000443405a0100000003ca00500100000004bc80640100000003ca00500100000003ca0050010000000350c0460100000002d7803c01000000025e40320100000002d7803c01000000025e403201000000025e40320100000001e500280100000001e5002801000000016bc01e0100000000f2801401000000000000000,0x200,7⟩,
  ⟨⟨[0,0,1,1,7,7,39],⟨[0,1],[]⟩⟩,[(20840,.height 6),(57210,.vote 4 5),(8114,.both 3 4),(12983,.nested 4 5),(853,.successor 5)],0x10000000f9a3222c10000000d57056d610000000d57056d610000000bf7e439c10000000a64ed3be100000008f8d539e100000008f8d539e10000000813115ec10000000813066241000000042e390d010000000c8acc49810000000804a66fb1000000080498b4110000000477aa520100000004de1556c100000001f2746dc100000001f2697141000000000000000,0xec80000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,47],⟨[0,1],[]⟩⟩,[(16298,.height 6),(15394,.vote 1 2),(10672,.vote 3 4),(43667,.vote 4 5),(9313,.nested 4 5),(4657,.successor 5)],0x10000000f120d22010000000d3fc304010000000d3fc304010000000cd917c0610000000dca826cc10000000a25ee30c10000000a25ee30c1000000091b7d92810000000534473b8100000003e736570100000009ddb1c241000000068146bae100000003e727b101000000029a1a7601000000029a1e1f81000000000000000,0x76600000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,55],⟨[0,1],[]⟩⟩,[(10372,.height 6),(37790,.vote 1 2),(46885,.vote 4 5),(4954,.wait 3 4 3)],0x100000008d2cc16c100000007b758bf8100000007b758bf810000000715b56be10000000681497a01000000054b443e01000000054b443e0100000004b041a001000000061127d441000000037a3c640100000004c670be41000000025ec4080100000004697014e100000002517d980100000001360f4581000000000000000,0x6a00000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,63],⟨[0,1],[]⟩⟩,[(10519,.height 6),(43079,.vote 1 2),(7136,.vote 3 4),(39265,.vote 4 5)],0x10000000a33c548010000000906d1d3010000000906d1d301000000083aa8330100000009679ba801000000070db4be01000000070db4be0100000005e0c1490100000004b3cdd4010000000386da5f0100000005e0c149010000000386da5f010000000386da5f010000000259e6ea01000000000000000,0x320000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,2],⟨[0,1],[]⟩⟩,[(3486,.height 4),(9322,.height 6),(739,.vote 1 2),(51593,.vote 2 3),(31374,.vote 5 6),(124,.successor 3),(3363,.both 5 6)],0x10000000a80362a61000000090e3f5ef10000000812545b1100000006c2563ce10000000740e069510000000647de60a100000006a0518e81000000056a7d8e4100000004a311c4a1000000038db8caa1000000045cf2d2710000000355cbfae100000003bc63f7a100000002b53d201100000001631ed8e100000004422b5a710000000381c3fb710000000298f9b2410000000298eacf5100000001f2b07011000000012b44a67100000000c77b18e1000000012b34ae0100000000c7787401000000000000000,0x300000820ec04000000,7⟩,
  ⟨⟨[0,0,1,1,7,9,3],⟨[0,1],[]⟩⟩,[(3300,.height 4),(3300,.height 5),(6340,.height 6),(1417,.vote 1 2),(53047,.vote 2 3),(32597,.vote 5 6)],0x10000000a6f0d100100000008fcd5ac01000000081bf5500100000006b5c21801000000073b14f4010000000627477c0100000006a9bdec01000000056303580100000004a62f800100000003926208010000000456a62c010000000342d8b40100000003c54f240100000002b181ac01000000016ac718010000000351b94c0100000002756cd00100000002756cd00100000001d8119c01000000011b3dc40100000000bcd3d801000000011b3dc40100000000bcd3d801000000000000000,0x600000820ec04000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,9,5],⟨[0,1],[]⟩⟩,[(6061,.height 5),(3985,.height 6),(25052,.vote 1 2),(43617,.vote 2 3),(18254,.vote 5 6),(3031,.slope 4 5)],0x10000000700bedf0100000005e153c5010000000440aabb0100000003a27d9101000000043fe01801000000034bcd2f0100000003213fa1010000000283127701000000033e20350100000002756cd001000000045002f40100000002be8d84010000000293fff60100000001f5d2cc0100000000e4060601000000015ac8db01000000010411260100000000ad60c4010000000056a90f01000000010411260100000000ad60c4010000000104271f0100000000ad6f6a01000000000000000,0x3185000000002104100,6⟩,
  ⟨⟨[0,0,1,1,7,9,7],⟨[0,1],[]⟩⟩,[(4025,.height 5),(3952,.height 6),(23357,.vote 1 2),(44409,.vote 2 3),(1954,.vote 3 4),(20290,.vote 5 6),(2013,.slope 4 5)],0x100000005e407e88100000004ffce9d8100000003e204fe8100000003375c078100000003c53cd48100000002fdcbb38100000002fdcbb381000000025322bc8100000002e2078c01000000023765e80100000003aaa14e8100000002554f608100000002554f608100000001aaa6698100000000e222a00100000000acb0fc01000000003989010100000000acb0fc01000000007320a80100000000732f4e01000000000000000,0x61043060c0000020000610418200,8⟩,
  ⟨⟨[0,0,1,1,7,9,9],⟨[0,1],[]⟩⟩,[(7727,.height 4),(13909,.height 6),(64009,.vote 2 3),(8172,.vote 5 6),(6182,.nested 5 6)],0x1000000103c38eb810000000dd1361f810000000d119963810000000a891d6d010000000bbb9849c10000000ade860cc10000000ade860cc100000008a2bf89c100000006902dbb81000000052e74c10100000006e891e80100000005c1ceec0100000005c1ceec0100000004515b310100000001ba247a0100000006e8993b0100000005c1d9e88100000005c1d9e88100000004516458c100000001ba2bcd01000000037448f401000000029736b701000000029736b70100000001ba247a01000000000000000,0x53808000,6⟩,
  ⟨⟨[0,0,1,1,7,9,11],⟨[0,1],[]⟩⟩,[(3209,.height 4),(9703,.height 5),(6456,.height 6),(69684,.vote 2 3),(7701,.vote 5 6),(3247,.slope 4 5)],0x10000000e6e2720010000000c4407a80100000009bad5cf0100000008496b7f0100000008dd2f9f010000000753249f010000000790b65701000000061f4c070100000005c5a9400100000004543ef00100000006596d600100000004cf626001000000050cf41801000000039b89c80100000001716a5001000000033c7767010000000283c23f0100000001716a5001000000022a1f780100000001716a5001000000000000000,0xe00c00400,6⟩,
  ⟨⟨[0,0,1,1,7,9,13],⟨[0,1],[]⟩⟩,[(2341,.height 4),(7853,.height 5),(5097,.height 6),(23364,.vote 1 2),(46619,.vote 2 3),(6468,.vote 5 6),(5502,.both 1 2),(2756,.slope 4 5)],0x10000000997db3261000000088b5c4fc100000009ea1c4a01000000066f51de0100000006174cbe5100000003961e7c8100000007ba9874e100000004b9d73d01000000048e9c5801000000036af54201000000054eae9f4100000002d918e1c10000000556785ae100000002d921b7010000000123a71601000000044fa332e100000001e0b586010000000123a716010000000307721dc10000000123a71601000000000000000,0xc00100,5⟩,
  ⟨⟨[0,0,1,1,7,9,15],⟨[0,1],[]⟩⟩,[(9169,.height 5),(4584,.height 6),(10952,.vote 1 2),(63655,.vote 2 3),(7055,.vote 5 6),(4584,.slope 4 5)],0x10000000938dbe20100000007af61e70100000005a2ba6101000000049c6df1010000000561239b81000000041940660100000004194066010000000312f3f601000000041947b9010000000312f3f60100000005a2a4680100000003960b880100000003960b8801000000028fbf180100000001064c7001000000008334de0100000001065b160100000001064c7001000000000000000,0xe10000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,2],⟨[0,1],[]⟩⟩,[(13531,.height 7),(44082,.vote 2 3),(12546,.vote 5 6),(15814,.vote 6 7),(152,.nested 2 3),(267,.successor 3),(191,.successor 4),(5184,.both 5 6),(8233,.nested 6 7)],0x10000000f53a4ddc10000000d9e5bad0100000009fe4901810000000a10e1bf81000000099c8e90e100000009792244810000000877d79181000000084a164fc100000008e19be6c1000000071ad79d010000000684e914e100000005ebb6a301000000056b11498100000004bc9c0841000000038d6ba18100000003f294bb0100000002f5e2fe81000000012f276c0100000008d04c0bc100000007b29691010000000554440f8100000004bc84948100000004250c55c100000004bc91ecc1000000038d615901000000025e405f0100000001c6b97a41000000012f1cc98100000001c6c9f501000000012f27c601000000000000000,0xc00000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,9,23,3],⟨[0,1],[]⟩⟩,[(13208,.height 7),(45286,.vote 2 3),(13174,.vote 5 6),(14639,.vote 6 7),(149,.nested 2 3),(260,.successor 3),(186,.successor 4),(5060,.both 5 6),(8037,.nested 6 7)],0x10000000e82eb30810000000d4b06380100000009c12ace0100000009d34709010000000961f8a381000000093f637d41000000084422334100000008176ff08100000008ab582c4100000006ef81bc81000000065d247f8100000005c796f9c10000000549f654c1000000049fa716810000000377ba340100000003da531f0100000002e3c856a10000000127e31201000000078396de010000000533bac101000000049fd73541000000040bd53181000000049fbd6d410000000377d88681000000024fedc3c100000001bbef69810000000127f4100100000001bbdb45410000000127f06681000000000000000,0x3000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,9,23,5],⟨[0,1],[]⟩⟩,[(10877,.height 7),(25612,.vote 1 2),(29290,.vote 2 3),(8535,.vote 5 6),(11987,.vote 6 7),(2671,.both 1 2),(152,.successor 3),(152,.successor 4),(4125,.both 5 6),(6600,.nested 6 7)],0x10000000aea777f510000000a09a81e810000000a4f88a6e100000008202cb8210000000740fdbbe100000005bc5bae7100000008a52beaf100000006b10db7b1000000072b598c6100000005bc407f61000000056bbdf3b100000003d2ec2ef10000000563020ef100000003d2e7849100000002de263321000000032fbdf4c10000000263c58a6100000000f4bb5e0100000006023d7fe1000000044d3f402100000004d23e72f100000003587deeb100000003d2c9c36100000002de0e65610000000284cff4f1000000016f13199100000000f4af7721000000016f13199100000000f4af7721000000000000000,0xc00000000004000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,9,23,7],⟨[0,1],[]⟩⟩,[(9923,.height 7),(49730,.vote 2 3),(15143,.vote 5 6),(14493,.vote 6 7),(650,.both 1 2),(138,.successor 3),(138,.successor 4),(3763,.both 5 6),(6021,.nested 6 7)],0x10000000a8adf65810000000986e292a100000007c1a6ae010000000769a64c6100000006fa8b19f100000005f9155f51000000068ddb4f51000000061ace1011000000068a769861000000053b9a1ba100000004b559029100000003dbd098310000000426339031000000037d0c95b1000000029dd0206100000002e82a2841000000022e27d39100000000df46340100000003ec8d7c61000000030d585a11000000037d00e261000000029dc77fa1000000014edd13b100000000df43b861000000014ed7957100000000df400ee1000000000000000,0x1c00000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,9],⟨[0,1],[]⟩⟩,[(6548,.height 5),(6548,.height 6),(6548,.height 7),(58996,.vote 2 3),(13867,.vote 5 6),(946,.vote 6 7),(6054,.gap 1 3),(494,.nested 2 3)],0x10000000dab3ee2810000000c29f74b010000000cee2cc901000000091945f2010000000d01929b0100000009719b78810000000bdc3b6401000000085deef601000000085deef60100000007a297fa01000000094e460f81000000066e334ea100000007cc2a110100000005170ffc0100000003d14bfd0100000003a8b2ec0100000003a8b2ec010000000176adf80100000008fd13ed81000000062162b20100000007e9676b01000000051f60e401000000046409e8010000000585e1bc410000000310b159010000000447c59401000000023204f4010000000176adf8010000000176adf801000000000000000,0xc40000000000,5⟩,
  ⟨⟨[0,0,1,1,7,9,23,11],⟨[0,1],[]⟩⟩,[(5678,.height 5),(5678,.height 6),(5678,.height 7),(61520,.vote 2 3),(13382,.vote 5 6),(2384,.vote 6 7),(5678,.gap 1 3)],0x10000000c38b344010000000af3cd70010000000bb6bdbc01000000086a01c8010000000b96405a01000000086a01c8010000000af3cd700100000007c78ede0100000007c78ede0100000007251bf401000000086a01c80100000005d5ab2681000000074d33a00100000004c367f80100000003928dfa01000000032c3e9201000000032c3e92010000000144e5d4010000000513975001000000047124660100000003ceb17c010000000289cba80100000001e758be010000000144e5d4010000000144e5d401000000000000000,0xe20000000200000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,13],⟨[0,1],[]⟩⟩,[(5053,.height 5),(5053,.height 6),(5053,.height 7),(57192,.vote 2 3),(15430,.vote 5 6),(6387,.vote 6 7),(779,.both 1 2),(5053,.gap 1 3)],0x10000000b9ab17bf10000000a917bdae10000000bbb571b8100000008788329010000000bb07c1a0100000008b67b9bc10000000af698955100000007e7f1e2010000000757609b0100000006c6cf540100000008386b5131000000057c605be100000006f6a92de100000004848a3801000000036367aa0100000002d2d6630100000002d2d663010000000121228e0100000006720e5d5100000003f3f8f101000000036367aa0100000003934183e100000001b1b3d5010000000121228e010000000121228e01000000000000000,0x62000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,15],⟨[0,1],[]⟩⟩,[(4754,.height 5),(4754,.height 6),(4754,.height 7),(59662,.vote 2 3),(14164,.vote 5 6),(4726,.vote 6 7),(3979,.both 1 2),(3208,.gap 1 3)],0x10000000ab5dfd8f100000009f3d303e10000000bfd8c48a1000000084e414a0100000009dbd9660100000006da512bc10000000acbc9c631000000076dc778010000000740a1da010000000660280801000000076f7257b1000000047d2f41e100000006fc1bb5e100000004401ab00100000003301404010000000300872a0100000002a810ae01000000011006ac0100000003b8175a01000000033014040100000001980a0201000000011006ac01000000011006ac01000000000000000,0x6200000000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,23],⟨[0,1],[]⟩⟩,[(2917,.height 5),(5251,.height 7),(23391,.vote 1 2),(42756,.vote 2 3),(15901,.vote 5 6),(7450,.vote 6 7),(2334,.nested 6 7)],0x100000007f46ee781000000070abeaf8100000005cd99b88100000005375e3f8100000005a3df590100000004e3e9808100000004e3e98081000000044dae078100000004e3e9808100000003e9879a01000000043d00028100000003108910810000000310891081000000027a4d978100000001f4c3cd01000000022c5fa40100000001a147bb0100000000a6e97e01000000029bb8478100000001f4cb200100000000a6f0d10100000000fa5e3d0100000000a6e97e01000000000000000,0xb0020000001040000000000000000800000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,31],⟨[0,1],[]⟩⟩,[(3796,.height 5),(3796,.height 6),(3796,.height 7),(3674,.vote 1 2),(59260,.vote 2 3),(17336,.vote 5 6),(4246,.vote 6 7),(4097,.both 1 2)],0x100000009b0aea8d100000008e8b351a100000009d161b2710000000736467c0100000006f4c1d0110000000517449b41000000083a8d460100000005f0764801000000065d110401000000051740d0010000000539b8dce10000000364d7c5a10000000539b511a10000000364d5e001000000028ba0680100000002f83b2401000000021f05ac0100000000d9357801000000028ba0680100000000d935780100000000d9357801000000000000000,0x41003048000002000000,5⟩,
  ⟨⟨[0,0,1,1,7,9,23,41],⟨[0,1],[]⟩⟩,[(7999,.height 6),(7999,.height 7),(69154,.vote 2 3),(14849,.vote 5 6)],0x10000000f32813d010000000d68cc63010000000aba3d1c0100000009d562af0100000009d562af0100000008f088420100000008f0884201000000080badd50100000008f08842010000000726d36801000000080badd5010000000726d368010000000726d3680100000005f5b02c010000000478442101000000039369b40100000002ae8f470100000001c9b4da010000000478442101000000039369b401000000039369b40100000002ae8f470100000001c9b4da01000000000000000,0x51c01024000040000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,43],⟨[0,1],[]⟩⟩,[(7713,.height 6),(7713,.height 7),(362,.vote 1 2),(69969,.vote 2 3),(14243,.vote 5 6)],0x10000000ea766e3010000000cee0f7d010000000b34b81701000000097b60b1010000000a580c6401000000089eb4fe01000000097b60b10100000007c2094b01000000089eb4fe0100000006e55d9801000000089eb4fe0100000006e55d980100000007787aba0100000005bf235401000000044f5a7f010000000372aecc01000000029603190100000001b95766010000000372aecc01000000029603190100000001b9576601000000000000000,0x38408090000080000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,9,23,45],⟨[0,1],[]⟩⟩,[(7420,.height 6),(7420,.height 7),(68971,.vote 2 3),(14507,.vote 5 6),(1683,.both 1 2)],0x10000000d8bfafb710000000c17183ee10000000b299874a1000000091f2abc010000000aba10d43100000008afa31b91000000094d5461310000000776975401000000084ae1080100000006a24da00100000008c5d16d6100000006d69acae1000000074bad8eb1000000058740b0010000000425708401000000035126d001000000027cdd1c0100000001a893680100000003b88826e1000000027cdd1c0100000001a8936801000000000000000,0x6000040000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,47],⟨[0,1],[]⟩⟩,[(7305,.height 6),(7305,.height 7),(68750,.vote 2 3),(14328,.vote 5 6),(2312,.both 1 2)],0x10000000d1f61f1810000000bc46552010000000b71ff128100000008faf999010000000aba2426010000000861c3294100000009ac7f21410000000758fac3010000000829fa2e010000000687fb580100000008cd9e38810000000698be570100000007a154b70100000005715174010000000414fd17010000000343fdac010000000272fe410100000001a1fed6010000000272fe410100000001a1fed601000000000000000,0xc000080000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,63],⟨[0,1],[]⟩⟩,[(6162,.height 6),(7302,.height 7),(66326,.vote 2 3),(13104,.vote 5 6),(6535,.both 1 2),(570,.slope 6 7)],0x10000000b162c2fb10000000a5daca9610000000c4e24f68100000008b5b5aa0100000009b3f013a100000006ea2e2fc10000000a73a00f010000000734806201000000073480620100000005b34b1a01000000086295f8710000000542373061000000082e164461000000051b757901000000039a40310100000003026a90010000000241cfec0100000001813548010000000181354801000000000000000,0x18000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,9,23,87],⟨[0,1],[]⟩⟩,[(14048,.height 7),(55644,.vote 2 3),(23123,.vote 5 6),(322,.successor 3),(6863,.wait 5 6 5)],0x10000000d8af3ab210000000c023f712100000009998de82100000008cbfd652100000008cbfb8f4100000007fe6b0c4100000007fe6b0c410000000730da894100000007fe6ce22100000006634a06410000000595bd2f0100000004c82cac0100000004c82cac0100000003fa9c2901000000032d0ba6010000000727a5f92100000005eeaf40d10000000323d540010000000268afb321000000019b1d5a41000000000000000,0x800000000,5⟩,
  ⟨⟨[0,0,1,1,7,9,23,95],⟨[0,1],[]⟩⟩,[(13662,.height 7),(43914,.vote 2 3),(18536,.vote 5 6),(2849,.gap 1 3),(5113,.nested 2 3),(2849,.successor 4),(7963,.both 5 6),(5113,.successor 6)],0x10000000b693df8a10000000a58736061000000089924e0e100000007a49574e10000000bd113ba210000000a10bd8ea100000008991848d100000007a488dcd100000006b00e40a100000006afff9aa1000000075bc7d7d1000000059186ea7100000004c6d67cf100000003d24710f100000002ddb9b2e100000004c6f8796100000004c6e48e5100000001e92d7e0100000001e922f3e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,9,23,127],⟨[0,1],[]⟩⟩,[(16007,.height 7),(7009,.vote 1 2),(76984,.vote 2 3)],0x10000001019aced010000000e4fb628010000000c85bf63010000000abbc89e010000000db28a8f810000000abbc89e010000000abbc89e0100000008f1d1d90100000008f1d1d9010000000727db14010000000be893ca8100000008f1d1d90100000008f1d1d9010000000727db1401000000055de44f010000000727db1401000000055de44f010000000393ed8a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,9,31],⟨[0,1],[]⟩⟩,[(30,.height 5),(9598,.height 6),(27426,.vote 1 2),(51030,.vote 2 3),(11916,.vote 5 6)],0x100000009ac8f06010000000899197201000000076d301a0100000006722e4a0100000007845a4701000000061b0c6181000000061b0c618100000005465d5c01000000055f947001000000044c1edc01000000066f9b1c01000000044a676801000000044a6768010000000337cd8e01000000022533b4010000000001b77401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,9,41],⟨[0,1],[]⟩⟩,[(28125,.height 6),(36286,.vote 2 3),(1193,.vote 4 5),(6270,.successor 3),(17198,.wait 4 5 5),(10928,.successor 5)],0x100000015a97f4241000000133838754100000013383875410000000f602bf441000000139ec3b88100000010fda1908100000010fda190810000000d147edc4100000007b012f24100000005c418f1810000000f6040aa010000000cd02c1f010000000cd02c1f01000000099c1f428100000003d8052e0100000007b027a80100000005c41dbe0100000005c41dbe0100000003d813d401000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,9,43],⟨[0,1],[]⟩⟩,[(28085,.height 6),(34986,.vote 2 3),(2656,.vote 4 5),(952,.nested 2 3),(6426,.successor 3),(16185,.both 4 5),(10711,.successor 5)],0x100000015cfb141a1000000136ad52aa10000001326bd86a10000000f88a4f0f1000000154aff70310000001179d3b1e10000001135bc0de10000000d89e56f0100000007c450485100000005d341aea10000001108bfd4710000000cf1eac4c10000000d5382687100000009b569d2c100000003e225f40100000005d34bf45100000003e22eb4a1000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,9,45],⟨[0,1],[]⟩⟩,[(27241,.height 6),(36224,.vote 2 3),(3694,.vote 4 5),(1087,.both 1 2),(5682,.successor 3),(15878,.both 4 5),(10196,.successor 5)],0x100000014d79b3cf100000012902eff21000000130c94b3210000000f3d43dea1000000149b5fe01100000010a8695ba10000001124cf0fa10000000d55855041000000079e9e26e100000005b6edc2c10000001070e7b8010000000cd93a46310000000cb311e8f100000009864f25b100000003cf529e0100000005b6fa9f4100000003cf5319c1000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,9,47],⟨[0,1],[]⟩⟩,[(27326,.height 6),(36997,.vote 2 3),(3823,.vote 4 5),(5699,.successor 3),(15927,.both 4 5),(10228,.successor 5)],0x1000000154388736100000012d8c7926100000012d8c792610000000f496b3b1100000014a08ba3d100000010efacab2100000010efacab210000000d604bae2100000007a4ba9db100000005bb91c56100000010ce136f010000000d1d391c010000000d1d391c01000000098ddcc4b100000003d25afc0100000003d255a161000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,7,9,63],⟨[0,1],[]⟩⟩,[(27303,.height 6),(49165,.vote 2 3),(23532,.vote 4 5)],0x10000001869292801000000155c040301000000155c04030100000011e2fb3d01000000155c040301000000124edede01000000124edede010000000f41b9b9010000000c3494940100000009276f6f010000000f41b9b9010000000c349494010000000c3494940100000009276f6f01000000061a4a4a01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,11,2],⟨[0,1],[]⟩⟩,[(12111,.height 6),(2831,.vote 1 2),(48652,.vote 2 3),(24206,.vote 5 6),(102,.nested 2 3),(115,.successor 3),(1736,.both 4 5),(7410,.nested 5 6),(2838,.slope 4 5)],0x10000000a779dbe4100000008ec23114100000006c929994100000005c51981410000000633f0df010000000511bc5c81000000054c7931410000000431910fc10000000434013f010000000326fc52010000000380b3618100000002a086acc1000000010cfe4e0100000005bd23308100000004b827aa81000000029e1c6881000000021793d2810000000191131e010000000193857c01000000010cffb6010000000193892581000000010d070901000000000000000,0x184000418080000,6⟩,
  ⟨⟨[0,0,1,1,7,11,3],⟨[0,1],[]⟩⟩,[(10889,.height 6),(7915,.vote 1 2),(50985,.vote 2 3),(19320,.vote 5 6),(4,.nested 2 3),(4,.successor 3),(61,.both 4 5),(6699,.nested 5 6),(4124,.slope 4 5)],0x10000000816d3a921000000070f591961000000052f92b5a10000000440288ce100000004a7f4b59100000003a06f0a6100000003dfd7cf4100000002d89799a100000003beebe35100000002cf37a1a1000000031f28ccc1000000025758ece100000000efc0f4010000000350572da10000000170e7952100000000f922ef310000000081371be1000000016789815100000000efb5b9a100000001679da59100000000efb96321000000000000000,0x1864080c0601180000000,6⟩,
  ⟨⟨[0,0,1,1,7,11,5],⟨[0,1],[]⟩⟩,[(3262,.height 5),(4684,.height 6),(24682,.vote 1 2),(41533,.vote 2 3),(24208,.vote 5 6),(1631,.slope 4 5)],0x1000000062e638d81000000054b0d4f810000000467b71181000000038460d38100000004390d44810000000355b70681000000038460d38100000002a10a9581000000032a0a9b0100000002755e2a0100000002785b8b8100000001c3af1a81000000010c05480100000000e9510101000000008bfd6701000000008bfd6701000000002ea9cd01000000008bfd6701000000005d539a01000000005d539a01000000000000000,0x406307040080800820c030400,8⟩,
  ⟨⟨[0,0,1,1,7,11,7],⟨[0,1],[]⟩⟩,[(1091,.height 5),(5329,.height 6),(24689,.vote 1 2),(41944,.vote 2 3),(448,.vote 3 4),(25952,.vote 5 6),(546,.slope 4 5)],0x1000000056f5f680100000004b7b1ec010000000400047001000000034856f40100000003f06cbd010000000338bf4101000000034856f4010000000290a97801000000032918e80100000002810a720100000002177f6701000000016f699e010000000130ed8601000000002ec71901000000000f906001000000002ec71901000000001f2f6601000000001f3e0c01000000000000000,0x7720309840e1706c001dc80031407f375043730509c27066e0000ee0010002,9⟩,
  ⟨⟨[0,0,1,1,7,11,9],⟨[0,1],[]⟩⟩,[(2012,.height 4),(17178,.height 6),(61971,.vote 2 3),(3673,.vote 5 6),(9952,.nested 5 6),(5214,.slope 4 5)],0x10000000e1412d2810000000bef0b108100000009eae67f0100000007a4fb8c8100000008f1b6fe010000000695df40810000000822fa300100000005c722728100000005b66d1a8100000004a750ce8100000005624008010000000409b00601000000019d799c01000000045ac4dc0100000002bd4b4001000000038c080e0100000001ee8e7201000000019d799c01000000026c366a01000000019d799c01000000000000000,0x7008400,6⟩,
  ⟨⟨[0,0,1,1,7,11,11],⟨[0,1],[]⟩⟩,[(1412,.height 4),(14111,.height 6),(3115,.vote 1 2),(63184,.vote 2 3),(5478,.vote 5 6),(8249,.nested 5 6),(4450,.slope 4 5)],0x10000000b6db070c100000009b19297c100000007f574bec1000000063956e5c100000007246b41a100000005a34dc761000000063956e5c100000004b8396b8100000004c7a357c100000003ee3c6f81000000045e167801000000034690da01000000014f6d240100000002195f23810000000171a89181000000014f62278100000001f723b601000000014f6d2401000000000000000,0x1c00c001800,6⟩,
  ⟨⟨[0,0,1,1,7,11,13],⟨[0,1],[]⟩⟩,[(7567,.height 5),(3783,.height 6),(33075,.vote 1 2),(47392,.vote 2 3),(4400,.vote 5 6),(3783,.slope 4 5)],0x1000000079c5b4c010000000657a16a010000000512e7880100000003ce2da60100000004a6a4b0010000000361eace0100000003ce2da601000000028973c4010000000361f22101000000028973c40100000002f5a0a301000000021d29990100000000d8770a010000000144c88801000000006c4a2b0100000000d885b00100000000d8770a01000000000000000,0x780003000,6⟩,
  ⟨⟨[0,0,1,1,7,11,15],⟨[0,1],[]⟩⟩,[(6046,.height 5),(6385,.height 6),(10365,.vote 1 2),(61625,.vote 2 3),(12555,.vote 5 6),(3023,.slope 4 5)],0x10000000946643d0100000007e2bce001000000067f158301000000051b6e2601000000062898660100000004c4f10901000000051b6e260100000003b7c6c9010000000494d906010000000387aec60100000003ae13e00100000002a0e9a001000000016d5a460100000000567d1d0100000000acfa3a0100000000acfa3a01000000000000000,0xf20504060000,6⟩,
  ⟨⟨[0,0,1,1,7,11,23,2],⟨[0,1],[]⟩⟩,[(13022,.height 7),(43328,.vote 2 3),(12152,.vote 5 6),(18000,.vote 6 7),(147,.nested 2 3),(257,.successor 3),(183,.successor 4),(4989,.both 5 6),(7923,.nested 6 7)],0x10000000ebfeae2a10000000d1b16f3a10000000ac56b1b4100000009afd120a10000000a4d50f3a1000000091e02a631000000091f01982100000007fa3172f1000000088c2a28a100000006d6856a6100000005b2c15811000000048efb2151000000036b44f7a100000003cc8b98c100000002d9654ee10000000123c46201000000087b32c7a100000007684109a10000000520bf98a1000000048ef11e3100000003fd021bf1000000048efad1a1000000036b384461000000024774321100000001b5902c510000000123bc33a100000001b5a450910000000123bfdd21000000000000000,0x7000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,11,23,3],⟨[0,1],[]⟩⟩,[(12554,.height 7),(44223,.vote 2 3),(12622,.vote 5 6),(17587,.vote 6 7),(141,.nested 2 3),(247,.successor 3),(177,.successor 4),(4810,.both 5 6),(7639,.nested 6 7)],0x10000000dcaf9f4c10000000ca28466c10000000a6258b4e10000000956be8ac100000009ee6be34100000008ca06a0e100000008cb24044100000007b0da09a1000000083d6e5b0100000006978d41c1000000057e38eea10000000465015ae1000000034bbb62c100000003a996508100000002bf34c85100000001193d12010000000724530cc100000004f1ca42c100000004651258e100000003d8844aa10000000465189c01000000034bd60bc1000000023281b8a100000001a5e8ade10000000119413ec100000001a5f57f210000000119538e41000000000000000,0xe0000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,11,23,5],⟨[0,1],[]⟩⟩,[(8828,.height 7),(1798,.vote 1 2),(45895,.vote 2 3),(17701,.vote 5 6),(16827,.vote 6 7),(123,.successor 3),(123,.successor 4),(3348,.both 5 6),(5357,.nested 6 7)],0x100000009917bcb0100000008986e780100000007b5dc26410000000698404e01000000067f9e2701000000058d9b28410000000683230801000000056e53f48100000005d1a4084100000004a7b71c81000000038d6bd9c1000000031a78f8810000000253dafc0100000002960b2f0100000001f0893ea100000000c69cba0100000004381ae141000000037dcd66010000000368b0200100000002b72f6981000000031a7f7d410000000253e0ee810000000129f1278100000000c6a188010000000129eba94100000000c69dde81000000000000000,0x40000000000120000000000040000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,11,23,7],⟨[0,1],[]⟩⟩,[(8361,.height 7),(3492,.vote 1 2),(47959,.vote 2 3),(15716,.vote 5 6),(15993,.vote 6 7),(117,.successor 3),(117,.successor 4),(3171,.both 5 6),(5074,.nested 6 7)],0x1000000090ffa93e100000008241db7e100000006f2c08021000000063f0043e100000006278a67e1000000054258975100000005e2551ee10000000524c702d10000000582c4932100000004689224a1000000035d48c87100000002f06fcaf100000002344891e1000000027303ce4100000001d636ca1100000000bc156a01000000034eaa9be100000002927c0fd100000002f079a021000000023451e6a1000000011a3a41f100000000bc1dbde1000000011a2f457100000000bc166ae1000000000000000,0x3000000000000000000000400000000000,6⟩,
  ⟨⟨[0,0,1,1,7,11,23,9],⟨[0,1],[]⟩⟩,[(5641,.height 5),(5641,.height 6),(5641,.height 7),(69598,.vote 2 3),(10133,.vote 5 6),(3347,.vote 6 7)],0x10000000f9f4098010000000dbb14d7010000000bb6a1e70100000009f2bd55010000000a5e55470100000008aff57f0100000009bcf15c01000000080e9194010000000951596a01000000076d2da901000000060aed2f0100000004f373c60100000003b696d4810000000469bb6d010000000326f397010000000142c7d601000000064de72e01000000050b1f580100000005ac8343010000000469bb6d0100000003c857820100000002858fac0100000001e42bc1010000000142c7d6010000000142c7d601000000000000000,0x8e0000400008000,6⟩,
  ⟨⟨[0,0,1,1,7,11,23,11],⟨[0,1],[]⟩⟩,[(4935,.height 5),(4935,.height 6),(4935,.height 7),(67021,.vote 2 3),(11431,.vote 5 6),(6743,.vote 6 7)],0x10000000e56fa82010000000caf6773010000000b07d4640100000009604155010000000a7aa35f0100000008d3105001000000096041550100000007b8ae46010000000845df4b01000000069e4c3c010000000583ea32010000000469882801000000034f261e0100000003dc57230100000002c1f51901000000011a620a01000000046988280100000003dc572301000000034f261e010000000234c4140100000001a7930f01000000011a620a01000000011a620a01000000000000000,0x3380000300000020000,6⟩,
  ⟨⟨[0,0,1,1,7,11,23,13],⟨[0,1],[]⟩⟩,[(4087,.height 5),(4087,.height 6),(4087,.height 7),(5750,.vote 1 2),(60208,.vote 2 3),(12190,.vote 5 6),(6028,.vote 6 7),(3562,.both 1 2)],0x10000000ab5f1102100000009c48d37410000000a3419a35100000007c3cf650100000007b05fade100000005d533f881000000089e9c3141000000066505260100000006d9f33b01000000057b28fc0100000003d476264100000003a770a80100000002bd947e0100000003328293010000000248a6690100000000e9dc2a0100000004f72b8941000000033282930100000002bd947e01000000015eca3f0100000000e9dc2a0100000000e9dc2a01000000000000000,0xc1000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,23,15],⟨[0,1],[]⟩⟩,[(3819,.height 5),(3819,.height 6),(3819,.height 7),(11423,.vote 1 2),(56339,.vote 2 3),(14351,.vote 5 6),(6430,.vote 6 7)],0x10000000b18d2fa0100000009d109670100000008893fd4010000000741764101000000081bfca30100000006d4331001000000074176410100000005f9acae010000000666efdf01000000051f264c0100000004449fea01000000036a198801000000028f93260100000002fcd6570100000002224ff50100000000da86620100000002fcd65701000000028f9326010000000147c9930100000000da86620100000000da866201000000000000000,0x20800400000800000,5⟩,
  ⟨⟨[0,0,1,1,7,11,23,23],⟨[0,1],[2]⟩⟩,[(29659,.vote 1 2),(31836,.vote 2 3),(12966,.vote 5 6),(7583,.vote 6 7),(127,.successor 3),(3443,.both 5 6),(5408,.nested 6 7),(8978,.late 2 8)],0x100000008e8f439e100000007ebb990e10000000637172ef100000005e2bb8ae100000005e88d6f21000000057c913351000000054a31e22100000004de35a65100000005fc0f3fa100000004c99d8aa10000000373a0f07100000002d54563710000000264d5a6e100000002a8e33b4100000001fea01a1100000000cc46ec0100000003311705a10000000264c8c6a100000000cc47cee1000000013263807100000000cc3928e1000000000000000,0x480000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,23,23],⟨[0,1,2],[3]⟩⟩,[(28377,.vote 1 2),(33657,.vote 2 3),(13358,.vote 5 6),(7510,.vote 6 7),(3198,.both 5 6),(5116,.nested 6 7),(8549,.late 3 8),(235,.slope 3 4)],0x1000000077488c2c100000005d8526621000000058b5b44c1000000058cdec5e10000000529239d2100000004fa8011e10000000496c4e92100000005c1265a41000000049a858c41000000033ff5586100000002ad96a461000000024d4262c1000000028ecb788100000001eb192f7100000000c470160100000003119e0d41000000024d354a4100000000c46236c10000000126a8846100000000c470dcc1000000000000000,0x1200000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,23,23],⟨[0,1,2,3],[]⟩⟩,[(942,.height 5),(1940,.height 7),(58229,.vote 1 2),(25825,.vote 2 3),(7713,.vote 5 6),(4597,.vote 6 7),(753,.nested 6 7)],0x10000000239a306c100000001e72ea0c1000000021eaf9cc100000001cc3b36c100000001e72ea0c10000000194ba3ac100000001c538c7c1000000016d6199010000000127526ac100000000efd16ec100000000bdb33b8100000000c8b3650100000000984727810000000043ebb20100000000d77fd8c100000000a19e83010000000035dbd7810000000050da3e010000000035e6d401000000000000000,0x1189fdfefeee02072820000003d480200048040024006,13⟩,
  ⟨⟨[0,0,1,1,7,11,23,31],⟨[0,1],[]⟩⟩,[(1963,.height 5),(1963,.height 6),(3004,.height 7),(27305,.vote 1 2),(46082,.vote 2 3),(12669,.vote 5 6),(7014,.vote 6 7)],0x100000006fbd31b0100000006358e4501000000056f496f0100000004a904990100000005371ffe010000000470db280100000004a904990100000003e2bfc301000000041ae934010000000354a45e0100000002e4517c01000000025636170100000001c81ab20100000001f15fe1810000000163447c8100000000abe3e8010000000150f8a601000000007052e201000000007052e201000000000000000,0x804101200800000000100080480800,7⟩,
  ⟨⟨[0,0,1,1,7,11,23,43],⟨[0,1],[]⟩⟩,[(5262,.height 6),(5262,.height 7),(11798,.vote 1 2),(65339,.vote 2 3),(12339,.vote 5 6)],0x100000009ff4caa0100000008d234960100000007a51c82010000000678046e01000000070e90780100000005e17864010000000678046e01000000054aec5a0100000005e178640100000004b460500100000004b460500100000003eba5980100000002f0bc3201000000025a30280100000001c3a41e01000000012d181401000000025a30280100000001c3a41e01000000012d181401000000000000000,0x1e48851001800000300000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,11,23,47],⟨[0,1],[]⟩⟩,[(4849,.height 6),(4849,.height 7),(15073,.vote 1 2),(62914,.vote 2 3),(12314,.vote 5 6)],0x100000009366d53010000000820f70d01000000070b80c70100000005f60a810100000007f2b8ac0100000005f60a810100000005f60a810100000004e0943b01000000056b4f5e010000000455d9180100000004b255da01000000039cdf940100000002b5a7af01000000022aec8c0100000001a0316901000000011576460100000001a03169010000000115764601000000000000000,0x7040610002100000800000000,7⟩,
  ⟨⟨[0,0,1,1,7,11,23,63],⟨[0,1],[]⟩⟩,[(2244,.height 6),(4645,.height 7),(32367,.vote 1 2),(54883,.vote 2 3),(5861,.vote 5 6)],0x100000006a92b700100000005e412e501000000051efa5a010000000459e1cf0100000005c63812810000000459e1cf010000000459e1cf010000000394c944010000000394c9440100000002cfb0b9010000000376ee718100000002b1d5e68100000001ecbd5b81000000021393fc01000000018eaefd010000000109c9fe010000000080671801000000000000000,0x6121040080003000000001c9020610080018000,8⟩,
  ⟨⟨[0,0,1,1,7,11,23,87],⟨[0,1],[]⟩⟩,[(11757,.height 7),(46990,.vote 2 3),(22374,.vote 5 6),(2191,.nested 2 3),(1377,.successor 3),(2739,.successor 4),(7655,.both 5 6),(4916,.successor 6)],0x10000000bcd69b3a10000000ab41c26e10000000860b77f6100000007a53be4610000000848b4a5a100000006e178f81100000006e84ac061000000061dc7501100000006e195bc21000000055a1c732100000003d29df231000000030ee8a0b1000000024b345a610000000518cdb64100000003d2965b31000000018771f601000000024b2852b100000001876cb961000000000000000,0x400014c000000,6⟩,
  ⟨⟨[0,0,1,1,7,11,23,95],⟨[0,1],[]⟩⟩,[(12920,.height 7),(50415,.vote 2 3),(16768,.vote 5 6),(4836,.nested 2 3),(2695,.successor 4),(7531,.both 5 6),(4836,.successor 6)],0x10000000c4c0387e10000000afcf59ae1000000088d4c9f6100000007d47dd4e10000000b6b3f51310000000984d7e841000000084f0022e1000000073a4c29d100000006ed2708a10000000652f8d1a1000000054419bbf1000000039d207bf100000002b5d40be1000000051ea84461000000048476995100000001ce91f80100000001ce99b5e1000000000000000,0x90000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,23,127],⟨[0,1],[]⟩⟩,[(11392,.height 7),(60387,.vote 2 3),(28221,.vote 5 6)],0x10000000cbb4700010000000b755980010000000a2f6c000100000008e97e80010000000a2f6c000100000008e97e800100000008e97e800100000007a391000100000007a3910001000000065da38001000000065da380010000000517b6000100000003d1c880010000000517b6000100000003d1c88001000000028bdb0001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,2],⟨[0,1],[]⟩⟩,[(17280,.height 7),(37397,.vote 2 3),(3583,.vote 5 6),(18806,.vote 6 7),(6241,.nested 2 3),(6241,.wait 5 6 5),(10454,.nested 6 7)],0x1000000115cc61fd10000000f504164110000000bd7d908a10000000ab407fa110000000fe68817a10000000de567fae10000000ba32d84c10000000a1050812100000008fe0f9411000000083ac3c571000000095f61f181000000061a63ec810000000493ca070100000003d07f04310000000186963c0100000009bbd6f3d100000008729d5611000000055726c3e1000000088e5a28e10000000557261341000000046a4ce011000000046a4c2f7100000004cb9f3d810000000249ec568100000001869d8f0100000001869c2dc1000000000000000,0x40000000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,3],⟨[0,1],[]⟩⟩,[(16835,.height 7),(38573,.vote 2 3),(3821,.vote 5 6),(18425,.vote 6 7),(6080,.nested 2 3),(6080,.wait 5 6 5),(10185,.nested 6 7)],0x10000001066cdc8210000000ef97ca9e10000000b946abdb10000000a78d243410000000f85c67f010000000d90dc22910000000b5fe6590100000009d76972c100000008d0f4bea10000000812abc2e10000000921994b0100000005f22be74100000004759ea38100000003b74fd701000000017c841c0100000008492a2be10000000534078a81000000085d0dc0910000000534009cc1000000045b686aa1000000045b617ce100000004ac0cf701000000023ae1a141000000017c966b81000000017c889001000000000000000,0x4000000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,5],⟨[0,1],[]⟩⟩,[(12162,.height 7),(47741,.vote 2 3),(4764,.vote 5 6),(19167,.vote 6 7),(4169,.nested 2 3),(165,.successor 4),(4500,.both 5 6),(7332,.nested 6 7)],0x10000000c0c2b1e810000000ace07a34100000009353ebe1100000007f24a52010000000b4813f851000000097087e5a100000008e0fb8b81000000075ec415c100000006bca1bcc100000006326e1941000000061dc259c10000000451854e41000000033d2ad88100000002b2fd9da100000001145ff401000000049dc9d78100000003da4b748100000004bf67cc8100000003c76050c1000000033d447b01000000033d40d181000000019e956c4100000001146af08100000001146af081000000000000000,0x40000010000000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,7],⟨[0,1],[]⟩⟩,[(12061,.height 7),(50675,.vote 2 3),(5104,.vote 5 6),(17929,.vote 6 7),(2335,.nested 2 3),(164,.successor 4),(4462,.both 5 6),(7271,.nested 6 7)],0x10000000c85e765010000000b3d898141000000094662c1c10000000869ffacc10000000a747717a100000008d3d6dbf10000000870f6f5410000000759fa5ae10000000725862001000000063584748100000005902152610000000448683a2100000003364c674100000002ad36407100000001121604010000000439229c4100000003bf679361000000039d4ccac10000000336562141000000019b3130210000000112205f4100000001121562c1000000000000000,0x80000200000000,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,9],⟨[0,1],[]⟩⟩,[(8430,.height 5),(15174,.height 7),(46929,.vote 2 3),(1614,.vote 5 6),(5934,.vote 6 7),(15174,.nested 2 3),(6744,.nested 6 7)],0x100000012079693810000000fd0ce24010000000b9379e7010000000a94705a010000001745352a810000001345affca10000000ed441cc010000000c1d2d5e0100000008bfec690100000009b11b93010000000da92be101000000078979500100000005a71afc0100000004b5ebd20100000001e25e54010000000fbbbbda810000000cad65d6a1000000085870b601000000067612620100000004fb2fc101000000080210e50100000002d38d7e0100000001e25e540100000001e25e5401000000000000000,0x2040000,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,11],⟨[0,1],[]⟩⟩,[(7516,.height 5),(13529,.height 7),(46528,.vote 2 3),(3072,.vote 5 6),(9814,.vote 6 7),(13529,.nested 2 3),(6013,.nested 6 7)],0x1000000105943eae10000000e5fee12a10000000a9842af2100000009a6dd2341000000147ef893110000001151db23810000000d2ac7ec010000000afbafdec1000000081328332100000008ea32dbe10000000c2e0afe8100000006b84c1e41000000050a38a18100000004332c240100000001ae11a8010000000b709d578100000005e146f3c100000004b706b7e10000000723d6068100000002851ffa4100000001ae15518100000001ae11a801000000000000000,0x110400800,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,11,31,13],⟨[0,1],[]⟩⟩,[(6045,.height 5),(10881,.height 7),(52668,.vote 2 3),(4528,.vote 5 6),(10163,.vote 6 7),(4654,.gap 1 3),(6227,.nested 2 3),(4836,.nested 6 7)],0x10000000bcda988410000000a9b18b28100000009e802c0010000000809e4cd0100000010242e38d10000000c55ddd9510000000c2162070100000009103b7e0100000006d6dc37010000000783cf1e010000000839b2d6810000000567973801000000040db16a010000000360be83010000000159e5ce01000000071ed7f30100000004baa45101000000040db16a010000000206d8b5010000000159e5ce010000000159e5ce01000000000000000,0x104100000,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,15],⟨[0,1],[]⟩⟩,[(5676,.height 5),(10216,.height 7),(55484,.vote 2 3),(3663,.vote 5 6),(10206,.vote 6 7),(6782,.gap 1 3),(3434,.nested 2 3),(4540,.nested 6 7)],0x10000000a1b8d5481000000092f798a0100000009bdecd30100000007780125010000000ec8d218e10000000ac631b7a10000000b9becfd010000000871a7ca010000000652ae530100000006f50b4401000000070c79cd0100000005130c270100000003ce4af201000000032bf554010000000144c888010000000470993d0100000003c915f00100000001e716d3010000000144b9e2010000000144c88801000000000000000,0x510400000,6⟩,
  ⟨⟨[0,0,1,1,7,11,31,23],⟨[0,1],[]⟩⟩,[(3124,.height 5),(5623,.height 7),(12886,.vote 1 2),(56089,.vote 2 3),(12024,.vote 5 6),(7754,.vote 6 7),(2499,.nested 6 7)],0x10000000884c76b41000000078a867a41000000069045894100000005960498410000000636e4ad41000000053ca3bc410000000596049841000000049bc3a741000000053ca3bc41000000043082fd01000000034821da4100000002a741c5410000000218417e8100000001bee44c0100000000b2c1b80100000002cafdb84100000002183dd50100000000b2be0e8100000000b2c1b801000000000000000,0x82002020000600024024040000000000,6⟩,
  ⟨⟨[0,0,1,1,7,11,31,31],⟨[0,1],[]⟩⟩,[(3832,.height 5),(6898,.height 7),(14528,.vote 1 2),(60767,.vote 2 3),(3710,.vote 5 6),(7199,.vote 6 7),(3066,.nested 6 7)],0x10000000a732f69810000000940328b81000000080d35ad8100000006da38cf81000000079f934581000000066c96678100000006d6b7980100000005a3baba010000000604a7594100000004e7987ec100000004069cab8100000003414235810000000291d5c30100000002242c080100000000db44d0010000000291dd160100000000db4c230100000000db44d001000000000000000,0x4101804000,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,43],⟨[0,1],[]⟩⟩,[(10404,.height 6),(10404,.height 7),(68787,.vote 2 3),(10404,.nested 2 3)],0x1000000102e724f010000000e258a42010000000b3d63540100000009b081c40100000012bfc7e5810000000fb26bd2010000000c670c80010000000a13ba280100000007c067d00100000007c067d0010000000cdcdf76c100000007c067d00100000005d04ddc01000000037cfb84010000000253525801000000078ecb9e01000000037cfb84010000000253525801000000000000000,0x820100802000,6⟩,
  ⟨⟨[0,0,1,1,7,11,31,47],⟨[0,1],[]⟩⟩,[(9510,.height 6),(9510,.height 7),(71470,.vote 2 3),(677,.gap 1 3),(8833,.nested 2 3)],0x10000000e8b8aedc10000000cbdec7d810000000a6ce06c0100000008db5c560100000011173cbae10000000e28b395810000000b7cf5be0100000009360e1c010000000715e378010000000715e378010000000badd72b810000000715e3780100000005506a9a0100000003303ff60100000002202aa40100000003303ff60100000002202aa401000000000000000,0x20802102002000,6⟩,
  ⟨⟨[0,0,1,1,7,11,31,63],⟨[0,1],[]⟩⟩,[(6328,.height 6),(4353,.height 7),(16375,.vote 1 2),(72943,.vote 2 3)],0x100000009d0b8d601000000089f22db01000000076d8ce001000000063bf6e501000000089f22db01000000063bf6e501000000063bf6e501000000050a60ea01000000050a60ea0100000003d8caef01000000055f22e981000000042d8cee8100000002fbf6f38100000001759ef90100000000f914a601000000016a175001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,95],⟨[0,1],[]⟩⟩,[(14590,.height 7),(52990,.vote 2 3),(13083,.vote 5 6),(2762,.nested 2 3),(2762,.successor 4),(8287,.wait 5 6 5),(5525,.successor 6)],0x10000000db108b9a10000000c235dbf210000000a5a58ad210000000956f74f210000000b5b2333a1000000096d2d40410000000956f74f21000000081acdb741000000071795f221000000071789a54100000005384c4901000000040d6f7f01000000030a1cc7010000000510b5c6510000000206b416010000000206aa2241000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,11,31,127],⟨[0,1],[]⟩⟩,[(16349,.height 7),(83651,.vote 2 3)],0x10000001071bcdf010000000e9dfd38010000000cca3d91010000000af67dea010000000cca3d91010000000af67dea010000000af67dea010000000922be43010000000922be4301000000074efe9c010000000922be4301000000074efe9c01000000057b3ef501000000057b3ef50100000003a77f4e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,11,43],⟨[0,1],[]⟩⟩,[(21730,.height 6),(51752,.vote 2 3),(736,.nested 2 3),(4972,.successor 3),(12523,.both 4 5),(8287,.successor 5)],0x100000010e04174e10000000f0611dae10000000ed16d4ae10000000c04de22d10000000d97005c710000000d053de1110000000ac1bd0b210000000a040c9a01000000060269caf10000000481ca38e10000000a0410c9410000000783116dd1000000030136f2010000000481d5a4f100000003013d65e1000000000000000,0xc000,5⟩,
  ⟨⟨[0,0,1,1,7,11,47],⟨[0,1],[]⟩⟩,[(20486,.height 6),(55633,.vote 2 3),(4273,.successor 3),(11940,.both 4 5),(7668,.successor 5)],0x10000000ff10687810000000e212af8810000000e212af8810000000b75ea4cc10000000cd00b07210000000c5eed41c10000000a4f1a1b81000000098cd7fb0100000005bafa5041000000044c36268100000009d4d304e1000000072999ac2100000002dd73ac0100000002dd6daa81000000000000000,0xc000,5⟩,
  ⟨⟨[0,0,1,1,7,11,63],⟨[0,1],[]⟩⟩,[(22172,.height 6),(67851,.vote 2 3),(9977,.vote 4 5)],0x100000013d2c4a00100000011586c0c0100000010349bf2010000000d812c9f0100000010dfe02f010000000e9e9e5a010000000e0fe57c810000000b958ce88100000009e9625001000000076f09bc0100000009e9625001000000076f09bc0100000004f4b12801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,13,2],⟨[0,1],[]⟩⟩,[(6757,.height 6),(25290,.vote 1 2),(36680,.vote 2 3),(27048,.vote 5 6),(100,.successor 3),(2717,.both 5 6),(1409,.slope 4 5)],0x1000000057feaf81100000004bbbf008100000003ad007a210000000327f5616100000004996e5761000000031c83b16100000002e8d01bb1000000025e0e5e6100000002d755bb610000000235be8b61000000022a074b910000000193d8452100000000f298f9210000000164e76d91000000011a07f2910000000078d74c91000000006d659c9100000000283cc6210000000078d74c9100000000508c992100000000509fa601000000000000000,0x820e0f02000060320000003820780f04000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,13,3],⟨[0,1],[]⟩⟩,[(6791,.height 6),(24821,.vote 1 2),(37595,.vote 2 3),(26553,.vote 5 6),(100,.successor 3),(2727,.both 5 6),(1413,.slope 4 5)],0x1000000057bbbc5d100000004c209738100000003b205a861000000032c430421000000049fae06210000000320d1542100000002ece1a611000000026162fb2100000002db68c6210000000238f5dc21000000022cae81b10000000195b7c96100000000f4034d61000000011b23a6b100000000796084b1000000006deed4b1000000002882226100000000796084b10000000050ef41610000000050da3e01000000000000000,0x80c1c1e040000c06000000e083c0f04000,9⟩,
  ⟨⟨[0,0,1,1,7,13,5],⟨[0,1],[]⟩⟩,[(7819,.height 6),(19861,.vote 1 2),(43338,.vote 2 3),(23743,.vote 5 6),(3224,.nested 5 6),(2015,.slope 4 5)],0x1000000063bef9201000000055c3b810100000003eb37bb01000000039cd35f01000000052e1cdd01000000036eb4bb0100000002f474580100000002a60ffc01000000033e44d401000000028127be0100000002272d130100000001d8c8b7010000000106ed920100000000e699340100000000acf2e70100000000734c9a010000000039a64d0100000000acf2e70100000000734c9a0100000000acf2e70100000000734c9a01000000000000000,0x230704003010060714040010002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel

section
namespace Bulk.Sheets.Split11242
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def q : Query := ⟨⟨[0,0,1,1,7,13,7],⟨[0,1],[]⟩⟩,[(6448,.height 5),(274267,.height 6),(963636,.vote 1 2),(2198027,.vote 2 3),(1555194,.vote 5 6),(2427,.slope 4 5)],0x1000000f9442b8701000000d9e4d97601000000ba127cb6010000009b26355401000000d9e4d976010000009b263554010000009ab32aa5010000007bc6e343010000009a9b5592010000007b817362010000005d4fb5e8010000003e636e86010000003d4daf02010000000159200d0100000000a0a57d010000000159200d0100000000e6155e01000000008adfc201000000000000000,0x7fffffffffbffffbffffffffeffffbffffffff7fff7fffffff7ffdffffffeffeffffffdff7fffff7f7ffffbeffffddfffdbffefff7fec0e3fff7ff8e1613c73c8d8c930a03fffffffffffffffffdfffffffffbffffffffffffffffeffffffffeffffffffffffffffdffffffff7fffffffffffffffbfffffff7ffffffffffffffefffffff7ffffffffffffff7fffffeffffffffffffff7fffffbfffffffffffff7ffffeffffffffffffefffff7fffffffffffdffffbfffffffffff7fffbffffffffffdfffbffffffffff7ffbfffffffffbffbffffffffeffbffffffffbfbfffffffefdfffffffdefffffffbbffffffb7fffffeff7ffffb847fffeffff3c39817fffdfffffffbffffffffffffefffffffffffffffbfffffffffffffffeffffffffffffffffefffffffffffffffffbffffffffffffffffefffffffffffffffffdfffffffffffffffffbffffffffffffffffefffffffffffffffffbffffffffffffffffdffffffffffffffffeffffffffffffffffeffffffffffffffffdffffffffffffffff7fffffffffffffffbfffffffffffffffbfffffffffffffff7ffffffffffffffdffffffffffffffeffffffffffffffeffffffffffffffdfffffffffffffefffffffffffffeffffffffdffffbfffffffeffffbfffffffbfffdfffffff7ffeffffffefffbfffffffff7fffffffefffffffeffffffefffffefffff7ffffff7ffffffc147ffffffffffdfffffbffffffffff7ffffbfffffffffbffff7ffffffff7fffbfffffffefffdfffffffbffdffffffdffbfffffeff7ffffefdffffdf7fffddfffd7ffbffdffef0c7fffeffff3c73c8cffffffffffeffff7fffffffffbfff7ffffffffefff7ffffffff7feffffffff7fbffffffefeffffffdf7fffffbbffffebffff3fff7fffbff70c03fffffffffffffffffbfffffffdfffffffffffffffff7ffffffdffffffffffffffff7ffffff7ffffffffffffffeffffffbffffffffffffffbfffffbfffffffffffffdfffff7ffffffffffffeffffdffffffffffffbfffeffffffffffff7fff7ffffffffffdfff7ffffffffff7ff7fffffffffdff7ffffffffeff7ffffffffbf7fffffffef7fffffff77ffffffebffffffbffbfffee01c64202,86⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem setup : q.ready = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def j2327 : Stop := ⟨2327,4173,[13,14,15,16,17],0x8fffffe248e7d28a00000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000005e000019944c37dcc0000000000000000000000000000000000000000005e000000000000000000000000000000000000000000000000000000000000000000000000000000000004dfffff1f6e2c281c0000000000000000000000000000000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000037e0000e3455cae98c0000000000000000000000000000000000000000037e00000000000000000000000000000000000000000000000000000000000000000000000000000000002080000d175cf3081000000000000000000000000000000000000000000208000000000000000000000000000000000000000000000000000000000000000000000000000000000152a0007f308464add40000000000000000000000000000000000000000152a,1⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem hit2327 : Stop.valid q.machine [] 0x0 78 j2327 = true := by
  decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem k2327 : Stop.Claim q.machine j2327 := Stop.prove (Stop.nil q.machine) hit2327
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def j3 : Stop := ⟨3,1224,[0,1,3,5,7,8,9,11,12,13,14,15,16,17],0x1f5f52110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffe97241d0fa000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffff922d73f948000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000004a69fee608000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fffffa810648ce8000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000009fffff08fcf454e40000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000003affffdf93a4b5dae0000000000000000000000000000000000000000003b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fffff29d33e98500000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000a8ffffb83fd1c01da000000000000000000000000000000000000000000a90000000000000000000000000000000000000000000000000000000000000000000000000000000000009fffffddffe412040000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000003b00003300907361e0000000000000000000000000000000000000000003b0000000000000000000000000000000000000000000000000000000000000000000000000000000000025fffffb8f3c85f9c0000000000000000000000000000000000000000002600000000000000000000000000000000000000000000000000000000000000000000000000000000001040000bec334531680000000000000000000000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000a900003732463baca000000000000000000000000000000000000000000a900000000000000000000000000000000000000000000000000000000000000000000000000000000003900000e937053b92000000000000000000000000000000000000000000390,0⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem hit3 : Stop.valid q.machine [] 0x0 69 j3 = true := by
  decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem k3 : Stop.Claim q.machine j3 := Stop.prove (Stop.nil q.machine) hit3
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def j4407 : Stop := ⟨4407,5896,[1,3,5,7,8,9,11,12,13,14,15,16,17],0x3ebea4220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffc52acfba840000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000021491530e4000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fffffc699610e540000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000004fffff81deefa542000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000019fffff16209f1fc40000000000000000000000000000000000000000001a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fffff98e67e95c4000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000040ffffe48cd93913a000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000004fffffef39893ad200000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0000173fbdcb3e40000000000000000000000000000000000000000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffe4528652e0000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000060000049fba5bb2600000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000167024e86ca000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000128000051a609d5a5000000000000000000000000000000000000000000128,0⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem hit4407 : Stop.valid q.machine [] 0x0 75 j4407 = true := by
  decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem k4407 : Stop.Claim q.machine j4407 := Stop.prove (Stop.nil q.machine) hit4407
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def j2 : Stop := ⟨2,4406,[0,1,3,5,7,8,9,11,12,13,14,15,16,17],0xfffffe19a6d4cba000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000002fffffa4cf47e62e000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fffff520c29af3c000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000005235a1691c000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fffff9636215e28000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000008fffff1675662dba000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000027ffffe8dc403561000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dfffff62bc3a25dc0000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000005affffd8570f3541e0000000000000000000000000000000000000000005b0000000000000000000000000000000000000000000000000000000000000000000000000000000000008fffffdfda4a2c8a0000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000280000240c0261e90000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000017fffffcd889f6650000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000084000064662f674e800000000000000000000000000000000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00001e5c9b2ba0e0000000000000000000000000000000000000000005b0000000000000000000000000000000000000000000000000000000000000000000000000000000000180000064931300a0000000000000000000000000000000000000000000180,1⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem hit2 : Stop.valid q.machine [j3,j2327] 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008 72 j2 = true := by
  decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem k2 : Stop.Claim q.machine j2 := Stop.prove (Stop.cons k3 (Stop.cons k2327 (Stop.nil q.machine))) hit2
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def j1 : Stop := q.root
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem hit1 : Stop.valid q.machine [j4407,j2] 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004 33 j1 = true := by
  decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem k1 : Stop.Claim q.machine j1 := Stop.prove (Stop.cons k4407 (Stop.cons k2 (Stop.nil q.machine))) hit1
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem finish : Excluded q.s := Query.done setup k1
end Bulk.Sheets.Split11242
end
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,13,9],⟨[0,1],[]⟩⟩,[(15099,.height 6),(13672,.vote 1 2),(45550,.vote 2 3),(1287,.vote 5 6),(6268,.both 1 2),(3024,.gap 1 3),(9292,.nested 5 6),(5807,.slope 4 5)],0x100000006361737c1000000059d21bb8100000009177b6b8100000004367dc0010000000760113a2100000003ad45460100000008076039c1000000037600680100000003905a0301000000037600680100000006dea901c1000000033eb2b101000000014c477a01000000042094c68100000000a63549810000000458fce3e100000000a6326301000000014c5620010000000420790081000000014c477a01000000000000000,0x3c00200002,6⟩,
  ⟨⟨[0,0,1,1,7,13,11],⟨[0,1],[]⟩⟩,[(7877,.height 5),(3939,.height 6),(31669,.vote 1 2),(48449,.vote 2 3),(4127,.vote 5 6),(3939,.slope 4 5)],0x100000007ec59d001000000069a4ad80100000004d7911a0100000003f62ce801000000069a4ad80100000003f62ce801000000038582220100000002a41df00100000003857acf0100000002a41df0010000000314deaf0100000002337a7d0100000000e164320100000001520052010000000070a3730100000000e1558c0100000000e1643201000000000000000,0xf00002400,6⟩,
  ⟨⟨[0,0,1,1,7,13,13],⟨[0,1],[]⟩⟩,[(10917,.height 6),(27080,.vote 1 2),(47313,.vote 2 3),(3773,.vote 5 6),(6718,.nested 5 6),(4199,.slope 4 5)],0x100000007821400810000000649bd8181000000047afa194100000003d91083810000000649bd818100000003d91083810000000372b0a0c100000002d0c70b010000000360ee1e8100000002d0c70b010000000320e54c010000000258abf90100000000f044ca0100000000f03d770100000000781b120100000000f03d77010000000168672f0100000000f044ca01000000000000000,0x3c00060002,6⟩,
  ⟨⟨[0,0,1,1,7,13,15],⟨[0,1],[]⟩⟩,[(5275,.height 5),(4828,.height 6),(28166,.vote 1 2),(50455,.vote 2 3),(8638,.vote 5 6),(2637,.slope 4 5)],0x1000000076301e6810000000641f5518100000004d56f728100000003ffdc27810000000641f5518100000003ffdc278100000003b462dd8100000002decf9281000000039512820100000002bf77e40100000002eb8386810000000215f03b81000000011442a801000000004b809d010000000096f294010000000096e3ee01000000000000000,0x1e4000868020,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,2],⟨[0,1],[]⟩⟩,[(8756,.height 7),(3146,.vote 1 2),(48671,.vote 2 3),(14607,.vote 5 6),(15940,.vote 6 7),(122,.successor 3),(122,.successor 4),(3321,.both 5 6),(5313,.nested 6 7)],0x100000009ef7d926100000008d277dfa1000000067ffd9821000000068a76422100000007800d5a21000000067584ee210000000581fddd710000000562f894b100000005c57beba1000000049dfd8ee10000000385fbaad10000000313fa7c91000000024efe18210000000290b425c100000001ec88234100000000c502920100000005b3ef6f6100000004f96b05a100000003766bfa2100000003617aa62100000002b16f95b10000000313f2eca1000000024ef5d8e10000000127740f9100000000c4f8f4210000000127848a5100000000c503f0a1000000000000000,0x68000000000910000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,13,23,3],⟨[0,1],[]⟩⟩,[(8421,.height 7),(5435,.vote 1 2),(49158,.vote 2 3),(14301,.vote 5 6),(14147,.vote 6 7),(117,.successor 3),(117,.successor 4),(3194,.both 5 6),(5110,.nested 6 7)],0x1000000094504cec1000000087bfd2f4100000006404ca541000000064a57724100000007f58253a1000000063641d841000000054c0c0661000000052e3133e1000000058cfc5e410000000470d090c10000000363748c2100000002f5ce7aa1000000023862b94100000002778d558100000001d9b256d100000000bd74fa0100000004c8b44d410000000354838a4100000003406df041000000029717c8e100000002f5e2f341000000023871a2c1000000011c2a09a100000000bd78c541000000011c35062100000000bd801841000000000000000,0x60000000001000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,5],⟨[0,1],[]⟩⟩,[(13325,.height 7),(45069,.vote 1 2),(10738,.vote 5 6),(17184,.vote 6 7),(173,.both 1 2),(186,.successor 3),(186,.successor 4),(5053,.both 5 6),(8086,.nested 6 7)],0x10000000c79f6a5310000000b075df4c10000000b201db07100000009f455f5210000000c48d6bd810000000957906541000000095e659cf100000008329bcc3100000008c87218e10000000706bc5d6100000005db072bb100000004af3930110000000383629c2100000003e73ca4c100000002ed66d761000000012bc72a0100000005db1d73710000000545394d2100000004af48f4f1000000041962b93100000004af3905e1000000038366df610000000257b1adb100000001c1c74711000000012bd4482100000001c1a65191000000012bbe4f21000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,7],⟨[0,1],[]⟩⟩,[(6820,.height 7),(23499,.vote 1 2),(37092,.vote 2 3),(12601,.vote 5 6),(13073,.vote 6 7),(95,.successor 3),(95,.successor 4),(2587,.both 5 6),(4138,.nested 6 7)],0x1000000076449f1e100000006a3e292e100000005100d39e1000000051834a0e1000000064d82c1e100000004ccb403e1000000044a374fd100000004320e0251000000047eccbd210000000398a50fa100000002be873ff10000000265bc897100000001cc5178e100000001ff8e7141000000017fac6b510000000099771c0100000002b25830e10000000218ed20510000000265abdb2100000001cc3fbba100000000e612c37100000000996340e100000000e633b8f100000000997939e1000000000000000,0x140000000000000000000480000000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,9],⟨[0,1],[]⟩⟩,[(4687,.height 5),(4687,.height 6),(4687,.height 7),(12609,.vote 1 2),(50997,.vote 2 3),(10481,.vote 5 6),(2479,.vote 6 7),(4687,.both 1 2),(4687,.gap 1 3)],0x100000008ba129131000000083dd51b610000000b6268c961000000071ded93010000000a4960986100000006bf4192c10000000ae62b53910000000697d4f6010000000697d4f6010000000611bc590100000007637b9321000000040bd2e6010000000308de2c81000000029e7b1101000000029e7b1101000000010c313a01000000070a62e42100000003be629961000000072af0297100000003aaac4b01000000032493ae0100000004447b3661000000019249d701000000010c313a01000000010c313a01000000000000000,0x708000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,13,23,11],⟨[0,1],[]⟩⟩,[(3750,.height 5),(3750,.height 6),(3750,.height 7),(11965,.vote 1 2),(59973,.vote 2 3),(12522,.vote 5 6),(4290,.vote 6 7)],0x10000000ae57f540100000009a3a1de0100000007f67a9601000000071fe6f20100000008fb677601000000071fe6f20100000006b49d200100000005de097c010000000649534e01000000050775d8010000000430e23401000000035a4e90010000000283baec0100000002ef04be010000000218711a0100000000d693a40100000003c598620100000002ef04be010000000283baec010000000141dd760100000000d693a40100000000d693a401000000000000000,0x4180200000000,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,13],⟨[0,1],[]⟩⟩,[(3608,.height 5),(3608,.height 6),(3608,.height 7),(23777,.vote 1 2),(50770,.vote 2 3),(9708,.vote 5 6),(4079,.vote 6 7),(844,.gap 1 3)],0x10000000a03221c0100000008e59a680100000007cb13bf0100000006aa8b000100000009767c400100000006dad6480100000006ad8c0b0100000005a528f00100000005dc17700100000004d6b5600100000004388d18010000000339ce4001000000026b5ab00100000002a2493001000000020420e80100000000ce739001000000039a64d00100000002d2947801000000026b5ab00100000001cd3268010000000135ad580100000000ce73900100000000ce739001000000000000000,0x610000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,15],⟨[0,1],[]⟩⟩,[(3166,.height 5),(3166,.height 6),(3166,.height 7),(25399,.vote 1 2),(49242,.vote 2 3),(11667,.vote 5 6),(4195,.vote 6 7)],0x10000000933146401000000082356f60100000006b9050e010000000603dc1a01000000082356f6010000000603dc1a0100000005a947a00100000004f41eac01000000054eb32601000000043ef5b8010000000389ccc40100000002d4a3d001000000021f7adc01000000027a0f560100000001c4e6620100000000b528f401000000027a0f5601000000021f7adc01000000010fbd6e0100000000b528f40100000000b528f401000000000000000,0x10c000000100000,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,23],⟨[0,1],[2]⟩⟩,[(40900,.vote 1 2),(14185,.vote 2 3),(12320,.vote 5 6),(8825,.vote 6 7),(539,.both 1 2),(164,.successor 3),(4455,.both 5 6),(6997,.nested 6 7),(11615,.late 2 8)],0x10000000b59ad29110000000a229d720100000006fe776641000000079d30b021000000094f130121000000076dd8d00100000005f62a4851000000064c2ca1d100000007bdffe1e1000000063191ad2100000003e5a061b100000003aa34da710000000318c598e10000000370e5b1410000000294a4503100000001083e7c010000000421252fe10000000318d63921000000010848a0e1000000018c6f9db1000000010844f761000000000000000,0x800002,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,23],⟨[0,1,2],[3]⟩⟩,[(48206,.vote 1 2),(6749,.vote 2 3),(12302,.vote 5 6),(8550,.vote 6 7),(548,.both 1 2),(167,.successor 3),(4534,.both 5 6),(7122,.nested 6 7),(11822,.late 3 8)],0x10000000a0f7f95e1000000071e503e6100000007bff29c41000000097993fe81000000078fc8b2c100000006115023a10000000668eb0d2100000007e155f1c1000000064dd4d34100000003f765eea100000003baf1ef610000000326e896c1000000038087b58100000002a05bb331000000010cefa80100000004340f25c1000000032705db41000000010d0946c1000000019377f4e1000000010cf34dc1000000000000000,0x48000,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,23],⟨[0,1,2,3],[]⟩⟩,[(3134,.height 5),(5641,.height 7),(73630,.vote 1 2),(8909,.vote 5 6),(6178,.vote 6 7),(2507,.nested 6 7)],0x1000000063bfc6341000000059a9878410000000790b48241000000059a9878410000000540ee5e41000000049f8a73410000000540ee5e410000000433f1e501000000034ad2544100000002a96e69410000000219f8f2810000000255c3580100000001c052820100000000b354340100000002cd47a8410000000219f5490100000000b3508a81000000010cfe4e0100000000b3543401000000000000000,0x104820,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,31],⟨[0,1],[]⟩⟩,[(218,.height 5),(218,.height 6),(5190,.height 7),(19474,.vote 1 2),(45336,.vote 2 3),(15347,.vote 5 6),(14217,.vote 6 7)],0x100000006bee9d801000000061df3ca010000000576c10e0100000004dc07ae01000000061df3ca0100000004dc07ae0100000004d5cb0001000000043b11a00100000004414e4e0100000003a05840010000000393dee40100000002f9258401000000025e6c240100000001dca57c010000000141ec1c010000000128f9640100000000256c1401000000000c795c01000000000c795c01000000000000000,0x302be005020012000000c000000000000000602000a4000480000200000000000002,10⟩,
  ⟨⟨[0,0,1,1,7,13,23,45],⟨[0,1],[2]⟩⟩,[(43076,.vote 1 2),(36000,.vote 2 3),(3715,.both 1 2),(5059,.late 2 7),(9787,.late 2 8),(2364,.slope 6 7)],0x10000000a662ef071000000092f88f4e100000008a24c6ae100000007cdf02b010000000995876c610000000708fd03e100000006f98da311000000062530d10100000006838a4241000000051719c0010000000550cedb41000000047c717701000000037cc83f0100000003517eb401000000027d1f070100000001a8bf5a0100000003517d8fa1000000027d1f070100000001a8bf5a01000000000000000,0x200000000002000,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,45],⟨[0,1,2],[]⟩⟩,[(3938,.height 6),(3938,.height 7),(29895,.vote 1 2),(52334,.vote 2 3),(9895,.vote 5 6)],0x1000000069a019a01000000054801480100000004d7568201000000069a019a0100000004d75682010000000466abbc0100000003f600f6010000000466abbc010000000385563001000000038556300100000002ef1d2801000000023355de0100000001c2ab1801000000015200520100000000e1558c0100000001c2ab1801000000015200520100000000e1558c01000000000000000,0x70308c18440400608200002,7⟩,
  ⟨⟨[0,0,1,1,7,13,23,47],⟨[0,1],[2]⟩⟩,[(53069,.vote 1 2),(28684,.vote 2 3),(5718,.late 2 7),(10259,.late 2 8),(2270,.slope 6 7)],0x10000000c7fcbf3010000000ab6b0e80100000008e6094371000000088d4fde010000000b29ef85a1000000088d4fde01000000075a53d40100000006c434d301000000070c65a8c1000000058773f50100000005ce9e64a100000004fb19c80100000003d466aa81000000039244bc0100000002adb38d0100000001c9225e0100000002ad9d940100000001c913b801000000000000000,0x40000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,13,23,47],⟨[0,1,2],[]⟩⟩,[(3136,.height 6),(3638,.height 7),(29907,.vote 1 2),(53322,.vote 2 3),(553,.vote 4 5),(9444,.vote 5 6)],0x100000005c776ad010000000505a86b010000000443da290100000005c776ad010000000443da29010000000443da290100000003820be70100000003baaa880100000002f8dc4601000000034309880100000002813b460100000001e483a50100000001a0560801000000013840860100000000d02b0401000000010d2a400100000000b3718001000000000000000,0x141040708203080060041006100400030002,7⟩,
  ⟨⟨[0,0,1,1,7,13,23,63],⟨[0,1],[2]⟩⟩,[(48273,.vote 1 2),(33533,.vote 2 3),(4480,.late 2 7),(10636,.late 2 8),(3078,.slope 6 7)],0x10000000bd34e3c010000000a22d5580100000008e530b6a10000000857b8caa10000000ae31d0d81000000086a859e01000000075b718c1100000006ba0cba010000000689debe01000000050993d60100000005d1b26181000000050993d60100000003591af2010000000360f1c8010000000288b5560100000001b078e40100000001b078e401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,63],⟨[0,1,2],[3]⟩⟩,[(55833,.vote 1 2),(26639,.vote 2 3),(4616,.late 3 7),(10146,.late 3 8),(2765,.slope 6 7)],0x100000009e610b40100000008c030895100000008313182a10000000ab4389a41000000084a71b4010000000747e1f8b100000006a4199601000000066b49270100000004fbf7f30100000005c3de87c100000005006fbf81000000035a17a181000000034cb03c010000000279842d0100000001a6581e0100000001a6581e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,63],⟨[0,1,2,3],[]⟩⟩,[(82,.height 6),(4414,.height 7),(80048,.vote 1 2),(15450,.vote 2 3),(5,.vote 5 6)],0x100000003087b4c010000000287d99c0100000003891cfc010000000287d99c010000000287d99c01000000020737ec01000000020737ec010000000186963c01000000020737ec010000000186963c010000000105f48c0100000001f9246801000000017adb4e0100000000fc9234010000000004b12c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,87],⟨[0,1],[]⟩⟩,[(9947,.height 7),(33026,.vote 1 2),(28809,.vote 2 3),(14177,.vote 5 6),(1975,.both 1 2),(218,.successor 3),(2120,.successor 4),(5925,.both 5 6),(3805,.successor 6)],0x10000000993f533d100000008ba446981000000078d129b9100000006dd534e21000000081fad184100000005e25da381000000062d93a2f1000000057dd58631000000062da83c6100000004ce26e261000000036ea4b57100000002bee8fa11000000020f33322100000004939431c1000000036ea7af21000000015f72b401000000020f3e4611000000015f79d821000000000000000,0x4000800480000002,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,95],⟨[0,1],[]⟩⟩,[(10331,.height 7),(34361,.vote 1 2),(27322,.vote 2 3),(13937,.vote 5 6),(2007,.both 1 2),(2155,.successor 4),(6021,.both 5 6),(3867,.successor 6)],0x100000009eed651d10000000904e7f38100000007d90ecb910000000720298021000000089a7a4841000000063a738f8100000006808170f100000005c79897310000000667250d61000000050e977c61000000039cc1977100000002e3d1a111000000022ad7362100000004f52ffa11000000039ca664210000000171df80010000000171d8d021000000000000000,0x2800200480000002,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,127],⟨[0,1],[]⟩⟩,[(8850,.height 7),(31492,.vote 1 2),(33231,.vote 2 3),(26427,.vote 5 6)],0x100000009e4015c0100000008e6ce060100000007e99ab00100000006ec675a0100000008e6ce060100000006ec675a0100000006ec675a0100000005ef34040100000005ef34040100000004f200ae0100000004f200ae0100000003f4cd580100000002f79a020100000003f4cd580100000002f79a020100000001fa66ac01000000000000000,0x2000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,2],⟨[0,1],[]⟩⟩,[(12724,.height 7),(50428,.vote 2 3),(1407,.vote 5 6),(18528,.vote 6 7),(4362,.nested 2 3),(173,.successor 4),(4708,.both 5 6),(7671,.nested 6 7)],0x10000000ca5b64a210000000b2201f86100000008828adb0100000007d5763ac10000000ab421f2010000000a1ba91d01000000081a007041000000074f9cad010000000672bedca100000005e22ff8e1000000052e20cdc100000004849afa01000000036373350100000002d2e964a10000000121228e010000000700098421000000060ce6796100000003e17d49c10000000627b02c0100000003ec350301000000030f5732a1000000030f5995e100000001b1c4970100000001212e1901000000012131c281000000000000000,0x30001006000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,13,31,3],⟨[0,1],[]⟩⟩,[(12260,.height 7),(51438,.vote 2 3),(1631,.vote 5 6),(18374,.vote 6 7),(4203,.nested 2 3),(167,.successor 4),(4536,.both 5 6),(7391,.nested 6 7)],0x10000000bd1b48a210000000ac5dedda100000008332411810000000795cbfac10000000a5042ae0100000009c531140100000007ce6a65010000000713429cc1000000064256d36100000005b710d62100000004fdd0d201000000045a7906410000000343d3dd8100000002b88b5b4100000001169b3e0100000005e02446a100000003c6aca1c100000005f5dd090100000003cf3c30c100000002fe85196100000002fe8cbb2100000001a1f4eb4100000001169d61810000000116a10b01000000000000000,0xc080100600000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,13,31,5],⟨[0,1],[]⟩⟩,[(13833,.height 7),(44510,.vote 1 2),(4971,.vote 2 3),(1176,.vote 5 6),(21692,.vote 6 7),(175,.both 1 2),(188,.successor 4),(5118,.both 5 6),(8339,.nested 6 7)],0x10000000d045401810000000b7df008b10000000b65fcc2d100000009bdc0e7c10000000c38598e61000000091f58e3a1000000097647b2a100000007e8a552e10000000802d40a8100000006565242010000000623d081c100000004e975d62100000003af1a6b410000000311ef74f1000000013a5e8401000000060e45727100000005711d0e4100000004e96ed961000000043989c6e10000000453b87e81000000034465f8010000000274b4f5c100000001d7898c21000000013a5d6341000000013a610cc1000000000000000,0x180000200040000000,5⟩,
  ⟨⟨[0,0,1,1,7,13,31,7],⟨[0,1],[]⟩⟩,[(9321,.height 7),(30263,.vote 1 2),(31787,.vote 2 3),(2777,.vote 5 6),(13463,.vote 6 7),(3195,.nested 2 3),(127,.successor 4),(3448,.both 5 6),(5619,.nested 6 7)],0x100000009162e436100000008225b70a1000000063c08268100000005f91d44c10000000a430d190100000007492cd08100000005ef6d0701000000058d0c9bc1000000050435e0e1000000049a4c65a100000003cb929e01000000034f5e5a41000000027b802781000000021188d0c100000000d3d4840100000002f3fa708100000002e576b3c1000000027b799b41000000027b7a6201000000013dcb104100000000d3d71f8100000000d3cc2301000000000000000,0x40000100010000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,9],⟨[0,1],[]⟩⟩,[(7027,.height 5),(12648,.height 7),(57033,.vote 2 3),(886,.vote 5 6),(4136,.vote 6 7),(12648,.gap 1 3),(5622,.nested 6 7)],0x10000000a44057001000000097afa27010000000c4eb3970100000008b1eede01000000123dec66a10000000c1c4242810000000f3afdc8e100000009ec795401000000071fd84c0100000007e8dfeb810000000aae0cfe010000000628eca081000000049eaeb94100000003ed261d81000000019207ec010000000c1c9bedd100000006e7cc270100000009bbe20ee10000000555b1eb8100000004134777c100000005f7f53a01000000025b2cd78100000001921de5010000000192169201000000000000000,0x42000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,13,31,11],⟨[0,1],[]⟩⟩,[(5801,.height 5),(10442,.height 7),(61573,.vote 2 3),(1353,.vote 5 6),(5749,.vote 6 7),(8759,.gap 1 3),(1683,.nested 2 3),(4641,.nested 6 7)],0x100000009442633e1000000087a116a2100000009f6e26da100000007501d5a410000000ef40954610000000ac748f4010000000be93b5521000000085cff17c1000000060fc962a100000006b5c30261000000082e831181000000052fc3d64100000003e3d26b81000000033dd6f701000000014bef9601000000063d82670100000004793055c10000000377ec0b6100000001f1ecdf41000000014bf33f81000000014bef9601000000000000000,0x148200000,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,13],⟨[0,1],[]⟩⟩,[(5329,.height 5),(9592,.height 7),(15269,.vote 1 2),(46325,.vote 2 3),(2719,.vote 5 6),(6913,.vote 6 7),(9592,.gap 1 3),(4263,.nested 6 7)],0x10000000832b4fb61000000079a3e386100000009bf1a086100000006ea6fcfc10000000ee00584010000000965605e010000000bb8d99ef100000007d8f97c4100000005d0d9ef6100000006694edda10000000819781b0100000004c3b099c10000000392c4e88100000002fa51cf010000000130ed8601000000078d9a49f1000000042b362d41000000036efd0ea10000000486af890100000001c95ecac10000000130e9dc810000000130ed8601000000000000000,0x210002000,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,15],⟨[0,1],[]⟩⟩,[(4670,.height 5),(8407,.height 7),(4996,.vote 1 2),(59033,.vote 2 3),(2762,.vote 5 6),(7989,.vote 6 7),(8407,.gap 1 3),(3736,.nested 6 7)],0x1000000073f92db0100000006b9f6c101000000089b042b01000000061caa33010000000d101b4f010000000846ff61010000000a12132ec100000006eb956401000000052922730100000005aec5e00100000006e3e0bc01000000042d056f010000000321c5e801000000029c1ed181000000010b46da0100000003a744b601000000031294bf010000000190d44e01000000010b383401000000010b383401000000000000000,0x142010000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,23],⟨[0,1],[]⟩⟩,[(2222,.height 5),(4578,.height 7),(22215,.vote 1 2),(49235,.vote 2 3),(10192,.vote 5 6),(9779,.vote 6 7),(1778,.nested 6 7)],0x100000006c52a2f8100000006029d7f8100000005007e6581000000047d841f8100000006029d7f81000000047d841f81000000043df1b58100000003baf76f81000000042d684f81000000035e24020100000002b8d855810000000235de0f8100000001bf9b6701000000016733910100000000a037a00100000001fca59f81000000017d7d2201000000007f2c2701000000007f24d401000000000000000,0x200000120000600000000000000400020100000000002,7⟩,
  ⟨⟨[0,0,1,1,7,13,31,31],⟨[0,1],[]⟩⟩,[(3208,.height 5),(5774,.height 7),(25215,.vote 1 2),(47377,.vote 2 3),(9810,.vote 5 6),(5344,.vote 6 7),(707,.nested 2 3),(2566,.nested 6 7)],0x1000000089bf7b2c100000007a00c1f0100000006392cc8810000000593fabe81000000082386918100000005ef00bf010000000560a7188100000004bb750e8100000005137dad81000000044d527a01000000035eb2d48100000002b980ca810000000226a93d0100000001cae8780100000000b79030010000000226a1ea0100000000b788dd0100000000b7903001000000000000000,0x80080020000,5⟩,
  ⟨⟨[0,0,1,1,7,13,31,45],⟨[0,1],[]⟩⟩,[(7118,.height 6),(7118,.height 7),(20599,.vote 1 2),(58047,.vote 2 3),(7118,.gap 1 3)],0x1000000087c3dc00100000007b097f6010000000947e38a0100000006a1103e010000000d42207c01000000087c3dc0010000000a576b420100000006e4f22c01000000054da69801000000054da69801000000085a4cc901000000054da6980100000003fa3cf2010000000262f15e0100000001974b940100000004c5e2bc010000000262f15e0100000001974b9401000000000000000,0x2440000020000,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,47],⟨[0,1],[]⟩⟩,[(6774,.height 6),(6774,.height 7),(16034,.vote 1 2),(63645,.vote 2 3),(6774,.gap 1 3)],0x1000000081342c0010000000751747e0100000008d5110201000000064f0c26010000000c9e184c01000000081342c00100000009d7795a01000000068fa63c01000000050c09b801000000050c09b801000000081342c001000000050c09b80100000003c9074a0100000002456ac60100000001839c840100000002456ac60100000001839c8401000000000000000,0x12200000020000,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,63],⟨[0,1],[]⟩⟩,[(5633,.height 6),(6524,.height 7),(27946,.vote 1 2),(53374,.vote 2 3),(2158,.gap 1 3),(3920,.nested 2 3),(445,.slope 6 7)],0x1000000089661a501000000079458840100000006f77280010000000598a497810000000ca09cd40100000008551f1a0100000007d1faf9b100000005e0ed3b01000000047233650100000004722c12010000000678d1820100000004a185a7010000000345b520010000000209c3c701000000015bd7da01000000015bc93401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,13,31,95],⟨[0,1],[]⟩⟩,[(11150,.height 7),(28021,.vote 1 2),(35137,.vote 2 3),(8803,.vote 5 6),(2111,.both 1 2),(2111,.gap 1 3),(2111,.successor 4),(6333,.wait 5 6 5),(4222,.successor 6)],0x10000000901884391000000083fc27dc100000009164b2c11000000072340236100000009bbe4b48100000006b3561dc100000007fb30eb810000000631a35ec1000000056b743f61000000056b6d2ec10000000460ba9e610000000318d8c0010000000252a2900100000003defd4671000000018c6c6001000000018c5e3ec1000000000000000,0x48000,5⟩,
  ⟨⟨[0,0,1,1,7,13,31,127],⟨[0,1],[]⟩⟩,[(11179,.height 7),(11287,.vote 1 2),(77534,.vote 2 3)],0x10000000b3e80f90100000009feab880100000008bed61701000000077f00a60100000009feab8801000000077f00a601000000077f00a601000000063f2b3501000000063f2b350100000004ff55c401000000063f2b350100000004ff55c40100000003bf80530100000003bf805301000000027faae201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,45],⟨[0,1],[]⟩⟩,[(16289,.height 6),(41947,.vote 1 2),(19329,.vote 2 3),(2795,.vote 4 5),(650,.both 1 2),(3397,.successor 3),(9494,.both 4 5),(6097,.successor 5)],0x10000000c7673cee10000000b1992a3010000000b63f59b01000000091cc6a0a10000000b586be14100000008714490c10000000a4074de8100000007f93ff741000000048e67ace1000000036ad529c10000000797f28a2100000005b1f6b0b1000000024730e001000000036ac49e2100000002472e13c1000000000000000,0x1180240,5⟩,
  ⟨⟨[0,0,1,1,7,13,47],⟨[0,1],[]⟩⟩,[(15160,.height 6),(40923,.vote 1 2),(26244,.vote 2 3),(3162,.successor 3),(8836,.both 4 5),(5674,.successor 5)],0x10000000bcc01c4810000000a74bdca810000000a74bdca81000000087b2023c10000000a4f86e58100000007a0fef181000000092795e5c1000000071139f401000000043d921941000000032e28808100000007468f33e1000000054cf18d21000000021ecb1401000000021ec2f681000000000000000,0x10040,5⟩,
  ⟨⟨[0,0,1,1,7,13,63],⟨[0,1],[]⟩⟩,[(14635,.height 6),(34148,.vote 1 2),(43896,.vote 2 3),(7320,.vote 4 5)],0x10000000d15af88010000000b72f997010000000b0a67920100000008fefafd010000000cad1d83010000000967b1a10100000009d043a60100000007c4fbb001000000068ad7c40100000004e821d301000000068ad7c40100000004e821d30100000003456be201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,15,2],⟨[0,1],[]⟩⟩,[(7859,.height 6),(12824,.vote 1 2),(46357,.vote 2 3),(28237,.vote 5 6),(2906,.nested 5 6),(1816,.slope 4 5)],0x100000006a22caa8100000005ac8a96010000000482f1e4c100000003c1466d010000000582f87f0100000003c1466d010000000397b4560100000002cba458810000000360719b81000000029ec44f0100000001e4281781000000011b69b60100000001d3b10101000000016bc3c781000000009be95481000000009be954810000000033fc1b01000000009be954810000000067f0e3010000000067e99001000000000000000,0xc10381c10e038380200000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,15,3],⟨[0,1],[]⟩⟩,[(7535,.height 6),(12794,.vote 1 2),(46437,.vote 2 3),(29359,.vote 5 6),(2384,.nested 5 6),(1490,.slope 4 5)],0x1000000064dc9e2010000000587432101000000047400d20100000003b600af01000000056528a90100000003b600af010000000393e6370100000002cd5f76010000000360be830100000002a2be600100000001d14272010000000126be1a01000000012a679a01000000007fe34201000000007fe34201000000002aa11601000000007fe342010000000055422c010000000055422c01000000000000000,0x6081c1e44700e07001000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,15,5],⟨[0,1],[]⟩⟩,[(6532,.height 6),(20020,.vote 1 2),(44347,.vote 2 3),(26898,.vote 5 6),(1356,.nested 5 6),(847,.slope 4 5)],0x1000000058e54360100000004d3726a010000000422438701000000035daed20100000004c00c9801000000034a490001000000035daed20100000002991a1d01000000032d3798010000000280de800100000001891ac40100000001282c50010000000079475d010000000048c8d0010000000048c8d00100000000184a43010000000048c8d001000000003085e0010000000030773a01000000000000000,0xc10383c50b00000300c001c101c0704200,9⟩,
  ⟨⟨[0,0,1,1,7,15,7,2],⟨[0,1],[]⟩⟩,[(11711,.height 7),(16939,.vote 2 3),(10986,.vote 4 5),(24151,.vote 5 6),(18739,.vote 6 7),(133,.successor 3),(3619,.both 4 5),(5897,.nested 5 6),(7826,.nested 6 7)],0x10000000cd8dfda610000000b55a636e10000000ae5b28be100000009fc9a47910000000af03d784100000009f8f46a81000000098900bf8100000008af20f0a100000006835aa0310000000535e1566100000004578afd51000000029aeedd0100000004c6b3628100000004578adc8100000002e507f201000000022bc57671000000022bc0e29100000000de4d2e010000000812375d6100000006fe2450e100000006143ef8910000000610991b810000000535ec38a100000003794c7f31000000029af9cc61000000022bca0a5100000000de548101000000030a173511000000029aeeb5a1000000014d793cb100000000de50ca6100000000de4d20e1000000000000000,0x1c9c000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,3],⟨[0,1],[]⟩⟩,[(10843,.height 7),(25430,.vote 2 3),(7669,.vote 4 5),(23583,.vote 5 6),(16294,.vote 6 7),(123,.successor 3),(3351,.both 4 5),(5460,.nested 5 6),(7246,.nested 6 7)],0x10000000b7d6ba3e10000000a7e8bd6610000000a11cb7181000000092a5ca7510000000a20b34781000000093bbd634100000008d415be41000000080a5b63210000000607beb83100000004d301996100000004052ac4f100000002697e9d01000000046c0d03e100000004052c8ba100000002ae15ae410000000202938a310000000202938a3100000000cdd26e0100000006796fb06100000005a0e13391000000059d8a744100000004d311ab2100000003375e373100000002698a4f6100000002029cb1f100000000cdd9c10100000002d067101100000002698468210000000134bdd4b100000000cdd6cd6100000000cdd6cd61000000000000000,0x390e000000400000000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,5],⟨[0,1],[]⟩⟩,[(11481,.height 7),(33368,.vote 1 2),(10733,.vote 4 5),(13646,.vote 5 6),(9178,.vote 6 7),(4462,.both 1 2),(130,.successor 3),(3548,.both 4 5),(5781,.nested 5 6),(7672,.nested 6 7)],0x10000000a7a3f104100000009be888ca10000000c2eb33b4100000009ca5bd0010000000b1b9dd981000000086c9352010000000ad8f5ae010000000883848d8100000006629a7501000000051bb7cd010000000441bf6d61000000028ddbb20100000004ae9e1da10000000441c073e100000002d675c8c10000000220e242410000000220ddae6100000000d9f3e60100000007ecefbd4100000005f592450100000007042c2301000000051bb4f5810000000367c4d001000000028ddc1b010000000220ddae6100000000d9f3e60100000002fabca001000000028dd943810000000146e3110100000000d9f44f0100000000d9f0a581000000000000000,0x6431000008000006418800200,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,7],⟨[0,1],[]⟩⟩,[(7712,.height 7),(34146,.vote 1 2),(9068,.vote 2 3),(8077,.vote 4 5),(17438,.vote 5 6),(12052,.vote 6 7),(88,.successor 3),(2383,.both 4 5),(3883,.nested 5 6),(5153,.nested 6 7)],0x100000008074bc4e1000000072d2bece1000000072d2bece10000000693a7451100000007fbb05741000000064770a741000000064770a74100000005b7f7e6a1000000044a0cf4b1000000036e6a07e100000002dc05785100000001b73d1181000000032538aba100000002dbeaf02100000001e8082981000000016dfd3f11000000016e01d2f100000000926d5a010000000400bb3011000000036e427ea100000002498e39b100000001b721f9e1000000016df417510000000092625d81000000020062e8d100000001b71b662100000000db984ff100000000925d3ee1000000009260e861000000000000000,0x398e0000003260000000731c00020002000,8⟩,
  ⟨⟨[0,0,1,1,7,15,7,9],⟨[0,1],[]⟩⟩,[(2167,.height 4),(10978,.height 7),(54906,.vote 2 3),(14169,.vote 5 6),(3983,.vote 6 7),(4419,.nested 5 6),(7699,.both 6 7),(1679,.slope 4 5)],0x10000000c61ead6d10000000ae9d5fbd1000000099c4d9bf10000000863d280c100000009ace119b100000008249ba44100000008249ba44100000006cc2237810000000651cb62210000000528240ae1000000044c2e0c41000000029412f2a10000000485a76c01000000035bff2d3100000002e1a091010000000226014431000000022618279100000000dc016ee100000005cedaa6c100000004b495e8c100000004b495e8c100000003ca1d337100000002941fbe4100000002262a771100000000dc1014e100000001a3f48b8100000000dbff948100000000dc11e401000000000000000,0x18c0400d800000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,15,7,11],⟨[0,1],[]⟩⟩,[(2311,.height 4),(9265,.height 7),(52211,.vote 2 3),(19176,.vote 5 6),(6106,.vote 6 7),(3508,.nested 5 6),(6386,.both 6 7),(1037,.slope 4 5)],0x10000000ad53870e1000000098a0748e10000000884bb0781000000076acb45a1000000087b577e1100000007444b000100000007296f72c10000000612312f010000000581eeb341000000047d6fb04100000003bde0e9b1000000023eba8fc1000000040fb2a0610000000313f179610000000283b0597100000001def6371100000001def6371100000000bf9867410000000445e9630100000003739bc5a1000000023ea67a8100000001dee3e79100000000bf89c1410000000194c3628100000000bf92f80100000000bf92f801000000000000000,0xe07006000ed100820000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,13],⟨[0,1],[]⟩⟩,[(2817,.height 4),(7193,.height 7),(24878,.vote 1 2),(37270,.vote 2 3),(16023,.vote 5 6),(4843,.vote 6 7),(2253,.nested 5 6),(4723,.both 6 7)],0x10000000938a548d1000000081a41dad1000000077466c961000000066a6f0e3100000008914bfc01000000065485200100000006686230e1000000055a1c20a100000004a50baaa100000003c72331e10000000325faf5c100000001e3981ea1000000039c92b22100000002d54d869100000002203d94410000000192ee75f10000000192fc319100000000a132b4e100000003e3975d610000000325eaa79100000001e38b13410000000192fc319100000000a132b4e10000000192ebe36100000000a125a98100000000a130a601000000000000000,0x381c020000400018200000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,15],⟨[0,1],[]⟩⟩,[(8239,.height 7),(4037,.vote 1 2),(48976,.vote 2 3),(18534,.vote 5 6),(7651,.vote 6 7),(1327,.both 4 5),(3974,.nested 5 6),(6106,.both 6 7),(1157,.slope 4 5)],0x1000000080f72f1c10000000723bab4c1000000063da5cbe1000000059402962100000006d4de9801000000053be68c81000000053be68c81000000048bddbca1000000043483f8f100000003763ad8a100000002e291036100000001bb22f6c100000002fb5cbdd1000000023d0e2b7100000001e5b901b1000000017146288100000001714f50410000000093bb34410000000286ce85c100000001bb093be100000001713d00c10000000093ac8e4100000001159c69210000000093b01f610000000093b77261000000000000000,0xe0e18830800768802080000000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,23],⟨[0,1],[]⟩⟩,[(4993,.height 7),(19472,.vote 1 2),(39843,.vote 2 3),(626,.vote 4 5),(22352,.vote 5 6),(8094,.vote 6 7),(1492,.nested 5 6),(3128,.both 6 7)],0x1000000053eb8310100000004afde5e01000000040724cc4100000003922ab801000000048d5eb501000000036fab0f01000000036fab0f0100000002f2111081000000034e8b8c0100000002a7ddff01000000017c22df81000000015a82e50100000001e25ac381000000017e669c010000000177742481000000011b3c14c100000000a6a6e6810000000077df210100000001aafe98810000000140409c01000000006ac4a30100000000a0130101000000006ab75601000000000000000,0x103a600f0704003b4e07000769c000010d500000000001d30300022000000103b4e03c0000769c100240006400000,9⟩,
  ⟨⟨[0,0,1,1,7,15,7,31],⟨[0,1],[]⟩⟩,[(4468,.height 6),(2482,.height 7),(23522,.vote 1 2),(45215,.vote 2 3),(17635,.vote 5 6),(4693,.vote 6 7),(1986,.nested 5 6)],0x100000006c4bc528100000005fde500810000000521bef8410000000470365c8100000005e17c0d810000000453cd69810000000453cd6981000000039b2a9101000000042933a681000000035427db0100000001f112fa0100000001aa1044010000000270f4098100000001d972648100000001f11fcb41000000016316b5c100000000d5082201000000008e056c0100000001aa179701000000008e056c01000000008e0cbf01000000000000000,0x320c01a60000000000900000006a0c01a6000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,47],⟨[0,1],[]⟩⟩,[(1949,.height 6),(3754,.height 7),(22388,.vote 1 2),(35402,.vote 2 3),(24776,.vote 5 6),(9831,.vote 6 7),(48,.successor 3),(1296,.both 4 5),(557,.slope 4 5)],0x100000005fdcf1e01000000055c04a9010000000521f89b01000000047912020100000005c8e6d981000000048551ef81000000048551ef8100000003e8fad481000000036bae3d0100000002fc22fc01000000032fc47981000000021d22460100000001e4a45ac100000001835d46010000000112aa600100000000dae206010000000197db6d0100000000d6ce3c010000000116c0e381000000006f85ce01000000006f7ae801000000000000000,0x821061000000000100000000821060000000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,63],⟨[0,1],[]⟩⟩,[(2867,.height 6),(2867,.height 7),(20777,.vote 1 2),(40177,.vote 2 3),(161,.vote 4 5),(25256,.vote 5 6),(7896,.vote 6 7)],0x100000006244dc401000000058040b20100000004dc33a0010000000438268e01000000058040b2010000000438268e010000000438268e010000000394197c0100000003d84e6c010000000334415a01000000023e2dbf0100000001ec273601000000019ebbe001000000014f02f08100000001481a240100000000f6139b0100000000f6139b0100000000a40d120100000000a40d1201000000000000000,0xc8802200000000000a000000024002800000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,7,71],⟨[0,1],[]⟩⟩,[(37703,.height 7),(10029,.vote 5 6),(11988,.gap 4 6),(6634,.nested 4 6),(16224,.nested 5 6),(17423,.successor 6)],0x10000002415a528810000001fdef423810000001fdef423810000001ef9a774810000001ec5d1cd410000001a8f20c8410000001a8f20c84100000018ee67dfc10000001465f068010000000fdd8218010000000f1c255c8100000006cca5780100000018ee67dfc10000001465fb64810000000f1c1a60010000000b5513c8010000000b551cefc100000004886e50010000000f1c255c810000000b551cefc100000006cca5780100000004886e5001000000048875a301000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,15,7,79],⟨[0,1],[]⟩⟩,[(37819,.height 7),(9704,.vote 5 6),(12310,.gap 4 6),(6413,.nested 4 6),(16261,.nested 5 6),(17492,.successor 6)],0x1000000242db9f4010000001ff3b753010000001ff3b753010000001f0bd870010000001eda7290410000001aa06fef410000001aa06fef4100000018fd0ddfc10000001471fa12410000000fe6e0c6810000000f2500d14100000006d0ae2f010000001ab12b00110000001471e997810000000fe6d889210000000b5bbf3d610000000b5bbf3d61000000048b1eca010000000b5bb181c1000000048b13cd81000000048b13cd81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,15,7,87],⟨[0,1],[]⟩⟩,[(37274,.height 7),(30777,.vote 5 6),(21300,.nested 5 6),(10650,.successor 6)],0x10000002368893d810000001f3e1e4f810000001f3e1e4f810000001dc145f9010000001e59981d010000001a2f2d2f010000001a2f2d2f0100000017cdcea6010000001ac78df90100000014d416a6010000000be6e0000100000008ed28000100000019c9afbd0100000013d635f90100000013d63adb010000000ee0aa4f8100000008ed28000100000005f370000100000008ed3df90100000005f37ea601000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,1,1,7,15,7,95],⟨[0,1],[]⟩⟩,[(36774,.height 7),(31705,.vote 5 6),(21014,.nested 5 6),(10507,.successor 6)],0x100000022eef324410000001ed2d652410000001ed2d652410000001d5b1786810000001df161a58100000019d544d38100000019d544d381000000177c115b010000001a6b964581000000148c901a010000000bbe05040100000008ce83c30100000019d54d9d810000001392135881000000148c9598410000000ead8f6cc100000008ce83c30100000005df02820100000005df09d501000000000000000,0x20000,4⟩,
  ⟨⟨[0,0,1,1,7,15,7,111],⟨[0,1],[]⟩⟩,[(35411,.height 7),(9052,.vote 4 6),(20125,.vote 5 6),(23608,.gap 4 6),(11804,.successor 6)],0x100000020fa97b6010000001d0579cd010000001d0579cd010000001a6212f8010000001d0581200100000019106337010000001910633701000000166cfc62010000000fd468fe010000000d310229010000001277de790100000007ea347f01000000151b454e010000001196c385010000000a8d9b540100000007ea347f010000000d311478810000000546cdaa010000000546dc5001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,15,7,127],⟨[0,1],[]⟩⟩,[(29133,.height 7),(7567,.vote 4 5),(63300,.vote 5 6)],0x10000001e514f05010000001b0fce8e010000001b0fce8e0100000017a3019e010000001b50c14381000000180f40cc81000000180f40cc8100000014cdc05581000000138902ca0100000010478253010000000d0601dc0100000009c4816501000000112000b0010000000e4abf67810000000d0601dc0100000009c481650100000009c4816501000000068300ee01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,15,9],⟨[0,1],[]⟩⟩,[(14662,.height 6),(63799,.vote 2 3),(2655,.vote 5 6),(4127,.both 1 2),(96,.gap 1 3),(9023,.nested 5 6),(5639,.slope 4 5)],0x1000000087ec6de11000000075ccb094100000008205748e100000004f61c9ee100000007441bcee1000000046da0f6b1000000069b0d28b10000000398a8c8210000000454c759e10000000398a8c8210000000326aa59010000000142aa8a0100000003590292f1000000010945902100000002e710042100000000a16041810000000142b586810000000142aa8a01000000000000000,0xe82001000,6⟩,
  ⟨⟨[0,0,1,1,7,15,11],⟨[0,1],[]⟩⟩,[(9215,.height 6),(29617,.vote 1 2),(46098,.vote 2 3),(5856,.vote 5 6),(5671,.nested 5 6),(3544,.slope 4 5)],0x100000006566bf741000000054ec74a410000000447229d41000000033f7df041000000059fe71cc100000003909dc2c1000000033f7df0410000000260692c8100000002da18e8410000000260692c8100000001faf9280100000000caca100100000001303f92c1000000006570048100000000cad50c8100000000caca1001000000000000000,0x1d000002400,6⟩,
  ⟨⟨[0,0,1,1,7,15,13],⟨[0,1],[]⟩⟩,[(9180,.height 6),(26644,.vote 1 2),(48173,.vote 2 3),(8024,.vote 5 6),(4910,.nested 5 6),(3069,.slope 4 5)],0x100000006a0df6a01000000059a3b160100000004a525ff41000000038cf26e01000000059a3b1601000000038cf26e0100000003d32f630100000002a96c94810000000323f6358100000002983e6301000000020ced1a8100000000f454d40100000001075f18810000000057c6b40100000000af94bb0100000000af9c0e01000000000000000,0x1a000021400,6⟩,
  ⟨⟨[0,0,1,1,7,15,15],⟨[0,1],[]⟩⟩,[(7663,.height 6),(26370,.vote 1 2),(48969,.vote 2 3),(12400,.vote 5 6),(2830,.nested 5 6),(1769,.slope 4 5)],0x10000000612d65481000000053798d781000000045c5b5a8100000003811ddd81000000053798d78100000003811ddd8100000003811ddd8100000002ba1e43010000000322ac9e81000000028e498f0100000001d8363b0100000001148be6010000000032953801000000006531c3010000000065391601000000000000000,0x1e1a000020d9000,7⟩,
  ⟨⟨[0,0,1,1,7,15,23,2],⟨[0,1],[]⟩⟩,[(9130,.height 7),(48224,.vote 2 3),(14670,.vote 5 6),(18718,.vote 6 7),(127,.successor 3),(127,.successor 4),(3463,.both 5 6),(5540,.nested 6 7)],0x10000000a5c158d610000000932e19161000000079643af6100000006d1f0e561000000078247b7e100000006bc23d761000000066ce3c161000000059dda451100000006049bdf2100000004d0815c2100000003359d79b100000002683ccb6100000002acc2264100000002019770b100000000cd6be40100000005f2442761000000052fc61d61000000039c415561000000038674476100000002cee0a7110000000335a2412100000002683db02100000001340fbfb100000000cd650361000000013425b8b100000000cd73a961000000000000000,0x3ee00000000004800000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,15,23,3],⟨[0,1],[]⟩⟩,[(8189,.height 7),(4906,.vote 1 2),(48318,.vote 2 3),(14088,.vote 5 6),(16197,.vote 6 7),(114,.successor 3),(114,.successor 4),(3106,.both 5 6),(4969,.nested 6 7)],0x10000000903ae9781000000084032094100000006ce18dba1000000061e0309c1000000078eb37fa1000000060a7145c100000005c35c40410000000509aab5a10000000565d11681000000045176a0c100000002e0f186e10000000228b92ec100000002662d678100000001cca5401100000000b83ff80100000004a6f23141000000033d0329c100000003297165c10000000284cad1a100000002e0f132810000000228b6b8c10000000114519ae100000000b8393ec100000001146215a100000000b8443b41000000000000000,0x16000000000120000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,15,23,5],⟨[0,1],[]⟩⟩,[(7601,.height 7),(27645,.vote 1 2),(30720,.vote 2 3),(11363,.vote 5 6),(14965,.vote 6 7),(106,.successor 3),(106,.successor 4),(2883,.both 5 6),(4612,.nested 6 7)],0x1000000083d06a6e1000000076697a1e100000006a37fc8e100000005ad981fe100000007064a4fe100000005596c45e1000000059b65ebe100000004ad1273510000000502945aa100000004020f68a100000002ac0a04710000000201086ee1000000023a1a4b4100000001ab92a09100000000ab082e0100000003a1daf9e100000003017767e100000002ef4533e1000000025675d25100000002abf7b9a10000000200f6dea1000000010075917100000000aaf812e100000001008b8a7100000000ab06b8e1000000000000000,0x2000000000000001000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,7],⟨[0,1],[]⟩⟩,[(4682,.height 7),(19072,.vote 1 2),(39877,.vote 2 3),(14920,.vote 5 6),(18831,.vote 6 7),(36,.successor 3),(982,.both 5 6),(1600,.nested 6 7)],0x1000000055c8003c100000004d793b1c1000000043e65d3c100000003c99c5dc100000004b872f1c100000003ae9a4dc100000003ae9a4dc10000000337304fa1000000035c91a14100000002c814ef4100000002125303e1000000019f165bc10000000141fc0de10000000124dfe38100000000b05a7c010000000108326dc100000000cdf39da100000000f354ef4100000000b7057b41000000005970cde1000000003e6163c100000000576175e1000000003a42b3c1000000000000000,0x3f87f007bfdfeefa00ff500000ffd48000000007f000000002601fba0600003f00000001fc3f8007de903fe4000240ffa90000000003fd0000000,16⟩,
  ⟨⟨[0,0,1,1,7,15,23,9],⟨[0,1],[]⟩⟩,[(4330,.height 5),(4330,.height 6),(4330,.height 7),(1393,.vote 1 2),(62743,.vote 2 3),(12374,.vote 5 6),(4532,.vote 6 7),(4674,.both 1 2),(1295,.gap 1 3)],0x10000000a545830a100000009954d01410000000b14873a1100000007efe604010000000954f493b100000006d7a31c8100000009a334934100000006c65a240100000006f822480100000005ce96680100000003df0ef00100000002e74b34010000000319135801000000026b69560100000000f7c3bc0100000005c41821c1000000036326514100000005c425a34100000003632d120100000002e74b34010000000173a59a0100000000f7c3bc0100000000f7c3bc01000000000000000,0x2040800500000000,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,11],⟨[0,1],[]⟩⟩,[(3434,.height 5),(3434,.height 6),(3434,.height 7),(13563,.vote 1 2),(59538,.vote 2 3),(11602,.vote 5 6),(4997,.vote 6 7)],0x100000009fa6f8c0100000008d3b1720100000007acf358010000000686353e01000000089559f9010000000686353e010000000686353e01000000055f77240100000005c1b68201000000049af868010000000311faf001000000024d7c340100000002afbb920100000001eb3cd60100000000c47ebc0100000003743a4e0100000002afbb9201000000024d7c34010000000126be1a0100000000c47ebc0100000000c47ebc01000000000000000,0x60404000240000040000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,13],⟨[0,1],[]⟩⟩,[(3004,.height 5),(3004,.height 6),(3004,.height 7),(25887,.vote 1 2),(50122,.vote 2 3),(10420,.vote 5 6),(4559,.vote 6 7)],0x100000008ba92c80100000007b8bcec0100000006b6e7100100000005b511340100000007b8bcec0100000005b511340100000005b511340100000004b33b580100000005092d4c01000000040757700100000002af8fa0010000000203abb80100000002599dac0100000001adb9c40100000000abe3e801000000030581940100000002599dac010000000203abb8010000000101d5dc0100000000abe3e80100000000abe3e801000000000000000,0x4105000000000800000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,15],⟨[0,1],[]⟩⟩,[(2490,.height 5),(2490,.height 6),(2490,.height 7),(26072,.vote 1 2),(49221,.vote 2 3),(10626,.vote 5 6),(6612,.vote 6 7)],0x1000000073c39ec0100000006668202010000000590ca180100000004bb122e01000000066682020100000004bb122e0100000004bb122e0100000003e55a4401000000042c9792010000000356dfa8010000000239ea700100000001ab6fd40100000001f2ad22010000000164328601000000008e7a9c0100000001f2ad220100000001ab6fd40100000000d5b7ea01000000008e7a9c01000000008e7a9c01000000000000000,0xc0808200010000000402020000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,23],⟨[0,1],[2]⟩⟩,[(30660,.vote 1 2),(34725,.vote 2 3),(11556,.vote 5 6),(7631,.vote 6 7),(107,.successor 3),(2921,.both 5 6),(4588,.nested 6 7),(7812,.late 2 8)],0x100000007cc84caa100000006f013afa1000000057459a8c1000000052af2b5a1000000065f817a21000000051eb3f1a100000004a69f44210000000448674cf1000000053ad951e100000004315891e100000002833c2a51000000021e42c0a1000000025264f9c100000001bf3a3cc100000000b87a900100000002b52c59e10000000207e8e1e100000000ad4da0a10000000103ea485100000000ad4da0a1000000000000000,0x90000000000120000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,23],⟨[0,1,2],[3]⟩⟩,[(33670,.vote 1 2),(32893,.vote 2 3),(11540,.vote 5 6),(7136,.vote 6 7),(2761,.both 5 6),(4417,.nested 6 7),(7381,.late 3 8),(203,.slope 3 4)],0x1000000066fc7e961000000050be29c4100000004c96fcb6100000005e717fa8100000004bdd22961000000044c5d7e8100000003f6433fb100000004f7e460a100000003f982eae1000000024fec1b1100000001fcc1f221000000023555e9c100000001a7ffb44100000000a999f80100000002a6497ca100000001fcb502e100000000a98e022100000000fe66775100000000a998fea1000000000000000,0x400000000000900000,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,23],⟨[0,1,2,3],[]⟩⟩,[(1773,.height 5),(3192,.height 7),(75342,.vote 1 2),(9055,.vote 2 3),(5726,.vote 5 6),(3493,.vote 6 7),(1419,.nested 6 7)],0x100000003b9c5a641000000032bb8e7410000000447d26541000000032bb8e741000000032bb8e741000000029dac284100000002f8ff10410000000260cc0d01000000018192aa41000000013066068100000001522c440100000000fda13301000000006573ae010000000195ea2f41000000013071030100000000657eaa8100000000982d8501000000006573ae01000000000000000,0x2411842000,8⟩,
  ⟨⟨[0,0,1,1,7,15,23,31],⟨[0,1],[2]⟩⟩,[(33648,.vote 1 2),(33616,.vote 2 3),(10353,.vote 5 6),(3835,.vote 6 7),(3275,.both 5 6),(6102,.both 6 7),(9170,.late 2 8)],0x10000000910c25a61000000080a6744610000000653da927100000005fdb11861000000077d72c7a100000005fdb118610000000570bc9ba100000004fe390a5100000005bd924a6100000004b737346100000002e3bcce71000000025ba159210000000298bd333100000001f6fb9a0100000000c9372fc1000000025b91a52100000000c932f9a100000000c92bb1e1000000000000000,0x10014000030000,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,31],⟨[0,1,2],[3]⟩⟩,[(31968,.vote 1 2),(36540,.vote 2 3),(10339,.vote 5 6),(3645,.vote 6 7),(3092,.both 5 6),(5760,.both 6 7),(8656,.late 3 8)],0x10000000796fa148100000005f9024f0100000005a7ad34810000000711ec368100000005a7ad348100000005229f568100000004b68748c1000000056b2c0181000000047385918100000002ba3960410000000239c38081000000027388ec6100000001dad4cca100000000bdef70010000000239b7418100000000bde4a08100000000bdee0081000000000000000,0x1001400000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,15,23,31],⟨[0,1,2,3],[]⟩⟩,[(1969,.height 5),(1969,.height 6),(1969,.height 7),(54551,.vote 1 2),(29764,.vote 2 3),(7533,.vote 5 6),(2245,.vote 6 7)],0x10000000466abbc0100000003bdab9301000000050fabe50100000003bdab930100000003bdab93010000000314ab6a01000000034d00cd0100000002a400a40100000001c2ab18010000000152005201000000018a55b5010000000119aaef010000000070aac60100000001520052010000000070aac6010000000070aac601000000000000000,0x24080,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,47],⟨[0,1],[2]⟩⟩,[(36712,.vote 1 2),(47773,.vote 2 3),(6160,.vote 5 6),(4677,.late 2 7),(4677,.late 2 8)],0x100000008e2c54f0100000007d72691010000000617cd26d100000005bfe9150100000007475e074100000005bfe915010000000530208b4100000004b44a5701000000053a19b601000000042c4e5401000000037c112401000000029d0cdb0100000002173d7c0100000001916e1d01000000010b9ebe0100000001916e1d01000000010b9ebe01000000000000000,0x1000020008000400000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,47],⟨[0,1,2],[3]⟩⟩,[(39667,.vote 1 2),(45844,.vote 2 3),(2863,.vote 5 6),(2162,.late 3 7),(7030,.late 3 8),(2434,.slope 6 7)],0x1000000065833e60100000004a099db41000000044a3b760100000005cae8d701000000044a3b760100000003bcf0670100000003433f3e0100000003c6bd5a0100000002bfc12201000000023c43060100000001b8c4ea01000000020df87001000000018a7a54010000000106fc3801000000018a7a54010000000106fc3801000000000000000,0xc00000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,47],⟨[0,1,2,3],[]⟩⟩,[(2634,.height 6),(2634,.height 7),(56862,.vote 1 2),(32227,.vote 2 3),(5643,.vote 5 6)],0x100000003d3abe601000000033cf3ea01000000046a63e201000000033cf3ea01000000033cf3ea0100000002a63bee0100000002f197ec01000000025adff00100000001f66548010000000178cbf601000000012d6ff80100000000e213fa010000000096b7fc0100000000e213fa010000000096b7fc01000000000000000,0xc0000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,63],⟨[0,1],[2]⟩⟩,[(36815,.vote 1 2),(49328,.vote 2 3),(3081,.vote 5 6),(1563,.late 2 7),(6663,.late 2 8),(2550,.slope 6 7)],0x100000006d9596c0100000005ee006601000000046aeb9fe100000004174e5a01000000056f8e9b4100000004174e5a010000000398dc8f41000000032bf55401000000032bf5540100000002409c4e0100000002409c4e01000000015543480100000001d6b20c01000000016105890100000000eb59060100000000eb590601000000000000000,0x60000000000100000060000000000002,7⟩,
  ⟨⟨[0,0,1,1,7,15,23,63],⟨[0,1,2],[3]⟩⟩,[(39609,.vote 1 2),(46449,.vote 2 3),(2076,.vote 5 6),(1413,.late 3 7),(7440,.late 3 8),(3014,.slope 6 7)],0x1000000063b29d101000000049a9404f1000000044097330100000005b314be21000000044097330100000003b882202100000003434de40100000003434de401000000024604950100000002460495010000000148bb460100000001fa83f801000000017be2fa0100000000fd41fc0100000000fd50a201000000000000000,0x3000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,63],⟨[0,1,2,3],[]⟩⟩,[(2489,.height 6),(2489,.height 7),(62931,.vote 1 2),(27336,.vote 2 3),(4755,.vote 5 6)],0x100000003e4f3ba01000000035687c401000000046f8bb5010000000352b3c9010000000352b3c90100000002c447d30100000002c81bce010000000239afd80100000001f279dd0100000001640de701000000011cd7ec0100000000d5a1f101000000008e6bf601000000008e6bf601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,87],⟨[0,1],[]⟩⟩,[(8052,.height 7),(7769,.vote 1 2),(55849,.vote 2 3),(18563,.vote 5 6),(176,.successor 3),(1716,.successor 4),(4796,.both 5 6),(3080,.successor 6)],0x10000000846ac7581000000076556e981000000062b41a381000000058e87918100000006daddb1810000000518329981000000051832998100000004720b3e41000000050056608100000003e3d65881000000023903c4c100000001aac7758100000003b45a610100000002c74957e1000000011c80080100000001aac3c0c1000000011c877181000000000000000,0x1a00118001a60000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,95],⟨[0,1],[]⟩⟩,[(8692,.height 7),(5963,.vote 1 2),(56919,.vote 2 3),(18293,.vote 5 6),(1813,.successor 4),(5066,.both 5 6),(3253,.successor 6)],0x100000008e8c5364100000007f0171a4100000006a99ac7c100000005febae2410000000788597c410000000596fd44410000000596fd444100000004dcd5256100000005630b71c100000004412a75c1000000026e6cf32100000001d2cbc541000000042be7fbb1000000030a023ed1000000013738da0100000001372f5841000000000000000,0x340240034c0000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,127],⟨[0,1],[]⟩⟩,[(7333,.height 7),(10725,.vote 1 2),(58179,.vote 2 3),(23764,.vote 5 6)],0x10000000831fcf6010000000760307701000000068e63f80100000005bc977901000000076030770100000005bc97790100000005bc97790100000004eacafa0100000004eacafa010000000418fe7b01000000034731fc010000000275657d01000000034731fc010000000275657d0100000001a398fe01000000000000000,0x2000000000400000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,31,2],⟨[0,1],[]⟩⟩,[(12753,.height 7),(46740,.vote 2 3),(1539,.vote 5 6),(22017,.vote 6 7),(4372,.nested 2 3),(173,.successor 4),(4718,.both 5 6),(7688,.nested 6 7)],0x10000000cb2a56c210000000b2e0fe22100000008b5ebc51100000007de75b6010000000b8dd526c10000000a2545af41000000087e95ad41000000075793fea1000000067c16ce2100000005eb31a2e100000004874f016100000003658254c100000002d489aef10000000121d25601000000070989be210000000615dd5f2100000003e8158901000000062ee5824100000003f21cfca100000003169fcc210000000316a3cbe100000001b2c12a610000000121dda8c10000000121cf02c1000000000000000,0x3000000800000000000,5⟩,
  ⟨⟨[0,0,1,1,7,15,31,3],⟨[0,1],[]⟩⟩,[(12363,.height 7),(50034,.vote 2 3),(1802,.vote 5 6),(19367,.vote 6 7),(4238,.nested 2 3),(168,.successor 4),(4574,.both 5 6),(7453,.nested 6 7)],0x10000000bf1ee62c10000000ae3d7ee01000000087bb9aec100000007ab8644410000000b3c37126100000009deb001c10000000844f235410000000726f8886100000006569cfac100000005ca2400c10000000463d630a1000000034ae1ea4100000002be6507f10000000118f3d40100000005f38eb40100000003d430de410000000602a0444100000003d762b4e1000000030bc17ec1000000030bc26ec100000001a5749ea10000000118fa42410000000118f698c1000000000000000,0x600080180000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,15,31,5],⟨[0,1],[]⟩⟩,[(9820,.height 7),(35799,.vote 1 2),(22215,.vote 2 3),(9302,.vote 5 6),(13178,.vote 6 7),(134,.successor 4),(3633,.both 5 6),(5920,.nested 6 7)],0x10000000aa4950ca1000000098ba138a100000008974511a10000000759b990a1000000092f46a4a100000006fd5efca100000007520eaca1000000061a3c3371000000066b254741000000053af68ee1000000037cb275d1000000029d7b17a1000000022de6bb8100000000df28e80100000004ab0cfda100000003dd15f0a100000003d56b0ca1000000030d2d0771000000035e161b41000000029d7bd6e1000000014ecc31d100000000df2947a100000000df2947a1000000000000000,0x24000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,15,31,7],⟨[0,1],[]⟩⟩,[(7763,.height 7),(10956,.vote 1 2),(56744,.vote 2 3),(2608,.vote 5 6),(14272,.vote 6 7),(106,.successor 4),(2872,.both 5 6),(4680,.nested 6 7)],0x10000000854ac12010000000776922901000000065e15626100000005ba5e57010000000717b80601000000055b843401000000055b84340100000004a7f6148100000004d274168100000003e1fd608100000002c1b3da8100000002113cbf0100000001b908844100000000b0692201000000030dec3f0100000002698f488100000002a981960100000002113f71010000000108ad058100000000b06a7b0100000000b06a7b01000000000000000,0x610300000300000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,15,31,9],⟨[0,1],[]⟩⟩,[(6602,.height 5),(11884,.height 7),(59788,.vote 2 3),(4558,.vote 6 7),(5653,.gap 1 3),(6232,.nested 2 3),(5282,.nested 6 7)],0x10000000bdad2ac410000000a983e1b410000000a1df66541000000081da39c410000001187729f010000000d4d0221010000000cd2ba6b01000000095897a98100000006a3ed46410000000760e213c100000005e71eec81000000046d56470100000003b06c76010000000179c4fc010000000ba05eaf010000000822d0af0100000007a888f90100000004eb48b58100000003b0759dc10000000236b276810000000179cc4f010000000179c4fc01000000000000000,0x84080000,5⟩,
  ⟨⟨[0,0,1,1,7,15,31,11],⟨[0,1],[]⟩⟩,[(5321,.height 5),(9577,.height 7),(410,.vote 1 2),(59893,.vote 2 3),(1377,.vote 5 6),(9587,.vote 6 7),(9577,.gap 1 3),(4257,.nested 6 7)],0x100000007f60bcea1000000075dcfa3a10000000981cfb9a100000006b9beb9410000000db36733e100000009783eb0810000000b5f592d0100000007af8fadc100000005951b22a1000000062d51cf6100000004c1c2374100000003914f5f8100000002f91a8781000000013069b001000000054eccc881000000041e529dc1000000033449976100000001c8b9ff4100000001307bff810000000130785601000000000000000,0x884010000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,31,13],⟨[0,1],[]⟩⟩,[(4598,.height 5),(8277,.height 7),(266,.vote 1 2),(61994,.vote 2 3),(2172,.vote 5 6),(10738,.vote 6 7),(8277,.gap 1 3),(3679,.nested 6 7)],0x1000000070b6465610000000687d7a361000000086174c16100000005f1aa43c10000000bef81c72100000008168f7a010000000a24cd7e8100000006c0849c4100000004fd315d610000000580c39da1000000041c768ac100000003155788810000000291bfca0100000001071984010000000679b0e5810000000398f4c54100000002ef03d3a1000000018ab6c0c100000001072480810000000107198401000000000000000,0x446001000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,31,15],⟨[0,1],[]⟩⟩,[(4086,.height 5),(7356,.height 7),(15401,.vote 1 2),(53437,.vote 2 3),(1660,.vote 5 6),(7436,.vote 6 7),(7356,.nested 2 3),(3269,.nested 6 7)],0x100000008e3114c2100000007d052d32100000005c22e7121000000053f0de6410000000d9664c00100000009368f810100000007286b1f0100000005f87120c100000004637a2b2100000004d86a14e100000003a7602d4100000002bd898181000000024894198100000000e9dc2a0100000003325875c1000000028fc3abe1000000015eb9c44100000000e9d12d8100000000e9cd8401000000000000000,0x5080100000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,31,23],⟨[0,1],[2]⟩⟩,[(31011,.vote 1 2),(30842,.vote 2 3),(10400,.vote 5 6),(7295,.vote 6 7),(3878,.both 5 6),(6205,.nested 6 7),(10369,.late 2 8)],0x10000000a4c0a8881000000092361b58100000007337d9b4100000006d2100f810000000883ff162100000006d2100f810000000632ad702100000005b18ee16100000006da309f410000000595756441000000034fedf1a100000002cac1c741000000025398873100000000ee4418010000000398424b4100000002caa91c4100000000ee39974100000000ee35edc1000000000000000,0x12000000000,5⟩,
  ⟨⟨[0,0,1,1,7,15,31,23],⟨[0,1,2],[]⟩⟩,[(1,.height 5),(4839,.height 7),(25848,.vote 1 2),(41786,.vote 2 3),(11671,.vote 5 6),(15039,.vote 6 7),(815,.nested 6 7)],0x1000000053fc9664100000004b5502e41000000042ad6f641000000053fc96641000000042ad6f641000000042ad6f64100000003a05dbe4100000003b7b64e41000000032768c701000000028b6b4e410000000206cdb88100000000e65e9c0100000000e64150010000000091d1b6410000000074a4d701000000003a4b188100000000000ea601000000000000000,0x5507ff81e0003f500001200000800000003ff02000fe88000000004,20⟩,
  ⟨⟨[0,0,1,1,7,15,31,31],⟨[0,1],[]⟩⟩,[(2325,.height 5),(4506,.height 7),(25074,.vote 1 2),(51164,.vote 2 3),(7990,.vote 5 6),(7081,.vote 6 7),(1860,.nested 6 7)],0x100000006bc14bf0100000005f8a5020100000005353545010000000471c5880100000005f8a502010000000471c588010000000471c5880100000003ae55cb01000000040b7620010000000355542601000000022776510100000001b3d9260100000001638dba81000000009767c401000000018f1cda010000000085099e010000000085099e01000000000000000,0x18000000000100,7⟩,
  ⟨⟨[0,0,1,1,7,15,31,47],⟨[0,1],[]⟩⟩,[(4946,.height 6),(4946,.height 7),(16353,.vote 1 2),(73755,.vote 2 3)],0x100000009366fc401000000081b6c98010000000700696c0100000005e5664001000000081b6c980100000005e566400100000005e566400100000004ca63140100000004ca63140100000003af5fe80100000003af5fe80100000002c387ee0100000001a884c201000000011b032c0100000001a884c201000000011b032c01000000000000000,0x484100a0001000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,31,63],⟨[0,1],[]⟩⟩,[(3884,.height 6),(4655,.height 7),(31408,.vote 1 2),(59668,.vote 2 3),(385,.slope 6 7)],0x100000007e181ef0100000006ed346e0100000006029a6631000000050c7b3e8100000006f9d0f201000000051135f001000000051135f001000000041ce86f0100000004104beb01000000031bfe6a01000000033b85b4010000000247383301000000016e7f3e0100000000f454d40100000000f4462e01000000000000000,0x1000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,31,95],⟨[0,1],[]⟩⟩,[(10725,.height 7),(4234,.vote 1 2),(62848,.vote 2 3),(7914,.vote 5 6),(1777,.gap 1 3),(2237,.successor 4),(6251,.both 5 6),(4014,.successor 6)],0x1000000097ffa61c1000000087ff945c1000000083885ca6100000006ffffafe1000000094d539b6100000006e5ad67e1000000074b5bade100000005fffa89d1000000053ff5aac1000000053fed96a100000002ffff49f1000000023ffa6ae100000003bffa0fd1000000018001aa01000000017ff995e1000000000000000,0xa000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,15,31,127],⟨[0,1],[]⟩⟩,[(9134,.height 7),(15215,.vote 1 2),(67885,.vote 2 3),(7765,.vote 5 6)],0x10000000a35422401000000092feeba01000000081f3586e1000000072547e6010000000908c3df0100000006fe1d0b0100000006fe1d0b0100000005f8c9a101000000061ff47c01000000051aa1120100000004154da801000000030ffa3e01000000030ffa3e01000000020aa6d401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,47],⟨[0,1],[]⟩⟩,[(9626,.height 6),(22744,.vote 1 2),(56078,.vote 2 3),(1925,.successor 3),(3851,.successor 5),(5776,.slope 4 5)],0x100000006ab75600100000005cf219101000000044d946501000000033a2d77010000000416889901000000025de0fb01000000025de0fb0100000001efbabd010000000294ecc70100000001efbabd01000000033a312081000000014a72ba01000000014a816001000000000000000,0x3000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,63],⟨[0,1],[]⟩⟩,[(11396,.height 6),(16103,.vote 1 2),(71944,.vote 2 3),(558,.vote 4 5)],0x10000000a3056600100000008ea4b940100000007b7691401000000066e2ce60100000009023df3010000000676285b010000000676285b0100000005301d8f0100000005182b300100000003d220640100000003d2206401000000028c159801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,2,2],⟨[0,1],[]⟩⟩,[(23312,.height 7),(27571,.vote 5 6),(14665,.vote 6 7),(7045,.wait 3 4 3),(11801,.nested 5 6),(15606,.nested 6 7)],0x1000000192a8ef88100000015de7910a1000000141dd1174100000012d93b20e100000010f57fa521000000104a2427010000000ec214b8810000000db4b55ec1000000109bf8b7d10000000be8d5b581000000089cba2cb1000000052ad9e7010000000d3f0c9a810000000b1f3dd1310000000a42c38e7100000007ad5d8b8100000006ca9312c10000000a1ceaca610000000646448761000000044e56def100000001b8f0dc01000000108ddaac810000000e1e3d32a10000000bf577b0e1000000096660b70100000007ad6a5cc10000000a94adb5d100000006be032181000000044e6006b100000001b8f82f0100000009407c4ea100000007ad5aec4100000006ca8f23e1000000043b782a01000000035efde7410000000646414051000000034c12c38100000001b8ee3cc1000000000000000,0x3500000,5⟩,
  ⟨⟨[0,0,1,1,7,23,2,3],⟨[0,1],[]⟩⟩,[(19555,.height 7),(5918,.vote 3 4),(31072,.vote 5 6),(13960,.vote 6 7),(5614,.wait 3 4 3),(9403,.nested 5 6),(14479,.both 6 7)],0x100000014ce72acd1000000126ac90dd1000000107773e4e1000000105757b2a10000000dc94e0cb10000000cfaacaba10000000bfa5fee610000000aebab5e010000000d3bf9cc01000000097d483a6100000006dcc13c81000000041e094b210000000a909dd52100000008dca06d51000000082cf78e11000000061debd3e1000000056942bad1000000080ee6e61100000004ffe02111000000036e642891000000015f586e610000000b9b5337810000000a3bfe2111000000077d4af221000000061df5dbb1000000086e4449b1000000055f3eef41000000036e642891000000015f586e61000000061df17e01000000056e489ec1000000035f41a70100000002af98c7c100000004ffe735c100000002a08e1281000000015f5e1881000000000000000,0x1da02102000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,2,5],⟨[0,1],[]⟩⟩,[(17655,.height 7),(12601,.vote 3 4),(26842,.vote 5 6),(14998,.vote 6 7),(5768,.both 3 4),(2672,.successor 4),(7091,.nested 5 6),(12373,.both 6 7)],0x1000000126d020ab100000010334947e10000000f68693ee10000000fea3e00410000000c7d519fd10000000b8f5368410000000b29e363c10000000a6117cf810000000bc367a921000000084dac472100000006eb6a90b10000000426d3b06100000009e45068e1000000085bbaee21000000079c9aa461000000051a0b9ea1000000049cf34df1000000063a5095710000000375b688410000000375ba28610000000162469021000000087d086e4100000009b00077b100000005a0c92341000000058920d71100000006eb70b0b10000000426d896c10000000375ba2861000000016246902100000004d8097f410000000213706ec10000000375c0486100000001624b768100000001624e5d01000000000000000,0x38103060600000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,2,7],⟨[0,1],[]⟩⟩,[(17774,.height 7),(13000,.vote 3 4),(29819,.vote 5 6),(11315,.vote 6 7),(5806,.both 3 4),(2690,.successor 4),(7138,.nested 5 6),(12456,.both 6 7)],0x1000000128ce3bcc1000000104f551c210000000f1a5714210000001005c4bfc10000000c85eaaa610000000ba361ad610000000b08e2a9610000000a73170d410000000bd7b0ff31000000085c0cbc0100000006f75e2831000000042e0dcf0100000009f5526c61000000086a1b6e4100000007a9a447910000000522d7448100000004a4e446e10000000644ed5c21000000037ba39201000000037ba7fbb10000000164af450100000009c0b009410000000592b19bc100000006f74b8db1000000042dfeed01000000037ba7fbb10000000164af450100000004e04a97c10000000216fb6f41000000037b9561310000000164a063010000000164a3eac1000000000000000,0xe01818181c00000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,2,9],⟨[0,1],[]⟩⟩,[(14103,.height 7),(9408,.vote 3 4),(42190,.vote 5 6),(18991,.vote 6 7),(210,.successor 2),(631,.wait 3 4 3),(420,.successor 4),(4664,.nested 5 6),(9383,.both 6 7)],0x10000000fdfeed4910000000e1f0dc6010000000d7dcdb1810000000cb1f6d6e10000000c2732e8410000000ae1aaaaa10000000a5f73f1410000000911665d4100000007dc06763100000007412962e1000000043b67569100000003a09222210000000731c765d1000000060ba47af10000000570e3c7f100000004d61672610000000407c763110000000407dff3e10000000305e1b7b100000001d05842f100000001358aed6100000006b641bc11000000060b7ef5210000000589483bc100000004d6001e7100000003a0889ac100000001357c4761000000026b0a1f0100000001d0496c010000000135900c01000000000000000,0xf76701020080080000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,23,2,11],⟨[0,1],[]⟩⟩,[(14160,.height 7),(9411,.vote 3 4),(42207,.vote 5 6),(18852,.vote 6 7),(211,.successor 2),(633,.wait 3 4 3),(422,.successor 4),(4683,.nested 5 6),(9421,.both 6 7)],0x10000000feed87bf10000000e2c2766010000000d64278fe10000000cbf21a4e10000000c024e1ed10000000aecf87ae10000000a4296c021000000091ace518100000007e4063e910000000748a42821000000043fb2eb3100000003a44fd561000000073954d971000000061201851100000005769a31d100000004db361ca1000000040bff6ef1000000040bfcc5e10000000308ff038100000001d22e3e510000000136ca29210000000611cfd66100000004db0ac19100000003a445acc10000000136bb8321000000026d9d4d0100000001d235f9c10000000136cea681000000000000000,0xf74e00404004000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,2,13],⟨[0,1],[]⟩⟩,[(13775,.height 7),(9304,.vote 3 4),(43490,.vote 5 6),(18903,.vote 6 7),(625,.both 3 4),(290,.successor 4),(4485,.nested 5 6),(9130,.both 6 7)],0x10000000f84faa1810000000dc8e8bd710000000d4ed91e710000000c7a17d4610000000bad12a4910000000a782a8a510000000a3801fad100000008e979436100000007b9350a0100000007212240c10000000428a434a100000003908fb2c1000000078b91c1b1000000066797d0c1000000055900ba5100000004eca3958100000003f60a41b100000003f5f7465100000002f87b51b100000001c84620c100000001302fe64100000005774261d100000004c0d19d810000000390928e0100000001302fe64100000001c859dde1000000013032c181000000000000000,0xf769e00040080200000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,2,15],⟨[0,1],[]⟩⟩,[(13817,.height 7),(9136,.vote 3 4),(46060,.vote 5 6),(16414,.vote 6 7),(627,.both 3 4),(290,.successor 4),(4498,.nested 5 6),(9158,.both 6 7)],0x10000000f88ad56d10000000dcb4207e10000000d32bc6c110000000c83c301610000000bac9165610000000a80581df10000000a197be53100000008f06b24e100000007bf5205010000000726c5b5c1000000042becbf61000000039360054100000007912bc991000000066c555d81000000055ce91ef100000004f057ea0100000003f8ffd3d100000003f90d18b100000002facae57100000001c9a844c100000001311b1fc100000004c48c35c10000000393745681000000013129c5c100000001c9a3c761000000013120cb01000000000000000,0x3dda7800080402000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,2,23],⟨[0,1],[]⟩⟩,[(12317,.height 6),(6843,.height 7),(13430,.vote 3 4),(41689,.vote 5 6),(13991,.vote 6 7),(6256,.wait 3 4 3),(5474,.nested 5 6)],0x1000000129dc95a8100000010634013010000000fc6a34d010000000ecae929810000000ce17aa9c10000000bab05bc010000000b5cb759010000000a12aed2810000000d00351bc1000000092d54390100000007a5c8dc810000000496adc60100000009706bf9c100000007f9aa534100000007251b0ac100000004c8ff3e4100000003f46ff5c100000006e1f58f8100000003d2dcfd4100000003d2e2b78100000001878f420100000007a5bfb4c10000000496a6730100000003d2e2b78100000001878f420100000003d2d98fc1000000018787ef0100000001878c8401000000000000000,0xe030c06038000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,2,31],⟨[0,1],[]⟩⟩,[(9904,.height 6),(5502,.height 7),(24968,.vote 3 4),(39625,.vote 5 6),(15598,.vote 6 7),(4402,.nested 5 6)],0x1000000109a43a0810000000ec20269010000000e441133010000000ce9c131810000000c9b0a6fc10000000b117ffa010000000ad2875f0100000009393ec28100000007fe6765010000000760fd8b01000000044de4f60100000003b07b1c0100000009394f3d4100000007fe77dfc100000006c3a082410000000588c924c1000000044df1c741000000041977548100000003131a69c100000001d83d8e01000000013ad3b40100000003b0826f01000000013ad3b401000000013adb0701000000000000000,0xea060c180e00000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,2,55],⟨[0,1],[]⟩⟩,[(7679,.height 6),(5162,.height 7),(9382,.vote 3 4),(47960,.vote 5 6),(17862,.vote 6 7),(1573,.successor 2),(4719,.wait 3 4 3),(3146,.successor 4),(2517,.nested 5 6)],0x10000000cd17624610000000b89be16c100000009d9b30fc10000000a625d060100000008e1001f610000000813a1f701000000073b9c738100000006ec40e641000000085d7079b100000005c4dfd58100000005c4d59ed100000003761db40100000005e53abc610000000531324cc1000000049d80da0100000002e2756901000000024ec3f64100000003d88f312100000001bb12838100000002e26788d100000001275f3c0100000002e26788d100000001275f3c01000000012759fe41000000000000000,0x1e030c0c0e00000000400000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,2,63],⟨[0,1],[]⟩⟩,[(6253,.height 6),(6253,.height 7),(19240,.vote 3 4),(48007,.vote 5 6),(20247,.vote 6 7)],0x10000000df9fecc010000000c94321e010000000c94321e010000000b2e6570010000000b2e65700100000009c898c20100000009c898c2010000000862cc140100000007afe5bd0100000006fcff660100000004e44c61010000000431660a01000000059732b80100000004e44c61010000000431660a01000000037e7fb30100000002cb995c0100000002cb995c010000000218b305010000000218b305010000000165ccae010000000165ccae01000000000000000,0x34042040c00000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,2,66],⟨[0,1],[]⟩⟩,[(31192,.height 7),(8215,.wait 3 4 3),(45442,.nested 5 6),(15151,.successor 6)],0x1000000259fedf0210000001f4310aec1000000195610a1c100000018ba1bd3210000001728a96d41000000190908e401000000131c08d7010000001381284a81000000131c2f6c810000000ee4502601000000043434cb4100000001fe7e09010000002f9c7ecca1000000283e98ad810000002089b1a04100000021370adea10000001a2c03db810000001948561a1100000013de030b0100000006fe0a20d10000000395df960100000022ecfe0e210000001ca9e7ebc1000000163aba2f2100000016a36e5f01000000113554e48100000010b694e7810000000cb243df010000000202288441000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,23,2,67],⟨[0,1],[]⟩⟩,[(31099,.height 7),(8210,.wait 3 4 3),(45446,.nested 5 6),(15245,.successor 6)],0x1000000259a069f410000001f3d174881000000194aa7a18100000018b4173641000000171d3413c100000019042bc6010000001311bc1f01000000137c17e7810000001315fafa010000000edee7df01000000042e33298100000001f8f876010000003034c90fe1000000282bf4b521000000207990210100000021257f4ae10000001a11fad181000000192fd7c2e100000013c8e5c50100000006f045ea61000000038b2c54010000001ca9f7ee81000000163aa9024100000016a46eb80100000011360bff8100000010b63dec010000000cb28d1d010000000201d86781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,2,71],⟨[0,1],[]⟩⟩,[(30734,.height 7),(8132,.wait 3 4 3),(45490,.nested 5 6),(15644,.successor 6)],0x10000002581b819010000001f234995010000001919641201000000189935820100000016f8cfabc100000018f995d00100000012efb04d01000000136dfd108100000012f7c9fb010000000ecb0cdd01000000041250bd0100000001e28a460100000030128a99c1000000281dc987c10000001ffd62e6c100000020cfcaae0100000019addf608100000018c5a4d1c100000013749c9f0100000006b38677c1000000035f74ec010000001637a3b401000000113f3b128100000010afa015010000000cb5b2c70100000001fcf6a701000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,2,75],⟨[0,1],[]⟩⟩,[(29035,.height 7),(10039,.wait 3 4 3),(44557,.nested 5 6),(16369,.successor 6)],0x100000025483eb7610000001f11787ec100000018114b22c100000018a4d073e100000015070102e100000017840cd001000000115e03ee8100000012518d83410000001357603e010000000e3e460b81000000043fa07e41000000019ad7c8010000002e56ca146100000026cddeeac10000001f0f11eee10000001e0689e8010000001781e5aa41000000186f7cc801000000121c79418100000006b373264100000002d4c11c010000001588469401000000106e02e4410000000c72f70981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,2,79],⟨[0,1],[]⟩⟩,[(28935,.height 7),(9981,.wait 3 4 3),(44587,.nested 5 6),(16496,.successor 6)],0x100000025409602210000001f08ab41410000001805d2ff41000000189b2e5fa100000015024a58a100000017864f6d01000000115894548100000012512aa2c1000000134b4085010000000e3994df81000000043528b3c100000001942d3d010000002e2270f121000000269ec9df410000001ee590aca10000001de8d75e010000001767f642c10000001849e681010000001204a42e81000000069c560dc100000002c7c3ea0100000010748c79c10000000c751c5a81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,2,87],⟨[0,1],[]⟩⟩,[(29852,.height 7),(7923,.wait 3 4 3),(45606,.nested 5 6),(16619,.successor 6)],0x10000002546aac1a10000001ee42f19c100000018a0d68ec100000018572d0ea100000016a3ecb6c100000018e30a5401000000129fb1c901000000134df9438100000012acd8cc810000000e9b95fc0100000003cd79244100000001ac1849010000002e80cd377100000026bc779f910000001ecd9ba4710000001fb38c910100000018bca1908100000017c16d725100000012a8645901000000061e59ea1100000002f532c601000000109dc2b7810000000cbdfecd0100000001efe1f541000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,2,95],⟨[0,1],[]⟩⟩,[(28545,.height 7),(9757,.wait 3 4 3),(44705,.nested 5 6),(16994,.successor 6)],0x100000025237934a10000001ee7057b4100000017d91b1441000000187633692100000014efe30ae1000000178f4b3b010000001143611581000000124fcebc41000000131c87be010000000e2778a481000000040c96cbc1000000017a32d9010000002d560ff9a100000025e6fe99410000001e438ee0210000001d74831801000000170268f24100000017b7458e0100000011a77533810000000642194dc10000000294f41a010000000c7d8cff81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,2,119],⟨[0,1],[]⟩⟩,[(27091,.height 7),(7134,.wait 3 4 3),(46040,.nested 5 6),(19736,.successor 6)],0x10000002489b5a7410000001e17d1d881000000171be8c481000000177fa3c14100000015ad53710100000018af48d10100000011b35fbd0100000012f65ad80100000011b390a4010000000e0987d90100000002eafe818100000000ff75f30100000028ba747981000000218ca732c10000001a388fa3810000001b71e65f0100000014fd0eee0100000013b0930e410000000f54527701000000043c325e2100000001a4db420100000001be803c81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,23,2,127],⟨[0,1],[]⟩⟩,[(28124,.height 7),(8521,.wait 3 4 3),(45349,.nested 5 6),(18007,.successor 6)],0x100000024e58a96210000001e903a94410000001801232ac1000000180d2e84a10000001569146ee100000018238d5501000000119475eb8100000012ab28f741000000127dec20010000000e268e4481000000039040aac1000000014e3233010000002c0654952100000024a5f0fe410000001d17d159a10000001c231c9501000000159fa4a241000000167d7b6001000000100ff65a810000000579a8c0c10000000242e63e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,3,2],⟨[0,1],[]⟩⟩,[(22760,.height 7),(27180,.vote 5 6),(16422,.vote 6 7),(6879,.wait 3 4 3),(11522,.nested 5 6),(15237,.nested 6 7)],0x100000017ed2da8710000001559e6065100000013a3c699410000001266f8ea61000000108e92c4a10000000fe74ea3810000000e688441010000000d618d8741000000103751bc510000000ba09bb801000000086886c1b1000000050b7ae5810000000adbd0ffd10000000a04913d51000000077ec60e0100000006a15d258100000009dfb13ce100000006203be541000000043443615100000001ae7832010000000f84d4ae710000000dc8c925510000000bad182261000000092d6ddb81000000077ee8d8410000000a54ad0d51000000069533220100000004345a44b100000001ae8a8181000000077ed85e4100000006a1789de10000000421ce5701000000034a8e9481000000062052c99100000003381e1f0100000001ae8a8241000000000000000,0x1d400000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,23,3,3],⟨[0,1],[]⟩⟩,[(21923,.height 7),(29065,.vote 5 6),(16611,.vote 6 7),(6626,.wait 3 4 3),(11098,.nested 5 6),(14676,.nested 6 7)],0x10000001639fe39010000001490e71e4100000012eae96e8100000011b9bf02c10000000ff2bad5410000000f519aaa010000000de0e775010000000ce39a7c810000000f9eae74210000000b332c950100000008196ba1e100000004dc07ae010000000a75917f6100000009a63e8be100000007383135010000000662f706810000000982c2c0c100000005e6959841000000040cba90e1000000019ead3a010000000d46db99410000000b3f0a1ac100000008d6e5c20100000007383c318100000009f3502921000000065724e701000000040cba90e1000000019ead3a01000000073838ce810000000663026cc100000003fade1401000000032b8b208100000005e69f18210000000319ca7301000000019eb4d381000000000000000,0x3a800000,6⟩,
  ⟨⟨[0,0,1,1,7,23,3,5],⟨[0,1],[]⟩⟩,[(17159,.height 7),(12790,.vote 3 4),(27288,.vote 5 6),(15644,.vote 6 7),(5606,.both 3 4),(2597,.successor 4),(6892,.nested 5 6),(12025,.both 6 7)],0x10000001153541cd10000000fbec6c5010000000ef99841010000000f77c9e7410000000c237e36d10000000b3c3060a10000000ad9991ea10000000a1672ec810000000b6ecd5ef10000000811f4952100000006b9a8ff810000000408f919e1000000081fbabae10000000765efe8d100000004f56d9b21000000047bd4c951000000060d93aa91000000035cdec441000000035cdf8471000000015857eaa1000000083fe0abe1000000096a3e4771000000057839742100000005613f375100000006b999a9c10000000408ecd541000000035ccd34f100000001584944a100000004b53dd7410000000204880bc1000000035ce27e3100000001585a4c0100000001585ae5c1000000000000000,0x38103060600000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,3,7],⟨[0,1],[]⟩⟩,[(17168,.height 7),(13011,.vote 3 4),(27558,.vote 5 6),(15130,.vote 6 7),(5608,.both 3 4),(2598,.successor 4),(6895,.nested 5 6),(12031,.both 6 7)],0x10000001155c109b10000000fc0fb93a10000000e96847de10000000f79e59c410000000c189d0f910000000b3dcdbfc10000000aa89234e10000000a17dfef010000000b70557821000000081318e46100000006ba8d54a100000004099051210000000820cee4610000000766d4763100000004f61cbce1000000047c6cc251000000060e4adfd1000000035d502091000000035d45d63100000001588a5261000000096b7729910000000561fbceb100000006ba7157d1000000040979ed41000000035d3386b100000001587bac6100000004b5c64e410000000204c69fc1000000035d3c28e1000000015882948100000001587a5901000000000000000,0x7021830300000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,3,9],⟨[0,1],[]⟩⟩,[(12677,.height 7),(12975,.vote 3 4),(38486,.vote 5 6),(23415,.vote 6 7),(67,.successor 2),(200,.wait 3 4 3),(133,.successor 4),(3931,.nested 5 6),(8115,.both 6 7)],0x10000000e5ea50a910000000d239678410000000c64f920c10000000b83d0a9610000000b26a4748100000009f461442100000009925986c1000000084f37f80100000006fce476b100000006aa24a4e100000003c83d1f51000000035fe0b2a100000005628fc93100000004d9ab3af1000000045bcf7f6100000003b0351891000000039e43bb0100000002c6e83bb100000001a5244c7100000001272b44e100000005f661be910000000557b430a100000004f5ac734100000004462086f10000000334a2d64100000001118a28e1000000022315b601000000019a4720c100000001118e8481000000000000000,0x7b4e020810030000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,3,11],⟨[0,1],[]⟩⟩,[(12508,.height 7),(18587,.vote 3 4),(37478,.vote 5 6),(17850,.vote 6 7),(186,.successor 2),(559,.wait 3 4 3),(373,.successor 4),(4136,.nested 5 6),(8322,.both 6 7)],0x10000000e0e2643810000000cde3281410000000bd44b33810000000b4283e0010000000a9ba9fce100000009a6acb5c10000000910391341000000080aef6e8100000006f8551ce1000000066f1c2e4100000003c0cf5161000000033792f9c1000000055c8157e100000004d3605ce1000000044a03504100000003931442e1000000039302732100000002ae439991000000019bc613e10000000112865341000000055c9368c1000000044a194b21000000033789348100000001128653410000000225006f01000000019bc97b0100000001127c8e01000000000000000,0x7b300c0600c0070000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,3,13],⟨[0,1],[]⟩⟩,[(12339,.height 7),(19620,.vote 3 4),(36981,.vote 5 6),(18046,.vote 6 7),(560,.both 3 4),(259,.successor 4),(4017,.nested 5 6),(8178,.both 6 7)],0x10000000db2f230e10000000c8107ee410000000bebb59e010000000b2d0fec810000000a757accc10000000960c64f8100000009274f9e0100000007fba16dc100000006eb32d1a10000000662f0e5c100000003b9b804e100000003317739c100000005bc83a56100000004ca1c8b210000000469280ec1000000038c41b6a1000000038c5091c100000002a93bbef10000000198bcbda100000001107d134100000004e55b51010000000441ebaa61000000033179ac0100000001107d13410000000198b2fa4100000001107f8581000000000000000,0xecc0300c00c01c000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,3,15],⟨[0,1],[]⟩⟩,[(12493,.height 7),(19050,.vote 3 4),(37355,.vote 5 6),(17924,.vote 6 7),(567,.both 3 4),(263,.successor 4),(4067,.nested 5 6),(8280,.both 6 7)],0x10000000ddeb82c210000000ca8fc36910000000beefb1f910000000b50d730610000000a8e327f11000000097ebe45b10000000921bdba3100000008152a3e21000000070145fb2100000006774f858100000003c5a2ea41000000033badd70100000005cedebf6100000004d97a5ed100000004773babc1000000039799f2b100000003979416b100000002b1ac55e1000000019dd84de10000000113e49d01000000044f8a18a1000000033ba1ae810000000113e49d01000000019dce90210000000113d87481000000000000000,0x3b300c0601807000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,23,3,23],⟨[0,1],[]⟩⟩,[(3537,.height 6),(13443,.height 7),(13029,.vote 3 4),(38527,.vote 5 6),(12853,.vote 6 7),(5906,.wait 3 4 3),(5168,.nested 5 6),(7537,.both 6 7)],0x100000010ca63d1810000000f29405c110000000e55ff38d10000000db79bad410000000bc1ee4fb10000000ad45256f10000000a6ab1c5510000000962ada8210000000c45f6b52100000008a9db34210000000738368a710000000454ed60e1000000073837f1b1000000067f657db10000000454ee6231000000039c1bee31000000067f6507b1000000039c1bb501000000039c1b64610000000171a475a100000007383719710000000454edd341000000039c1b64610000000171a475a1000000039c1bf3610000000171a4e8010000000171a4a781000000000000000,0xe030c06038000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,3,31],⟨[0,1],[]⟩⟩,[(9226,.height 6),(5126,.height 7),(26550,.vote 3 4),(39657,.vote 5 6),(15340,.vote 6 7),(4101,.nested 5 6)],0x10000000f3cd71cc10000000dbf8f14810000000d4a3a75810000000c079cbcc10000000bbe47d9610000000a4faa65010000000a150015810000000897b80d4100000007726da78100000006dfc5b581000000040288f801000000036fe1060100000007729330e1000000064d4178210000000527efbf6100000004029e06a100000003d1ba764100000002dd4c4de100000001b7f7d60100000001254fe401000000036fd609810000000125413e010000000125538d81000000000000000,0x3a81c1c1c0780000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,3,55],⟨[0,1],[]⟩⟩,[(5735,.height 6),(5748,.height 7),(9861,.vote 3 4),(49519,.vote 5 6),(19659,.vote 6 7),(1377,.successor 2),(4130,.wait 3 4 3),(2753,.successor 4),(1218,.nested 5 6)],0x10000000bb2f1c4410000000aa59acb810000000947964d8100000009a30a2b010000000863765dc1000000079e28b90100000006ef267a01000000069ba6be8100000007f06b92a100000005993abd0100000005bc72bde10000000394456e0100000004ae63ff81000000042d0ede0100000002a968eb010000000228226f81000000038c9353c100000001a6f1ed0100000002de3cfa610000000148e73801000000028630b1e1000000010276fe0100000001027cc381000000000000000,0xf01860603800000001000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,3,63],⟨[0,1],[]⟩⟩,[(5756,.height 6),(5756,.height 7),(19756,.vote 3 4),(49326,.vote 5 6),(19405,.vote 6 7)],0x10000000cdd9c10010000000b943fa8010000000b943fa8010000000a4ae340010000000a4ae34001000000090186d801000000090186d80100000007b82a700100000007137c3c01000000066ece08010000000480c36c0100000003dc1538010000000480c36c0100000003dc15380100000003376704010000000292b8d0010000000292b8d00100000001ee0a9c0100000001ee0a9c0100000001495c680100000001495c6801000000000000000,0xec0430303800000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,3,67],⟨[0,1],[]⟩⟩,[(30473,.height 7),(8367,.wait 3 4 3),(45426,.nested 5 6),(15733,.successor 6)],0x10000001f59b3c2210000001f0f5a7dc1000000190147a4c1000000188a05ec2100000016ad9bf64100000018bfb4eb0100000012b1a21201000000134036508100000012f41317810000000eb0197301000000040aa67a4100000001d258c40100000027cbad83010000001fda7219b10000002076627f0100000019677dcc8100000018b5192d110000001347fad70100000006ace05fd1000000034b6df8010000001cb71c61c1000000164818b4210000001694189701000000112aeae08100000010c876c3810000000cb11ee701000000020babee41000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,3,71],⟨[0,1],[]⟩⟩,[(30221,.height 7),(8309,.wait 3 4 3),(45458,.nested 5 6),(16011,.successor 6)],0x10000001f389828610000001efd7b794100000018df0b2c41000000187755ba61000000169525c14100000018b911b301000000129aa166010000001336f1448100000012dee8ea810000000ea289c50100000003f72b8ec100000001c2d70a01000000278a5ee2710000001f83d0ef910000002024f5c50100000019226d2281000000186afbebb1000000130d9d6f0100000006826e27f1000000032d1a4c010000001645c5f6610000001131ab648100000010c37e18810000000cb368d70100000002080aa0c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,3,75],⟨[0,1],[]⟩⟩,[(28607,.height 7),(10196,.wait 3 4 3),(44534,.nested 5 6),(16663,.successor 6)],0x10000001eebf299010000001ef01f170100000017b0ace80100000018870abf0100000014b16b86c1000000174b92ce0100000011150b8301000000122190f7810000001341ac23010000000e1b44dd01000000042817fb01000000017fd5b8010000002649fce7010000001ea03eb7010000001d79d56601000000170f29b781000000181a36430100000011c833c501000000067f4e6b0100000002ab70f001000000157782960100000010628f5f810000000c7151e501000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,3,79],⟨[0,1],[]⟩⟩,[(28530,.height 7),(10152,.wait 3 4 3),(44557,.nested 5 6),(16762,.successor 6)],0x10000001ee0681c410000001ee9a98d0100000017a7e62b81000000187fe8304100000014add71561000000174d6ee1010000001110e9298100000012215f874100000013389a4b810000000e17c3a581000000042030a201000000017abe020100000026258b95010000001e80221d410000001d62b01b0100000016faf8a64100000017fd2c1d8100000011b5b4a981000000066d723e0100000002a15ed00100000010678b9e410000000c72f70981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,3,87],⟨[0,1],[]⟩⟩,[(29427,.height 7),(8119,.wait 3 4 3),(45565,.nested 5 6),(16889,.successor 6)],0x10000001ecf5761e10000001ec4522ec100000018721cb541000000183b83cfe10000001648de78e100000018a4e620010000001252b0a681000000131a2aef41000000129afec6010000000e77b9138100000003b8cf5e410000000191b00801000000264c66aad10000001e725dbaf10000001f258e7801000000184998b64100000017809e20110000001255ec498100000005fbf9965100000002cd6e1c0100000010b35cca010000000cbb10118100000001fc265c41000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,3,95],⟨[0,1],[]⟩⟩,[(28168,.height 7),(9947,.wait 3 4 3),(44665,.nested 5 6),(17220,.successor 6)],0x10000001ea91202610000001eca0239c1000000177ddb89c1000000185d48d261000000149c0f14e10000001754f5260100000010fcaef081000000121f837441000000130d256c010000000e06a7c38100000003fa869b410000000162985e01000000257be039c10000001dea9caf610000001cf6f86c01000000169cfc97410000001775ef2601000000115f96c381000000061a3c0f4100000002727318010000000c7ab09381000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,3,119],⟨[0,1],[]⟩⟩,[(26747,.height 7),(7357,.wait 3 4 3),(45984,.nested 5 6),(19913,.successor 6)],0x10000001d651a82e10000001dfe3a5d4100000016f8fd9741000000176aa0c0e10000001558ff4e8100000018722c4901000000116cef830100000012c4cd4c0100000011a9836b810000000de9ea960100000002dd57a4c100000000ea340e010000002157d274a10000001a140a4e410000001b0c38190100000014aeaa920100000013a2be6ee10000000f23995201000000042860d57100000001870b6c0100000001cc753ec1000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,23,3,127],⟨[0,1],[]⟩⟩,[(27707,.height 7),(8761,.wait 3 4 3),(45283,.nested 5 6),(18248,.successor 6)],0x10000001e2678e6210000001e733fac4100000017a44bac4100000017f510a4210000001508e63da100000017dfcd95010000001143dd98810000001273c8f0c100000012718917010000000e026bc781000000037fdc10c1000000013513890100000024312f62410000001cb79a71210000001ba6f17901000000153f86ebc10000001638acfb010000000fd2c3d98100000005503422c1000000021d3f9201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,5],⟨[0,1],[]⟩⟩,[(9366,.height 6),(38303,.vote 1 2),(10492,.vote 3 4),(38623,.vote 5 6),(462,.both 1 2),(992,.wait 3 4 3),(496,.successor 4),(1265,.nested 5 6)],0x100000008a3b9cfa100000007a89d310100000008368ca401000000072fbbcbc10000000786e7e7c100000005a3db0e4100000005ead2c7c100000004e4014e410000000497720b8100000003dd2f3381000000024bb78e0100000001cf8afe0100000000f860ac0100000000d95552c1000000007c31cdc1000000005d25d341000000009b3b5f61000000003e193781000000003e164801000000000000000,0xe00001800001c0181800,7⟩,
  ⟨⟨[0,0,1,1,7,23,7,2],⟨[0,1],[]⟩⟩,[(19497,.height 7),(12818,.vote 3 4),(19599,.vote 5 6),(17762,.vote 6 7),(6687,.both 3 4),(3098,.successor 4),(8221,.nested 5 6),(12319,.nested 6 7)],0x100000014cd6ddb210000001255909d1100000010f51d9011000000127372a3a10000000e17eaf9510000000d2d96e0310000000c7d5d59b10000000c087a36e10000000da335981100000009a05b3e810000000805a8e61100000004d02bca8100000008d327d061000000055927723100000007385789d10000000402d6c9e10000000402db43f1000000019aba7c010000000bfa6c31210000000a4fec31110000000b3b2b75a100000006c2acf031000000066aed84e10000000805a8e61100000004d02bca810000000402d6b011000000019ab6d281000000059dab94e100000002682476a10000000402dfd7d1000000019abe2581000000019ac1ba61000000000000000,0x1822100000,5⟩,
  ⟨⟨[0,0,1,1,7,23,7,3],⟨[0,1],[]⟩⟩,[(18972,.height 7),(12964,.vote 3 4),(20371,.vote 5 6),(18185,.vote 6 7),(6507,.both 3 4),(3014,.successor 4),(7999,.nested 5 6),(11987,.nested 6 7)],0x10000001392931f2100000011d733cf51000000108040665100000011f438b7a10000000db6cb3a910000000cd2c61ef10000000c274c6a710000000bb58998e10000000d45497731000000095e11078100000007ce6cf1f100000004af0a588100000008962345010000000534352b71000000070695549100000003e731c32100000003e73b2ed1000000018faf56010000000a08c721510000000aeda3b4a1000000069408c6f1000000063ea3ebe100000007ce63ca3100000004af03058100000003e7369af1000000018fabac810000000576cad8e1000000025776bca100000003e7369af1000000018fabac81000000018fb335e1000000000000000,0x18908200000,5⟩,
  ⟨⟨[0,0,1,1,7,23,7,5],⟨[0,1],[]⟩⟩,[(18207,.height 7),(13663,.vote 3 4),(23702,.vote 5 6),(16109,.vote 6 7),(6244,.both 3 4),(2893,.successor 4),(7677,.nested 5 6),(11504,.nested 6 7)],0x100000011d1b61b010000000fd5ef6341000000111f113341000000113af308410000000d294479c10000000ba9dc9ec10000000c4e6d86c10000000b3cb0bfc10000000cbc2d6b8100000008fd4e8581000000077dbd2ca1000000047ea56e01000000083db09a6100000004fe95990100000006bdfc300100000003bee3c4e100000003beddfba1000000017f8c7a0100000009a152d1410000000a7cfae34100000006503b9ec100000005fe4514c1000000077dc1c081000000047ea9178100000003beddfba1000000017f8c7a01000000053e8f3841000000023f65e3c100000003bee28f81000000017f902381000000017f8b8281000000000000000,0x6084106000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,7,7],⟨[0,1],[]⟩⟩,[(17579,.height 7),(13690,.vote 3 4),(27615,.vote 5 6),(13776,.vote 6 7),(6029,.both 3 4),(2793,.successor 4),(7412,.nested 5 6),(11107,.nested 6 7)],0x100000011345a22210000000f4a1748b10000000f4a1748b100000010a2c6de210000000c8d4df1910000000b42db37910000000b42db37910000000ad973ed610000000c4bc918a100000008adf4cd01000000073ba544810000000456fa668100000007f4d9013100000004d271df5100000006827ffbb1000000039dd3b801000000039dd62061000000017254b0010000000a2049c62100000005c94b8561000000073ba0b0a10000000456f6bd01000000039dd18c81000000017251068100000005102e2f61000000022b80f521000000039dd62061000000017254b0010000000172569d21000000000000000,0xe041818180000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,7,9],⟨[0,1],[]⟩⟩,[(8519,.height 7),(14758,.vote 1 2),(21802,.vote 3 4),(27594,.vote 5 6),(19445,.vote 6 7),(2546,.nested 5 6),(5336,.both 6 7)],0x10000000961185001000000086d5d4b01000000086d5d4b0100000007c6b4ed810000000883ce5a010000000685e741010000000685e7410100000005a462198100000004aaf67f8100000004880028010000000288a3ab81000000024f3c4501000000033ebb73810000000280b81501000000026e06f98100000001e3591c01000000011c6b7e8100000000cc9309010000000484ef2d0100000003539b1d0100000003539b1d0100000002d85f7a010000000222470d0100000000b6163301000000011127fa8100000000b61aa701000000000000000,0x75438700f1818083c000000002000001000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,7,11],⟨[0,1],[]⟩⟩,[(8056,.height 7),(13105,.vote 1 2),(20806,.vote 3 4),(30773,.vote 5 6),(20202,.vote 6 7),(2280,.nested 5 6),(4778,.both 6 7)],0x100000008eca59981000000080629b18100000007f21169410000000764b27bc1000000080629b181000000063931e1810000000625199941000000056304c7810000000483addea1000000045821c9410000000282002a6100000002425bccc1000000030ca2a621000000026278e0610000000259e3d18100000001cf6d6251000000012366822100000000cfa9dc4100000002fa8a7081000000028c3244a100000001e924348100000000a308144100000000f49e120100000000a3140c01000000000000000,0xed40701c01e980e0207a6180c00c00400000001000000010000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,23,7,13],⟨[0,1],[]⟩⟩,[(9027,.height 7),(27777,.vote 1 2),(18064,.vote 3 4),(21914,.vote 5 6),(13697,.vote 6 7),(410,.both 3 4),(190,.successor 4),(2939,.nested 5 6),(5983,.both 6 7)],0x100000009a0c775a1000000089f6073c100000008b88a1c21000000082d2055a1000000088631298100000006991f938100000006b2493be100000005d7123a41000000050fc9a63100000004ac0d006100000002b9bd851100000002560681210000000381144f9100000002987b4c7100000002987f90a100000001f25abe91000000012b08e27100000000c75780610000000394eb3a61000000031d5ff8f10000000256067f4100000000c7578061000000012b05380100000000c7577e81000000000000000,0x3a83038180008000000200100000,7⟩,
  ⟨⟨[0,0,1,1,7,23,7,15],⟨[0,1],[]⟩⟩,[(8541,.height 7),(18562,.vote 1 2),(19927,.vote 3 4),(29589,.vote 5 6),(15478,.vote 6 7),(2553,.nested 5 6),(5350,.both 6 7)],0x10000000950c51941000000085c68f241000000085c68f24100000007cbd51b01000000085c68f2410000000673b0a4410000000673b0a44100000005a8174dc100000004ae0396e1000000048af85641000000028a45c9a10000000250ba67410000000340f34a610000000282697561000000026fa820c100000001e49ea711000000011d22cfe100000000cd174bc100000002da45c4a10000000223b2730100000000b68bcfc10000000111e83d4100000000b69ad381000000000000000,0x3aa0380700f00f0000000200000002000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,7,23],⟨[0,1],[]⟩⟩,[(11716,.height 7),(13625,.vote 1 2),(11327,.vote 3 4),(33211,.vote 5 6),(14391,.vote 6 7),(4195,.wait 3 4 3),(172,.successor 4),(3670,.nested 5 6),(7693,.both 6 7)],0x10000000b4644d7b10000000a02544f510000000a02544f5100000009b932308100000008fbc61611000000074d6b3011000000074d6b301100000006a596d92100000008ab547691000000061d6b3aa10000000520c411c10000000313a83b6100000004986bb5d1000000028b5dc7910000000491ed8f11000000028678dda10000000290628af100000001068d69210000000520b2f0a100000003139a87410000000290628af100000001068d692100000002905169d100000001067fb50100000001068e3941000000000000000,0x3c0c30701c0000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,7,31],⟨[0,1],[]⟩⟩,[(8121,.height 7),(32037,.vote 1 2),(15703,.vote 3 4),(25546,.vote 5 6),(11079,.vote 6 7),(2427,.nested 5 6),(5087,.both 6 7)],0x100000008d0d1bb3100000007e879c03100000007e879c03100000007544d228100000007e879c0310000000617c9ca310000000617c9ca31000000054b8043a100000004731d91710000000451cc5061000000026a50b29100000002339a792100000003cad82221000000026fa513a10000000250ee5a0100000001ccbe0891000000010f1b863100000000c30054610000000208cb534100000000ad99d06100000000ad97b281000000000000000,0x1d4060f00e000080000003402080000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,7,55],⟨[0,1],[]⟩⟩,[(22,.height 6),(3367,.height 7),(16583,.vote 1 2),(23962,.vote 2 3),(25061,.vote 3 4),(18402,.vote 5 6),(12581,.vote 6 7),(21,.wait 3 4 3)],0x100000004893aba21000000042853608100000003c6a6efc100000003664af7c100000003c556770100000003049e870100000003049e870100000002a4428f010000000249c2490100000002448066010000000186864241000000018294d8010000000240e51ac100000001801ef6010000000124471ce10000000120fdef0100000000c34a3b8100000000c0a94a010000000003376bf1000000000142440100000000015078c1000000000000000,0x20302c380000000000000000000000000006240000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,7,63],⟨[0,1],[]⟩⟩,[(1762,.height 6),(2667,.height 7),(21944,.vote 1 2),(22312,.vote 2 3),(22399,.vote 3 4),(20594,.vote 5 6),(8322,.vote 6 7)],0x1000000058bc10801000000050d0a1101000000048e531a01000000040f9c2301000000048e531a010000000390e52c010000000390e52c0100000003122e350100000002dfc4ef010000000293773e0100000001e2570101000000019609500100000001c9d22601000000013136c401000000013136c40100000000e4e9130100000000e4e9130100000000989b62010000000064d28c01000000000000000,0x70182c0100000000020420000000060302c00800000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,7,71],⟨[0,1],[]⟩⟩,[(29983,.height 7),(7577,.wait 3 4 3),(45955,.nested 5 6),(16485,.successor 6)],0x10000001baeabd6e100000018692f46c100000018692f46c1000000181b5d9a21000000153e30838100000012bd26118100000012bd261181000000135c717cc10000001265a7ce010000000e93d8c88100000003971dc9c1000000019f88f4010000001ef4ff4011000000191bc815c100000017cbc878f100000012dfae668100000006163c7eb100000003045c9c0100000016327207210000001190e08fc1000000108b698e010000000cd6f52e8100000001da3a2fc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,7,79],⟨[0,1],[]⟩⟩,[(28436,.height 7),(9237,.wait 3 4 3),(45140,.nested 5 6),(17187,.successor 6)],0x10000001af98c896100000017e4c6fac100000017e4c6fac100000018225382e1000000137d5dd50100000011581428010000001158142801000000126161a30100000012b5a8c0810000000e15c69d0100000003bb3bffc1000000015d7955010000001e0ac702e10000001723a23201000000176a17b68100000011a402a2010000000607a1e1c10000000283ac460100000010da7383010000000c9caa1601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,7,87],⟨[0,1],[]⟩⟩,[(10946,.height 3),(37783,.height 7),(12818,.wait 3 4 3),(25635,.nested 5 6),(12818,.successor 6)],0x1000000298cfec3c1000000243d3f0681000000243d3f068100000025b0a8a7810000001bde68340100000019142715010000001914271501000000186ffae24100000020ab590f8100000014f9562bc10000001299e06b41000000085ed2030100000020d2e72361000000136f2a45e10000001b7bfa38010000000fed9563a10000000df35dede10000000594823e010000000fedadb68100000007298ede81000000059495b381000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,23,7,95],⟨[0,1],[]⟩⟩,[(28146,.height 7),(9072,.wait 3 4 3),(45227,.nested 5 6),(17555,.successor 6)],0x10000001ad0268f8100000017c33bab8100000017c33bab810000001806a800c10000001369b9c1810000001148039b810000001148039b8100000012600b3ac10000001292db83810000000e08249f81000000039d0d4901000000014a2229010000001d92c83fc100000016d84808c100000016fd88a381000000115eee4e8100000005c4d42b01000000025e059a010000000ca2e31a81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,7,119],⟨[0,1],[]⟩⟩,[(44873,.height 7),(21431,.wait 3 4 3),(27563,.nested 5 6),(6132,.successor 6)],0x1000000289fc832a100000023d577e0c100000023d577e0c100000024701ec7a10000001bf9782e81000000195ac9d881000000195ac9d8810000001830b0fac1000000219ac3f171000000168292818100000013bec03c610000000991c03b0100000025d2a117d1000000181473f9c100000020b81af5a100000014b0a04781000000115f9e98d100000008a8c71e01000000053d515c41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,7,127],⟨[0,1],[]⟩⟩,[(27973,.height 7),(7898,.wait 3 4 3),(45841,.nested 5 6),(18288,.successor 6)],0x10000001a9ccd1d410000001791aec3010000001791aec30100000017af47100100000013ed0beb8100000011aeb23a8100000011aeb23a8100000012c3733a410000001208a0a9810000000e13f586810000000333792481000000012d1f67010000001cc49d270100000015c6a38b410000001614e3dd81000000100e12f481000000052d969281000000022a2e1e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,9,2],⟨[0,1],[]⟩⟩,[(2169,.height 5),(4395,.height 7),(39063,.vote 2 3),(25337,.vote 3 4),(12378,.vote 5 6),(14489,.vote 6 7),(77,.successor 3),(2092,.both 6 7)],0x100000007a405d9c100000006e6077501000000061206a50100000005613acf81000000055637dba1000000049ed2be810000000496065f0100000003dc6e2a01000000039e66e801000000031a09958100000002199a42810000000195406c81000000027c74d3c10000000200e91b810000000231f2d18100000001b6671941000000014adc3b61000000008c93b98100000004588f80c100000003e0daf8c100000002e8a20cc1000000026c83d88100000001f06920c100000001b261dec100000001744e690100000000ba28f2c1000000007c18f98100000000f838ec0100000000ba2ab101000000007c1c7601000000000000000,0x34c008048000006a03000c00000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,9,3],⟨[0,1],[]⟩⟩,[(2064,.height 5),(3908,.height 7),(3881,.vote 1 2),(40020,.vote 2 3),(25288,.vote 3 4),(10642,.vote 5 6),(12135,.vote 6 7),(73,.successor 3),(1991,.both 6 7)],0x100000006ded0ea51000000063a3b2a0100000005785baa4100000004d7f5baa100000005741116c10000000426d57da1000000041e75dc410000000375b04b41000000033a99308100000002c48b18e100000001d853c121000000016240b421000000024615b5b100000001d85fcf6100000001f7549d6100000001899eb711000000012735d331000000007610af6100000003b0df657100000002c4aaa571000000024e92c02100000001d875e571000000019d5ecab10000000162590ac100000000b12a0ab100000000761f556100000000ec34c00100000000b127900100000000761a6001000000000000000,0x34c000048080001901800c204040000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,9,5],⟨[0,1],[]⟩⟩,[(3101,.height 5),(6677,.height 7),(36635,.vote 1 2),(9434,.vote 3 4),(22132,.vote 5 6),(18838,.vote 6 7),(96,.both 1 2),(192,.both 3 4),(89,.successor 4),(2806,.both 6 7)],0x10000000a2bd33a8100000009176d2e8100000009450066010000000823ffc141000000091d54ae4100000006ec34ee810000000702fe8a4100000005e1fd1381000000058bcb1c0100000004c0f9f8c10000000349ca1241000000027ef70b4100000004d0fbe4e1000000034c38c4e100000002ee5af3c100000002982f39c100000001fb0fe13100000000e94d35c100000004b67e5941000000040a244f61000000035dc9b34100000002b16ed761000000025b3cdfe100000002051257810000000102890be100000000ac5c9fc10000000158b3d401000000010287480100000000ac591801000000000000000,0x3a6001000000000d4000000034c0880480048000,6⟩,
  ⟨⟨[0,0,1,1,7,23,9,7],⟨[0,1],[]⟩⟩,[(1654,.height 5),(2994,.height 7),(18116,.vote 1 2),(35647,.vote 2 3),(22328,.vote 3 4),(8919,.vote 5 6),(8695,.vote 6 7),(102,.both 3 4),(47,.successor 4),(1497,.both 6 7)],0x1000000055497258100000004cfd31661000000043c86066100000003c56f54a1000000043c8dd34100000003322244a100000003322244a100000002b1a1848100000002839f44010000000227ba6521000000016fca15a10000000113dd69e100000002337873210000000185015d210000000185015d2100000001327ad95100000000e5e2a341000000005bf478a10000000227a335d1000000016fc9de510000000141c79dd10000000113dcfb410000000089e6e811000000005bf478a10000000089e6b0c1000000005bf40a01000000000000000,0x34c000c80100008000000d40010000001a60401900400048000,7⟩,
  ⟨⟨[0,0,1,1,7,23,9,9],⟨[0,1],[]⟩⟩,[(10438,.height 7),(31213,.vote 1 2),(41169,.vote 2 3),(6741,.vote 6 7),(4134,.wait 5 6 6),(6304,.nested 6 7)],0x10000000916fa514100000007ec581f41000000076a48394100000006a71e28c100000007293e95810000000677d51a810000000677d51a8100000005da2051c1000000055706af01000000049ebafa210000000341cf574100000002c5a28a8100000004639c0b0100000003b232900100000003b232900100000003147f7801000000024f5f9a0100000000ec8ca401000000046397d12100000003b22f2e8100000003b22f2e8100000003147a65c1000000024f5b602100000000ec89428100000002c5a5ec0100000001d919480100000001d91948010000000162d2f60100000000ec8ca401000000000000000,0x1478000800600000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,23,9,11],⟨[0,1],[]⟩⟩,[(2623,.height 5),(4887,.height 7),(12324,.vote 1 2),(56376,.vote 2 3),(16221,.vote 3 4),(5125,.vote 6 7),(2444,.both 6 7)],0x10000000707b8c8c10000000630dbe6c10000000509cb454100000004832222c1000000049c23fb41000000041a9e8681000000043812110100000003b68c9c41000000039e95d5c100000002ee7076a10000000243cd380100000001c2431e8100000002e422dbc10000000258560b81000000028010f18100000001f44421410000000177326d610000000096117d81000000025864b18100000001f45a1a41000000017744bce10000000096202381000000012c2db40100000000e1224701000000009616da01000000000000000,0xa9c14c01200a980480024000200000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,9,13],⟨[0,1],[]⟩⟩,[(2343,.height 5),(4365,.height 7),(22247,.vote 1 2),(48905,.vote 2 3),(14366,.vote 3 4),(5590,.vote 6 7),(2183,.both 6 7)],0x1000000064787ba7100000005879cde7100000004612c08c10000000407c726710000000467b7449100000003c4bb34c100000003aa6f8621000000035109ea31000000033b9ff771000000029e4a92210000000205de3bc100000001922a5e21000000033ea35161000000023bb7236100000002183d1b6100000001bed83911000000014f2129310000000086093d6100000002184bc16100000001beee3211000000014f3378b1000000008617e361000000010c22940100000000c919ef010000000086114a01000000000000000,0x28e04600400804001000053012000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,9,15],⟨[0,1],[]⟩⟩,[(1823,.height 5),(3396,.height 7),(18992,.vote 1 2),(41975,.vote 2 3),(21735,.vote 3 4),(5512,.vote 5 6),(4870,.vote 6 7),(1698,.both 6 7)],0x100000005f8dcef8100000005638bd68100000004ce3abd810000000438e9a48100000004d55ee8c100000003a3988b8100000003a3988b81000000030e47728100000002bd8eb8810000000271d22e410000000192ec86810000000138e7a5c1000000028654fb4100000001bcdbd54100000001bcdbd541000000015bb157e10000000104c4a59100000000684d374100000001a13931210000000138ea888100000000684d3741000000009c7827010000000068501a01000000000000000,0x68e0034c00c0105000053000000d30034c0000100,7⟩,
  ⟨⟨[0,0,1,1,7,23,9,23],⟨[0,1],[]⟩⟩,[(1740,.height 5),(3242,.height 7),(21137,.vote 1 2),(31396,.vote 2 3),(28534,.vote 3 4),(7952,.vote 5 6),(4268,.vote 6 7),(109,.wait 3 4 3),(1621,.both 6 7)],0x100000005a747b7c10000000519095821000000048a349c7100000003fb610f61000000048a336dd1000000036c8c53b1000000036c8c53b100000002ddb8c6a100000002b900f20100000002556c32a1000000018e4ab721000000012ab7266100000002668dcb9100000001ac79139100000001ac791391000000014f6eb79100000000f8eb54a10000000063926221000000015c809a91000000012ab50c4100000000955cc1d100000000639262210000000063904801000000000000000,0xc6000000840018600000000002,7⟩,
  ⟨⟨[0,0,1,1,7,23,9,31],⟨[0,1],[]⟩⟩,[(1614,.height 5),(1614,.height 6),(1614,.height 7),(17849,.vote 1 2),(40972,.vote 2 3),(24702,.vote 3 4),(7762,.vote 5 6),(3871,.vote 6 7)],0x100000005694eac0100000004dec6ce0100000004543ef00100000003c9b7120100000004543ef001000000033f2f3401000000033f2f340100000002b4a7560100000002867a0c01000000022a1f780100000001716a500100000001150fbc0100000002584cc201000000019f979a01000000019f979a0100000001433d060100000000e6e27201000000005c5a940100000001150fbc01000000005c5a9401000000005c5a9401000000000000000,0xed7003ac1040480034c0000076b800d60401200,8⟩,
  ⟨⟨[0,0,1,1,7,23,9,55],⟨[0,1],[]⟩⟩,[(1982,.height 6),(1982,.height 7),(15621,.vote 1 2),(36584,.vote 2 3),(25959,.vote 3 4),(11860,.vote 5 6),(6012,.vote 6 7)],0x100000004df853c01000000046e1c080100000003fcb2d401000000038b49a00100000003fcb2d4010000000319e06c010000000319e06c0100000002a877380100000002a877380100000002370e040100000001c5a4d00100000001543b9c01000000018cf03601000000011b870201000000011b87020100000000e2d2680100000000aa1dce01000000007169340100000000aa1dce010000000071693401000000000000000,0x340110004000000140000500200000,6⟩,
  ⟨⟨[0,0,1,1,7,23,9,63],⟨[0,1],[]⟩⟩,[(1616,.height 6),(1969,.height 7),(15072,.vote 1 2),(36044,.vote 2 3),(27135,.vote 3 4),(12761,.vote 5 6),(5403,.vote 6 7)],0x10000000472580401000000040bc6b10100000003a5355e01000000033ea40b0100000003a5355e0100000002d812b80100000002d812b80100000002718165010000000271816501000000020af0120100000001a45ebf01000000013dcd6c01000000018a55b5010000000119aaef010000000119aaef0100000000e1558c0100000000a90029010000000070aac601000000005c77e001000000000000000,0xd006208014000000100003400800000,7⟩,
  ⟨⟨[0,0,1,1,7,23,9,73],⟨[0,1],[]⟩⟩,[(4337,.height 5),(38602,.height 7),(38695,.vote 5 6),(823,.successor 3),(17543,.wait 5 6 6)],0x100000023eba861210000001f36b595210000001f36b595210000001a52ab1f2100000021a89efbe10000001cc497f0c10000001cc497f0c100000017e090e5a1000000156ea0a92100000012fc89da810000000ba68bbd2100000009347bc44100000019bec45401000000174cc66c01000000174cc66c0100000014dac8840100000010e6027f0100000008a0d2fc010000000c39f5880100000009c7f7a00100000009c7f7a0010000000755f9b80100000004e3fbd001000000000000000,0x90000000,4⟩,
  ⟨⟨[0,0,1,1,7,23,9,75],⟨[0,1],[]⟩⟩,[(4371,.height 5),(38977,.height 7),(38103,.vote 5 6),(831,.successor 3),(17718,.wait 5 6 6)],0x10000002443721f410000001f830650410000001f830650410000001a930da74100000021fafcb6c10000001d0b046e810000001d0b046e81000000181b0c264100000015a314fe41000000132b13de010000000bc323ac41000000094b234d810000001e5938e60100000017861c28010000001be1403b01000000150e237d01000000110fc7db0100000008b648260100000009dfe2ac010000000767ea010100000004eff15601000000000000000,0x90000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,23,9,77],⟨[0,1],[]⟩⟩,[(4377,.height 5),(39046,.height 7),(37994,.vote 5 6),(833,.successor 3),(17751,.wait 5 6 6)],0x100000024538e5b210000001f910be1210000001f910be1210000001a9edf41210000002209f82be10000001d17d28cc10000001d17d28cc10000001825aceda100000015acb2a1210000001333874e810000000bc8596121000000094f3c10410000001e66f486010000001bedde36010000001790c0c4010000001517aa7401000000111781650100000008ba3ae40100000009e4594001000000076b42f00100000004f22ca001000000000000000,0x90000000,4⟩,
  ⟨⟨[0,0,1,1,7,23,9,79],⟨[0,1],[]⟩⟩,[(4104,.height 5),(39168,.height 7),(37907,.vote 5 6),(644,.successor 3),(644,.successor 4),(17532,.both 5 6)],0x100000024632e8d810000001f9f95c1810000001f9f95c1810000001ac9902981000000220ab302010000001d223c35410000001d223c3541000000184c32348100000015ceb5624100000013515304810000000bd8ee30c1000000095b83018100000022b9372cc10000001bed9960c10000001bed9960c100000015346860c1000000112b2581e100000008c136000100000007785330c100000004fae80181000000000000000,0x90000000,4⟩,
  ⟨⟨[0,0,1,1,7,23,9,95],⟨[0,1],[]⟩⟩,[(33243,.height 7),(23492,.vote 5 6),(21632,.both 5 6),(10021,.successor 6),(11611,.slope 3 4)],0x100000017f1b5d701000000143a9ed601000000143a9ed601000000108387d5010000001bd6483e01000000181f319701000000181f31970100000014681af00100000014c3170201000000122ab2f2010000000a618bae0100000007c928520100000016a584830100000012ee6d820100000012ee6d82010000000f375681010000000cf9ee29010000000530c604010000000530c55001000000000000000,0x90000,4⟩,
  ⟨⟨[0,0,1,1,7,23,9,127],⟨[0,1],[]⟩⟩,[(34587,.height 7),(65413,.vote 5 6)],0x100000022c9e0c9010000001eec5608010000001eec5608010000001b0ecb47010000001eec5608010000001b0ecb47010000001b0ecb4701000000173140860100000017314086010000001353b5c5010000000f762b04010000000b98a0430100000017314086010000001353b5c5010000001353b5c5010000000f762b04010000000b98a0430100000007bb158201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,11,2],⟨[0,1],[]⟩⟩,[(7251,.height 7),(36172,.vote 2 3),(21556,.vote 3 4),(10595,.vote 5 6),(17042,.vote 6 7),(133,.successor 3),(2830,.wait 5 6 6),(4421,.nested 6 7)],0x100000009751b00c10000000889d61f01000000070944240100000006a413df81000000064201890100000005b12ec0010000000562c0140100000004be51a001000000046d6a150100000003cb7480010000000287a7d58100000001e5ba40010000000287bc5001000000021bc798010000000194d5b20100000000a1ef140100000005a98088c1000000050f33310100000003cb600581000000032972700100000002878cda010000000236a54f0100000001e5a7440100000000f2d2238100000000a1dc18010000000143de280100000000f2e69e0100000000a1ef1401000000000000000,0x320000000080000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,11,3],⟨[0,1],[]⟩⟩,[(6502,.height 7),(40356,.vote 2 3),(23498,.vote 3 4),(9363,.vote 5 6),(13780,.vote 6 7),(2501,.wait 5 6 6),(4001,.nested 6 7)],0x1000000084abc2ee100000007ad5429a1000000065d81a08100000006000bec2100000005b525b09100000005301e04c100000004e9757c810000000452c3aea100000003f05cf2210000000375695881000000024314b4a100000001bab4ac41000000023c6ef80100000001dd0724010000000165c55b01000000008f1bbe01000000049a3b94a1000000037c0f152100000002f3af0cc1000000025de295a100000001fb7bd92100000001c8161e8100000000dd4f59a1000000009c7d3041000000011e377c0100000000d6a99d01000000008f1bbe01000000000000000,0x1a800000000240004000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,11,5],⟨[0,1],[]⟩⟩,[(1654,.height 5),(6405,.height 7),(36368,.vote 1 2),(5803,.vote 3 4),(19615,.vote 5 6),(28508,.vote 6 7),(102,.both 3 4),(47,.successor 4),(1497,.both 6 7)],0x100000008f2c61881000000080c6b20610000000812b6e3010000000733bd85a10000000806272aa1000000063ed98ca1000000063ed98ca1000000055cc1e381000000052ebfa301000000047143db210000000357bca2a1000000029a390de100000002b91313f10000000204f5a72100000001d70a5ea1000000011f224aa100000002770b6de10000000227a335d100000001c2506221000000016fc9de510000000141c79dd10000000113dcfb410000000089e6e811000000005bf478a10000000089e6b0c1000000005bf40a01000000000000000,0x3f3f7d9a8000000000000090000000000003f35000000000009000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,23,11,7],⟨[0,1],[]⟩⟩,[(633,.height 5),(2191,.height 7),(15909,.vote 1 2),(32737,.vote 2 3),(27049,.vote 3 4),(10923,.vote 5 6),(9928,.vote 6 7),(39,.both 3 4),(18,.successor 4),(573,.both 6 7)],0x100000003711250b100000003205bb76100000002c7ac24b1000000027e9a8a0100000002c7afca71000000022853e4710000000225eaf75100000001d93ec62100000001c7a10a410000000186900ba100000001224351c100000000e12ead6100000000f47009a100000000b6f428e100000000a2ba9be1000000005efe192100000000d32318f1000000008cc56e31000000007b27b251000000006995c0410000000034c812f10000000023327b210000000034c73a61000000002330ca01000000000000000,0x600f803f0fcf391e6ea078018000003ff8680ec1e08f80380179dc0e0002600403b300ee380000000a161fe7e79c8f96807a43c004023b81c0000007007e007f0fcf391e6ea03a1c100f803f0fcf391e4d4047607b0f0603601e4206fcee07001013800007f340701000000000680009003ffcd01c0700100504000000000002,24⟩,
  ⟨⟨[0,0,1,1,7,23,11,9],⟨[0,1],[]⟩⟩,[(7584,.height 7),(10241,.vote 1 2),(53743,.vote 2 3),(16110,.vote 3 4),(4737,.vote 6 7),(3004,.wait 5 6 6),(4581,.nested 6 7)],0x1000000077b96cf4100000006a29bef4100000005da03172100000004f0a62f4100000005a4cd91c100000004b31e6a810000000532272b0100000004407803c100000003e1348001000000035b4f5f21000000025dc3de4100000002038eca8100000002af80fa01000000023ce1b70100000001ada7748100000000abd54201000000034b5484c100000002af8ffe8100000002d8bcc401000000023cf83dc100000001adba3a2100000000abe446810000000157c7d0010000000101d5dc0100000000abe3e801000000000000000,0x28e0240000118000002000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,11,11],⟨[0,1],[]⟩⟩,[(4471,.height 7),(12163,.vote 1 2),(42675,.vote 2 3),(24529,.vote 3 4),(6972,.vote 5 6),(4720,.vote 6 7),(1771,.wait 5 6 6),(2700,.nested 6 7)],0x100000005777c8c2100000004f791f721000000045f96d68100000003f7bccd21000000048fb7edc1000000038fe2c3c1000000035fc1ac8100000002f7e7a3210000000264fa43a1000000025fec828100000001652519a1000000012ff6414100000001955988010000000151ca9c0100000000fd57f501000000006556620100000001fa893bc10000000195394c21000000012fe95c810000000065497d4100000000caacc40100000000980193010000000065566201000000000000000,0x369c006980180081a6041020008000014800001200000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,11,13],⟨[0,1],[]⟩⟩,[(856,.height 5),(2660,.height 7),(17222,.vote 1 2),(38128,.vote 2 3),(23445,.vote 3 4),(9099,.vote 5 6),(7791,.vote 6 7),(798,.both 6 7)],0x1000000043ba2e88100000003d70af4810000000372730081000000030ddb0c81000000037273008100000002a943188100000002a94318810000000244ab2481000000021ec0e98100000001dcb803c10000000155910181000000010cd1c24100000001346fdc6100000000e85a38c100000000c69a08f1000000006de690c100000000f1a8d58100000000c40429e10000000093045181000000003104a0c100000000497898010000000030fb1001000000000000000,0x74c003a601800d800c00010d01004000001a600006980080000ed38080769c01800eb00180108d3000000001a600048000000002,11⟩,
  ⟨⟨[0,0,1,1,7,23,11,15],⟨[0,1],[]⟩⟩,[(470,.height 5),(2698,.height 7),(17011,.vote 1 2),(37239,.vote 2 3),(22925,.vote 3 4),(9766,.vote 5 6),(9452,.vote 6 7),(438,.both 6 7)],0x100000003fbd96a8100000003a1364a810000000344bb96c100000002ebf00a810000000346932a8100000002914cea81000000028f7556c10000000236a9ca810000000221d9198100000001da2f16c1000000016c92d981000000012139af4100000001139449e100000000c664f5c100000000b8f293c10000000083290bc1000000006b9a21610000000050b3f381000000001ae797c10000000028572601000000001ae4c401000000000000000,0x1a6000e9801800d8001dfff300004103400800c00000006980000d300820000200769c0200ed3a007001d3400007efff9c000821a6000000000000d3000024000000000002,22⟩,
  ⟨⟨[0,0,1,1,7,23,11,23],⟨[0,1],[]⟩⟩,[(1017,.height 5),(2276,.height 7),(17184,.vote 1 2),(36071,.vote 2 3),(29298,.vote 3 4),(8483,.vote 5 6),(4660,.vote 6 7),(64,.wait 3 4 3),(948,.both 6 7)],0x100000003d0b7f6810000000372ad478100000003104b9a4100000002b5e80981000000031046d6c100000002578308c10000000253865c4100000001f922cb8100000001e3b9c401000000019e95a481000000011f4e598100000000da2efd81000000012b6812e100000000ea2587e100000000acb61321000000004ff9cc8100000000cbcf784100000000aea83f0100000000575dda41000000003a3b6481000000003a317601000000000000000,0x61c490743840020340730c0020e00001a3a389068761d0e39000,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,23,11,31],⟨[0,1],[]⟩⟩,[(161,.height 5),(2564,.height 7),(15874,.vote 1 2),(35806,.vote 2 3),(25859,.vote 3 4),(11091,.vote 5 6),(8496,.vote 6 7),(150,.both 6 7)],0x1000000038fb362c10000000341bce3c100000002f375a4e100000002a5cfe5c100000002f41724a100000002582a26a1000000025788a6e10000000209e2e7c1000000020363358100000001bbec68c10000000167763781000000011ebc6b4100000001303699e100000000e68abce1000000009d2f9fc1000000008ac2d3c1000000001ba3ed81000000000936c3c10000000009366601000000000000000,0x1d6041d8072182304db7f166c048c075003ae14e0100001ac02014012d7fc59780800eb00c0bac80b91702698330736014d400000003580005003fe1e0000002,24⟩,
  ⟨⟨[0,0,1,1,7,23,11,55],⟨[0,1],[2]⟩⟩,[(20085,.vote 1 2),(28041,.vote 2 3),(27785,.vote 3 4),(13591,.vote 5 6),(5484,.vote 6 7),(2507,.late 2 7),(2507,.late 2 8)],0x10000000629f7f601000000059a8454010000000470ebed81000000047b9d100100000004bdfe4fc100000003ec296e01000000039f170bc1000000035cb5cc01000000035cb5cc0100000002cd422a01000000023dce880100000001ae5ae6010000000166a11501000000011ee7440100000000d72d7301000000008f73a20100000000d72d7301000000008f73a201000000000000000,0x2040000000001000000800000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,11,55],⟨[0,1,2],[3]⟩⟩,[(19917,.vote 1 2),(29640,.vote 2 3),(28360,.vote 3 4),(12481,.vote 5 6),(4976,.vote 6 7),(2313,.late 3 7),(2313,.late 3 8)],0x1000000052b825c010000000418f15c810000000422ceb00100000004600cf141000000039e74da010000000357594541000000031a1b0401000000031a1b04010000000295c12e010000000211675801000000018d0d8201000000014ae097010000000108b3ac0100000000c686c101000000008459d60100000000c686c101000000008459d601000000000000000,0x1020000000040000004000,6⟩,
  ⟨⟨[0,0,1,1,7,23,11,55],⟨[0,1,2,3],[]⟩⟩,[(1123,.height 6),(1123,.height 7),(39970,.vote 1 2),(25604,.vote 2 3),(20577,.vote 3 4),(8615,.vote 5 6),(2988,.vote 6 7)],0x1000000024253c2010000000202119001000000024253c20100000001c1cf5e0100000001c1cf5e0100000001818d2c0100000001818d2c0100000001414afa01000000010108c80100000000c0c6960100000000a0a57d0100000000808464010000000060634b0100000000404232010000000060634b010000000040423201000000000000000,0x101801104002,7⟩,
  ⟨⟨[0,0,1,1,7,23,11,63],⟨[0,1],[2]⟩⟩,[(22559,.vote 1 2),(31982,.vote 2 3),(21111,.vote 3 4),(13170,.vote 5 6),(4619,.vote 6 7),(2120,.wait 6 7 6),(4439,.late 2 8)],0x10000000597261f01000000051825ea01000000040afdcac1000000041a258001000000045a9a726100000003a0d5c2010000000351391a61000000031c2516010000000305633a010000000297746a01000000020762d001000000018e131201000000014bbc5101000000010963740100000000c70a97010000000084b1ba010000000084af9e01000000000000000,0x120000040000000001200000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,11,63],⟨[0,1,2],[3]⟩⟩,[(25180,.vote 1 2),(34125,.vote 2 3),(20753,.vote 3 4),(9636,.vote 5 6),(4085,.vote 6 7),(2011,.wait 6 7 6),(4210,.late 3 8)],0x100000004d4da772100000003d594bb0100000003e3f48b210000000421167d010000000370e729c100000003256567c100000002f30e9f2100000002dd784ca1000000027536148100000001ec9260a1000000017984ff41000000013a91c90100000000fba7d40100000000bcbddf01000000007dd3ea01000000007ddd2b41000000000000000,0x2800000002400000,6⟩,
  ⟨⟨[0,0,1,1,7,23,11,63],⟨[0,1,2,3],[]⟩⟩,[(1055,.height 6),(1055,.height 7),(51994,.vote 1 2),(22690,.vote 2 3),(14773,.vote 3 4),(6379,.vote 5 6),(2054,.vote 6 7)],0x1000000021f4eea0100000001e2f0d001000000021f4eea0100000001a692b60100000001a692b601000000016a349c01000000016a349c01000000012dd6820100000000f178680100000000b51a4e010000000096eb41010000000078bc3401000000005a8d2701000000003c5e1a01000000003c5e1a01000000000000000,0xa00000010002,6⟩,
  ⟨⟨[0,0,1,1,7,23,11,75],⟨[0,1],[]⟩⟩,[(37951,.height 7),(41706,.vote 5 6),(911,.successor 3),(19431,.wait 5 6 6)],0x10000002044b4ed210000001c20fbdd210000001c20fbdd2100000017c92213210000001dcaa7091100000019f525f5c1000000198cdb4f81000000159d4792a100000013714849210000001145692f810000000ac194b5210000000895ac694100000015832038010000001357335301000000100847cd01000000087b92da0100000008afb394010000000683c6af010000000457d9ca01000000000000000,0x460000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,11,79],⟨[0,1],[]⟩⟩,[(37752,.height 7),(41984,.vote 5 6),(694,.successor 3),(694,.successor 4),(18876,.both 5 6)],0x10000002043825d810000001c1f4577810000001c1f45778100000017e72d8f810000001dd7faa42100000019ef480541000000199fe4fbc100000015b7349c8100000013875b2441000000115766b0810000000ac7c84ac10000000897dcd581000000199ff6f8c1000000135fae1ec10000001003f1ece100000008702fd001000000068fb062c1000000045fc4ed81000000000000000,0x460000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,11,95],⟨[0,1],[]⟩⟩,[(28954,.height 7),(35083,.vote 5 6),(8915,.wait 3 4 3),(18667,.both 5 6),(8380,.successor 6)],0x10000001aa0891601000000177c145da1000000177c145da10000001427c63a0100000015d9b44aa1000000153ee536910000001310e14ab100000011ea913ba100000011f9c881510000000fbc8daba100000009048b643100000006c744dfe100000010f9d2c9610000000d963087610000000b58deb051000000049940f401000000047aa465e1000000000000000,0xa6000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,23,11,127],⟨[0,1],[]⟩⟩,[(29720,.height 7),(70280,.vote 5 6)],0x10000001de4aa08010000001a925e40010000001a925e400100000017401278010000001a925e40010000001740127801000000174012780100000013edc6b00100000013edc6b001000000109b7ae8010000000d492f200100000009f6e35801000000109b7ae8010000000d492f200100000009f6e3580100000006a4979001000000000000000,0x40000000000,4⟩,
  ⟨⟨[0,0,1,1,7,23,13,2],⟨[0,1],[]⟩⟩,[(1391,.height 5),(5594,.height 7),(35626,.vote 1 2),(6613,.vote 3 4),(15881,.vote 5 6),(33510,.vote 6 7),(86,.both 3 4),(40,.successor 4),(1259,.both 6 7)],0x100000007cfbb51d100000007056c30c1000000070020ace1000000064404336100000006fad85121000000057014bf21000000057014bf2100000004ac063a01000000048554310100000003e0034f6100000002ed5aeb61000000024806e1a1000000025c08909100000001bea4fe610000000197f491e100000000fd587de1000000025e549d810000000212b1bb6100000001cff5fcf1000000017ab2c7a10000000135508171000000010e9e787100000000e7f9d5c10000000073fdb0b1000000004d55e5e10000000073f9c2c1000000004d4e0a01000000000000000,0x1200008000000000120000000000000000640000800000240000000008000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,3],⟨[0,1],[]⟩⟩,[(1443,.height 5),(6037,.height 7),(36204,.vote 1 2),(6874,.vote 3 4),(16489,.vote 5 6),(31517,.vote 6 7),(89,.both 3 4),(41,.successor 4),(1305,.both 6 7)],0x1000000085ea624b1000000078b936b5100000007861660b100000006bc32bb4100000007809ed81100000005d9b43e1100000005d9b43e1100000005079b256100000004df7a4ac1000000042d4ff521000000032adbfd810000000278ac25e10000000286c7424100000001dcc2c9e100000001b4b3aaa100000001144172a100000002264c2e3100000001e10c37710000000188ae73910000000140b61431000000011895399100000000f08b9d410000000078385ef100000000502940a100000000784ef2a10000000050391c01000000000000000,0xc800020000000000900000000000000006400008000002000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,5],⟨[0,1],[]⟩⟩,[(12620,.height 7),(44998,.vote 1 2),(12593,.vote 5 6),(16830,.vote 6 7),(164,.both 1 2),(176,.successor 3),(176,.successor 4),(4786,.both 5 6),(7658,.nested 6 7)],0x10000000bf60a8a010000000a970d6b410000000b175e8a41000000096d75c4410000000c30613aa10000000966f2eda100000009fb64f1e100000008517dd94100000007c38c1b6100000006a795ddc1000000046fbf7f210000000353cc9c41000000046fb617a100000003b26aeb8100000002c5cdac91000000011bed8c010000000619b1944100000004fdbf9441000000058baec1e1000000046fbe6f4100000003e1ccb1610000000353cd39c100000001a9eda121000000011bf184410000000237da352100000001a9e2a4a1000000011bea3141000000000000000,0x240000480001200000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,7],⟨[0,1],[]⟩⟩,[(1837,.height 5),(5704,.height 7),(35433,.vote 1 2),(15972,.vote 3 4),(17391,.vote 5 6),(21836,.vote 6 7),(114,.both 3 4),(53,.successor 4),(1662,.both 6 7)],0x1000000082d901c0100000007560d8ba1000000075d0af4610000000694d00d01000000074f0ce26100000005a612f06100000005ad10592100000004da54edc100000004a74b798100000003fd1637c100000002ecd5e7810000000242a3e641000000028d35644100000001ed85874100000001a97201f100000000ee4664c100000002649347a100000001985e8d2100000001655518e10000000132430981000000009925eba10000000066171cc1000000009924c541000000006614d001000000000000000,0x190406210000012020080000000003200c00c00000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,13,9],⟨[0,1],[]⟩⟩,[(6417,.height 7),(21923,.vote 1 2),(47282,.vote 2 3),(13244,.vote 3 4),(4633,.vote 6 7),(84,.both 1 2),(90,.successor 4),(2461,.both 5 6),(3865,.nested 6 7)],0x10000000655bf215100000005a0bc1291000000049750a0a10000000436011411000000060adeb2910000000463b0be1100000003fdf684b1000000039ca83e61000000035027a67100000002da1010310000000206647f5100000001b607bea10000000247fadf9100000001e6af25c1000000016d0ee5e1000000009206d0010000000379c857e10000000264a133610000000247ee2e3100000001e69c1bb1000000016cff08310000000091fa1ea10000000123f9591100000000dafab7910000000092051b21000000000000000,0x1c0480000000080000c000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,11],⟨[0,1],[]⟩⟩,[(631,.height 5),(2634,.height 7),(15721,.vote 1 2),(36936,.vote 2 3),(24406,.vote 3 4),(10121,.vote 5 6),(8964,.vote 6 7),(588,.both 6 7)],0x10000000405edbd0100000003a8842a01000000034b1a970100000002edb10401000000034b1a9701000000029047710100000002904771010000000232ddde010000000216ebfb0100000001d2fb3781000000015c18d501000000011335ea81000000011d2a15c100000000d1cfb08100000000bfc21b8100000000778bc78100000000b2185301000000009074a3c1000000006c57e10100000000241e5b81000000003628bf0100000000241b2a01000000000000000,0xe98100e9803800c018008603000c00000000d3010032000800001dac06003b4e8089fffcf3007ce82201e6034c0000,22⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,95,47],⟨[0],[1]⟩⟩,[(43743,.vote 1 2),(8988,.vote 5 6),(22466,.vote 7 8),(12401,.late 1 8),(12401,.late 1 9)],0x10000001cb68057510000001873abbe91000000172b51cb51000000172b51cb510000001454c17b010000001a1b57ab410000001490291f410000001490291f4100000011ca91d94100000011ca91d9410000000f67fca50100000010a18ba4010000000ddbf45e010000000ddbf45e010000000b165d180100000009b39175010000000850c5d201000000042862e90100000002c5974601000000058b2e8c01000000042862e90100000002c5974601000000000000000,0x8080000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,55],⟨[0],[1]⟩⟩,[(45081,.vote 1 2),(9513,.vote 5 6),(21636,.vote 7 8),(11885,.late 1 8),(11885,.late 1 9)],0x10000001ba5b819c10000001790471401000000165596bdc1000000165596bdc1000000139b0d7101000000192bd4f8c100000013dbb39cc100000013dbb39cc10000001133a2eec10000001133a2eec10000000ef751df010000000ff06414010000000d485366010000000d485366010000000aa042b801000000094c3a610100000007f8320a0100000003fc19050100000002a810ae010000000550215c0100000003fc19050100000002a810ae01000000000000000,0x40400000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,63],⟨[0],[1]⟩⟩,[(42962,.vote 1 2),(12271,.vote 5 6),(21025,.vote 7 8),(11871,.late 1 8),(11871,.late 1 9)],0x10000001c033ef8c100000017ef09358100000016b4b7c4c100000016b4b7c4c100000013f436a301000000199b153241000000144c8dfe41000000144c8dfe4100000011a54a644100000011a54a64410000000f91430d010000000feb959c010000000d445202010000000d445202010000000a9d0e680100000009496c9b0100000007f5cace0100000003fae5670100000002a7439a0100000003fae5670100000002a7439a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,95],⟨[0],[1]⟩⟩,[(56516,.vote 5 6),(113,.wait 5 6 5),(33744,.late 1 8),(9627,.late 1 9)],0x10000002db9ebd0e10000002b1f4063c100000028e1111fe100000028e1111fe100000024088410c100000028e44cc2e1000000240b7211e1000000240b7211e10000001f32e502c10000001f32e502c10000001a5d45f4c10000001a56336b010000001580945d010000001580945d0100000010aaf54f010000000bedc981410000000bd891e40100000002350195810000000226dc82010000000798fdf381000000078ad8e00100000000071289c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,127],⟨[0],[1]⟩⟩,[(50782,.vote 5 6),(18562,.vote 7 8),(15328,.late 1 8),(15328,.late 1 9)],0x10000002242c08001000000206b8758010000001ed5ad40010000001ed5ad40010000001b689a00010000001ed5ad40010000001b689a00010000001b689a000100000017fb86c00100000017fb86c001000000148e738001000000148e738001000000112160400100000011216040010000000db44d00010000000bfdc360010000000a4739c00100000005239ce001000000036d134001000000036d134001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,223],⟨[0],[1]⟩⟩,[(56051,.vote 5 6),(149,.wait 5 6 5),(43800,.late 1 9)],0x100000030e2a0f1610000002e415d60610000002bfd8029610000002bfd8029610000002718c5bec10000002c01c37861000000271ca2b061000000271ca2b0610000002237e845c10000002237e845c10000001d570accc10000001d4db77401000000186cd9fb01000000186cd9fb01000000138bfc82010000000ec6b2b5e10000000eaf62580100000009dce8418100000009ca41900100000000095358c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,95,255],⟨[0],[1]⟩⟩,[(27085,.vote 5 6),(7720,.successor 0),(7720,.wait 5 6 5),(57475,.late 1 9)],0x10000003ab4c929010000003a465e0ee100000034b6d92c010000003670971c010000003018ef5e01000000374d76140100000030e1169b0100000030e1169b010000002a896edd010000002a896edd0100000024f9ee5c010000002316c0f6010000001d874075010000001d8740750100000017f7bff4010000001c0d76a38100000013451e6b0100000015284bd1010000000cd8bef201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,127],⟨[0],[1]⟩⟩,[(36697,.vote 1 2),(49688,.vote 4 5),(13616,.late 1 8)],0x10000000f3791a0010000000ce0b74e010000000c2c7480010000000c2c7480010000000aa6e5f0010000000db20310010000000aa6e5f0010000000aa6e5f0010000000921576001000000079bc8d00100000006163a4001000000079bc8d00100000006163a400100000006163a40010000000490abb0010000000490abb001000000030b1d2001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,39],⟨[0],[1]⟩⟩,[(5152,.vote 4 5),(17245,.gap 3 5),(17245,.nested 4 5),(17245,.successor 5),(4311,.late 1 4),(38801,.late 1 7)],0x10000001ce8ac24c10000001cbab4c1c10000001a7ff348c10000001a7ff348c10000001a7ff607e10000001345c8b4c100000010dd0fd8c100000010dd0fd8c100000010dd11ad81000000100f7b1001000000073a2a940100000015ae853a410000000c0ba0dfe10000000c0b9c4c0100000004d171b8010000000c0ba0dfe100000004d175618100000004d171b801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,47],⟨[0],[1]⟩⟩,[(6763,.vote 4 5),(28688,.nested 4 5),(14344,.successor 5),(50204,.late 1 7)],0x100000028e0d2240100000025dd1e758100000023447910010000002344791001000000200fb3e00100000024dedba8010000001f428294010000001f428294010000001c0dbd64010000001007d9f0010000000c05e374010000001ab7c090010000001409d06c010000000c05e374010000000803ecf8010000000803ecf801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,55],⟨[0],[1]⟩⟩,[(36814,.vote 4 5),(21062,.gap 3 5),(42124,.late 1 7)],0x10000001c3f1058010000001c1226a18100000019e479a60100000019e479a601000000165c979b0100000012d4b59001000000107a1ede01000000107a1ede010000000e1f882c0100000012d4b59001000000096a5ac8010000001852bfda010000000e1f882c0100000011a76a3701000000096a5ac80100000004b52d6401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,63],⟨[0],[1]⟩⟩,[(9354,.height 0),(55824,.vote 4 5),(34821,.late 1 7)],0x10000001f21e4f8010000001f21e3c7210000001b3da859010000001b3da8590100000017596bba010000001b3da8590100000017596bba0100000017596bba0100000013752f1b010000000f90f27c010000000bacb5dd010000000f90f27c010000000bacb5dd010000000bacb5dd0100000007c8793e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,9],⟨[0],[1]⟩⟩,[(12555,.vote 1 2),(62810,.vote 2 3),(5700,.vote 3 4),(14048,.late 1 6),(4886,.slope 4 5)],0x1000000095a0bfa0100000006f031a601000000063636ba01000000039e2b9c010000000312617a01000000031b1b5d01000000020c40fc01000000020c40fc01000000018076da010000000312617a01000000020c40fc0100000002baf2aa0100000001a35e660100000001a35e66010000000117944401000000000000000,0x3b0d088764c000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,11],⟨[0],[1]⟩⟩,[(15682,.vote 1 2),(68399,.vote 2 3),(15,.vote 3 4),(15890,.late 1 6),(15,.slope 4 5)],0x10000000c6d07430100000009b229584100000008dfcb970100000007192dc10100000005528feb010000000552fdc801000000038c5ff20100000005528feb01000000038bf2150100000005528feb01000000038c5ff20100000000014997010000000000dbba01000000000000000,0x68e91868e000,7⟩,
  ⟨⟨[0,0,1,1,7,13,1],⟨[0],[]⟩⟩,[(18361,.height 6),(22582,.vote 1 2),(7210,.vote 4 5),(26942,.vote 5 6),(6793,.both 1 2),(250,.successor 3),(6793,.both 4 5),(11069,.nested 5 6)],0x100000011003ebcc10000000ce62ff5f10000000bffd546010000000f5f8e42c10000000b210063710000000f102bc4f10000000a2c5e86310000000db4b5e201000000095bbc7d71000000068517db9100000004e3c91021000000073459a9d10000000413263e4100000001a1406801000000093050058100000005d126f6c100000008da8ca2c100000005b48e25b1000000082663c26100000004e3d6eba10000000809ce584100000004e3d516e10000000271f6d79100000001a148402100000003f699b7f100000001a14496a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,13,2],⟨[0],[1]⟩⟩,[(92,.vote 1 2),(48102,.vote 2 3),(23644,.vote 5 6),(102,.successor 3),(2778,.both 4 5),(9620,.wait 5 6 6),(13680,.late 1 7),(1981,.slope 4 5)],0x10000000a42a226910000000a2e1204c1000000096210534100000007261fe69100000006a805f2e10000000722591a910000000690c53be1000000059bd2dbb100000004fe2ae6a1000000046fda89a10000000353e4664100000003a295cc7100000002c5ee0c11000000011bf2c30100000005304d974100000004f245474100000003542da9e1000000033cecf2e100000002384bff2100000001a9fba221000000011bfee041000000011bfee041000000000000000,0x26000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,3],⟨[0],[1]⟩⟩,[(50536,.vote 2 3),(21245,.vote 5 6),(8215,.wait 5 6 6),(4346,.late 1 5),(13724,.late 1 7),(1934,.slope 4 5)],0x10000000dc1d7ec310000000cc7ae7da10000000bee802b0100000009b7dea8310000000887a89dc100000009b7dea83100000008956f3a4100000007b2e20631000000067a66cb21000000059d66dda100000004360a868100000004bd91f4310000000382548a51000000016751d841000000065138ca010000000451b31501000000045f79b18100000002f81a2e81000000021b1a4101000000016766d6010000000167583001000000000000000,0x8000000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,5],⟨[0],[1]⟩⟩,[(20739,.vote 1 2),(12004,.vote 4 5),(19407,.vote 5 6),(603,.both 1 2),(323,.successor 3),(8800,.both 4 5),(14338,.nested 5 6),(23785,.late 1 7)],0x10000001648fb05a100000011ff905f9100000010e07009e100000011f28d60e10000000eb6d9b88100000013c93335610000000e859f1da10000000fd62003610000000c91e659410000000872240e810000000655a51d010000000709e2d231000000054763cf81000000021c8fca0100000009804e38e10000000763c34281000000087228c061000000065597ee01000000032abc9581000000021c858901000000032adae9e1000000021c8cdc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,7],⟨[0],[1]⟩⟩,[(10994,.vote 1 2),(51505,.vote 2 3),(14452,.vote 5 6),(293,.successor 3),(295,.both 4 5),(7676,.both 5 6),(11107,.late 1 7),(3679,.slope 4 5)],0x1000000094aa4f2d10000000748fe2ab100000006be54c2d100000004c2d44c1100000004320492d10000000659bebbf100000003eef687f1000000037cab3d8100000002db187cd1000000039267e13100000002adcd0be100000002fea5fba1000000023b8d2c1100000000e49b3b810000000184310ee1000000009f9296a10000000156e3cc7100000000e49694e100000000e4a28161000000000000000,0x480800010080000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,9],⟨[0],[1]⟩⟩,[(45184,.vote 2 3),(1064,.vote 5 6),(9773,.gap 1 3),(9773,.nested 5 6),(12216,.late 1 5),(21989,.late 1 7)],0x100000014a839b4a10000000fdf6e0d410000000f32336b2100000011616a99210000000c77321b210000001702ffadc10000001043c3149100000012905634a10000000c7734da4100000007012f7b210000000701314fe10000000ba66f6b0100000006d383480100000002bb0150010000000f128deac1000000098e8b00a10000000ba674e94100000006d387dbe100000002bb04f9810000000647b9260100000002bb015001000000000000000,0x200000,6⟩,
  ⟨⟨[0,0,1,1,7,13,11],⟨[0],[1]⟩⟩,[(56168,.vote 2 3),(3012,.vote 5 6),(9867,.nested 2 3),(8517,.late 1 5),(11218,.late 1 6),(9867,.late 1 7),(1350,.slope 4 5)],0x100000012498452a100000010a5c83a010000000f647553010000000ca2b728810000000a6e17b38100000013a576b98100000010501637710000000cdd567b810000000a0d7627010000000604d8c9810000000604d1768100000007b814770100000005837c550100000002349822010000000a195d07010000000522ff67810000000234a6c8010000000234982201000000000000000,0x1800000,6⟩,
  ⟨⟨[0,0,1,1,7,13,13],⟨[0],[1]⟩⟩,[(2194,.vote 1 2),(49950,.vote 2 3),(5324,.vote 5 6),(2268,.both 1 2),(7321,.gap 1 3),(7321,.nested 5 6),(9151,.late 1 5),(16472,.late 1 7)],0x100000010b1b12c610000000be84bef410000000bac3059a10000000e52a6dfa10000000a18cd4a210000001299353c410000000c494a8d010000000f640316a10000000a18d0094100000006018d962100000006018f6ae1000000095cad86c1000000051d0fa101000000020b9fda01000000095cb30501000000051d1434e1000000020ba38381000000053fa98281000000020b9fda01000000000000000,0x18008000,6⟩,
  ⟨⟨[0,0,1,1,7,13,15],⟨[0],[1]⟩⟩,[(2300,.vote 1 2),(58675,.vote 2 3),(3460,.vote 5 6),(1453,.both 1 2),(7484,.gap 1 3),(3308,.late 1 5),(11660,.late 1 6),(7484,.late 1 7),(4176,.slope 4 5)],0x10000000dfd503dd100000009a1429311000000097ac3e3210000000bcd492721000000077269fe010000000e46fbce2100000008d19f1b210000000b01859151000000069c4b8a0100000004c314f60100000004c314f60100000007e052a521000000042e98440100000001ac3ce80100000002af55080100000001ac3ce80100000001ac3ce801000000000000000,0x8010000,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,1],⟨[0],[]⟩⟩,[(17421,.height 7),(23477,.vote 1 2),(1790,.vote 5 6),(33041,.vote 6 7),(6607,.both 1 2),(243,.successor 3),(243,.successor 4),(6607,.both 5 6),(10571,.nested 6 7)],0x1000000115f67b2410000000db5ef23810000000ce0ffa5f10000001050ee47010000000c4b1aec610000000f4f3db2c10000000aa983b1810000000d8bf3064100000009e58d73110000000a18c5059100000007f48bd111000000092fb2fc91000000061fcedef10000000497d814e1000000051a84e44100000003d3df6ef10000000187f5cc0100000009b79ab641000000069d8a41110000000a3117170100000006e3c173e1000000086b6b9cc1000000054da76781000000083016bc41000000054dac0f110000000580e3a1910000000420a553110000000497d19891000000024be860f10000000187ec7ce1000000024beddf310000000187f02661000000000000000,0x120000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,13,23,2],⟨[0],[1]⟩⟩,[(38467,.vote 6 7),(426,.successor 3),(426,.successor 4),(11588,.both 5 6),(18540,.nested 6 7),(30554,.late 1 8)],0x10000001a18b38a810000001af857fc6100000018eb6bf32100000016ae8b5c810000001508d8f281000000167dcae48100000014bfb5cd810000001333d070f10000001101b045c10000001101b527c10000000d6d1f00c10000000c4b8489410000000abdb14641000000080e44348100000008f37a570100000006b698a82100000002af7254010000000ee2d582610000000e2da2a3210000000ba2c8cc810000000b59a5a78100000008f35949c100000008f35e2bc100000006b6812ec1000000040713744100000002af5f8c810000000407296d4100000002af6e3281000000000000000,0x280000000,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,3],⟨[0],[1]⟩⟩,[(25691,.vote 6 7),(514,.successor 3),(514,.successor 4),(13994,.both 5 6),(22390,.nested 6 7),(36897,.late 1 8)],0x10000001f838411410000001f515cacb10000001e17bccb910000001b63e25e410000001966aad6410000001b290fc641000000190e6db9c1000000173051cad100000014897d666100000014897fd7610000001036ac59e10000000ed8db3b210000000cf8729ca100000009ba5a29410000000acf1dec81000000081b5ac0d1000000033e18e201000000111f5943910000000e0d53bf410000000db516a2c10000000acf32c0610000000acf353161000000081b6e24e100000004dd3467a1000000033e28654100000004dd3f6421000000033e2fb841000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,5],⟨[0],[1]⟩⟩,[(28375,.vote 6 7),(452,.both 1 2),(485,.successor 3),(485,.successor 4),(13204,.both 5 6),(21361,.nested 6 7),(294,.late 1 6),(35344,.late 1 8)],0x10000001fbdb3f0610000001d3d9f94410000001b8192cec10000001ce8ffb4a1000000187b82e2c10000001af2ed95a100000016deb6d10100000017d4d8a6d100000013cb5e838100000013cb622d010000000fa095dda10000000fa08267c10000000c80678b810000000960538e010000000a6b107f0100000007d051cca100000003201d1a010000000fa07a6c010000000d8b1d07c10000000c8064ce410000000a6b0735810000000a6b0adf0100000007d04d1ca100000006402b19c100000004b01eca810000000320195a0100000004b02f45410000000320245681000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,7],⟨[0],[1]⟩⟩,[(13537,.vote 5 6),(24637,.vote 6 7),(428,.successor 3),(428,.successor 4),(11643,.both 5 6),(18628,.nested 6 7),(30699,.late 1 8)],0x10000001a386765e10000001b0d1747410000001982ea376100000016ca1934e100000016eed580e100000016991e24e10000001551bda721000000134f8a7ed10000001299a5a811000000141cf67d110000000fc26149b10000000c5a7416f10000000acabd6df100000008180db5e100000008fe59f54100000006bec0d65100000002b2b54a010000000c240058e1000000097150a0d10000000acaa602a10000000817f80ba1000000040bf834f100000002b2a321e1000000040c0e2df100000002b2b1c7e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,9],⟨[0],[1]⟩⟩,[(37439,.vote 2 3),(7883,.vote 5 6),(12835,.vote 6 7),(1936,.both 1 2),(9977,.gap 1 3),(9977,.late 1 6),(9977,.late 1 7),(9977,.late 1 8)],0x1000000163c3bc48100000010f0174fe100000010bcbdfc0100000013d53032010000000ee87d7c0100000018792f67b100000011f2dba20100000014b23628810000000f012967010000000cad9a06010000000c78be87810000000dd8408e0100000008eb8dd80100000006b0aa6201000000059338a701000000059338a701000000023ae376010000000f77b5e10100000009a25c9d010000000cd889c58100000007ce1c1d0100000006b0aa62010000000727962c010000000358553101000000023ae37601000000023ae37601000000000000000,0x400000000000,7⟩,
  ⟨⟨[0,0,1,1,7,13,23,11],⟨[0],[1]⟩⟩,[(54605,.vote 2 3),(7544,.vote 5 6),(3824,.vote 6 7),(8507,.nested 2 3),(8507,.late 1 6),(8507,.late 1 7),(8507,.late 1 8)],0x100000013c2e66e2100000012590830e100000011440237810000000ee38a65010000000cb0dcfc0100000014071eb981000000110c6353410000000e468233010000000bbd79db010000000b15fde1010000000a7658bd0100000009182abe010000000731647c0100000005650b5d0100000004c0efa50100000004c0efa50100000001e6c642010000000aeef3fb8100000006a7b5e70100000005b452c60100000002da29630100000001e6c6420100000001e6c64201000000000000000,0x40000000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,13],⟨[0],[1]⟩⟩,[(10308,.vote 1 2),(33548,.vote 2 3),(8639,.vote 5 6),(13325,.vote 6 7),(1582,.both 1 2),(8150,.gap 1 3),(8150,.late 1 6),(8150,.late 1 7),(8150,.late 1 8)],0x100000013ed390d410000000e92ce3ba10000000e68e033c100000010f0449fc10000000cea65fd01000000162d69f0810000000ee85809c100000011173ae2d10000000c80b171010000000b180d39010000000a8e7ab7810000000b4f41b2c1000000074963100100000005770a4c01000000048dddea01000000048dddea0100000001d258c4010000000a7e609771000000066036ae0100000005770a4c0100000005d83766c100000002bb85260100000001d258c40100000001d258c401000000000000000,0x200001000000000,7⟩,
  ⟨⟨[0,0,1,1,7,13,23,15],⟨[0],[1]⟩⟩,[(12038,.vote 1 2),(37645,.vote 2 3),(8853,.vote 5 6),(12360,.vote 6 7),(1347,.both 1 2),(6939,.gap 1 3),(6939,.late 1 6),(6939,.late 1 7),(6939,.late 1 8)],0x10000001177c796a10000000ce8fd15110000000cc54a8ae10000000eec7ef0e10000000b7fa63801000000131ba9d2a10000000cdc1f44e10000000ead4298310000000acff4310100000009f298b601000000093d31808100000009a10ec0e1000000063436080100000004a728860100000003e0a1c50100000003e0a1c501000000018d0d8201000000056daf470100000004a72886010000000253944301000000018d0d8201000000018d0d8201000000000000000,0x800008000000000,7⟩,
  ⟨⟨[0,0,1,1,7,13,23,23],⟨[0],[1]⟩⟩,[(22807,.vote 1 2),(21832,.vote 2 3),(15713,.vote 5 6),(10980,.vote 6 7),(202,.successor 3),(5497,.both 5 6),(8634,.nested 6 7),(14334,.late 1 8)],0x10000000fe51b1b210000000d5d5625e10000000ca5596b210000000a626bda21000000096597bb210000000c771d7b21000000094e79c32100000008c28b397100000007c5b71a71000000098e05b76100000007a4d48fe10000000582c91ad10000000485f4fbd100000003d27163a1000000043f15bec1000000032f5276c10000000146281801000000051879636100000003d25c47e100000001462133a100000001e9266251000000014619e0a1000000000000000,0x800480000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,31],⟨[0],[1]⟩⟩,[(25265,.vote 1 2),(34542,.vote 2 3),(16618,.vote 5 6),(6219,.vote 6 7),(5785,.late 1 6),(5785,.late 1 7),(5785,.late 1 8)],0x100000012bfcb8f010000000fc47ecce10000000edebbed010000000c48b181010000000afdac4b010000000edebbed010000000afdac4b010000000a5829b001000000090d247a0100000009b2a7150100000007c21f440100000006771a0e01000000052c14d80100000003e10fa2010000000486923d01000000033b8d0701000000014b05360100000003e10fa201000000014b053601000000014b053601000000000000000,0x10180000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,13,23,45],⟨[0],[1]⟩⟩,[(30382,.vote 1 2),(44901,.vote 2 3),(7313,.late 1 7),(14041,.late 1 8),(3364,.slope 6 7)],0x100000013178af0010000000f6c5c54410000000e51a834010000000c706ed8010000000b3ef629010000001004d8e5010000000b3ef629010000000a0d7d7a0100000008dc04cb01000000095fd54cc1000000075411700100000007aa8c1c010000000679136d010000000506bebd0100000004c5e2bc0100000003946a0d010000000262f15e0100000004c5e2bc0100000003946a0d010000000262f15e01000000000000000,0x200000000,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,47],⟨[0],[1]⟩⟩,[(29849,.vote 1 2),(46417,.vote 2 3),(6855,.late 1 7),(13538,.late 1 8),(3342,.slope 6 7)],0x1000000123b87b2010000000eba9d40a10000000daca21c010000000cf26172010000000aaaeea7010000000f39d43d010000000aaaeea7010000000aaaeea70100000008637bdc0100000008ef30050100000006f975a30100000008637bdc01000000061c09110100000004c3952281000000048ed6f001000000036b21340100000002476b7801000000036b372d0100000002477a1e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,63],⟨[0],[1]⟩⟩,[(27584,.vote 1 2),(49250,.vote 2 3),(6159,.late 1 7),(13391,.late 1 8),(3616,.slope 6 7)],0x1000000117aa3d0010000000e1eccf0c10000000d1bfadc010000000d1a45b1f10000000adb9855a10000000f5c21fa010000000afd7906010000000afeaca40100000008ce248c010000000881eaff41000000069c024c0100000008d259350100000006a304bb010000000473b04101000000045ea8f4010000000346feb701000000022f547a01000000022f547a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,13,23,87],⟨[0],[1]⟩⟩,[(16433,.vote 5 6),(5241,.both 1 2),(937,.successor 3),(937,.successor 4),(25484,.both 5 6),(50969,.late 1 8)],0x10000002ad02d6421000000265b42a411000000247442f2c100000025d849c61100000020458d2381000000245734eab10000001e8edab2210000001f6a4079810000001a5dacaa410000001d518180810000001769a7cf81000000128e4901610000000e8e06d8c10000000b9a0f8e810000001a27ff58c1000000159f4c44610000000b6478360100000008dbb4c4c100000005e7c4cd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,95],⟨[0],[1]⟩⟩,[(17195,.vote 5 6),(4840,.both 1 2),(932,.successor 4),(25367,.both 5 6),(51666,.late 1 8)],0x10000002b466abfa1000000273419be61000000251cc021a1000000262c542de100000020bf4f8e61000000252bbcc6e10000001f8963cf610000002006d82d110000001b13d01e110000001db447a8210000001808c4be2100000012e680e4b10000000ee771f6b10000000bdc5fa3610000001e71c6a101000000160b2fe7b10000000b8c5a2c010000000616328d61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,23,127],⟨[0],[1]⟩⟩,[(61717,.vote 1 2),(352,.vote 5 6),(5002,.successor 0),(2501,.successor 3),(2501,.gap 5 6),(27927,.late 1 8)],0x100000019fc783a0100000017d757e10100000014ffd972a10000001608d8e2810000001310a5cd01000000172506a4010000001176237801000000116da872c10000000e9eb1e20100000010266352010000000bd83656810000000e7cc5cd010000000ba554370100000008cde2a1010000000d9a355001000000095cfe5f01000000063dfeea01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,31],⟨[0],[1]⟩⟩,[(7447,.vote 1 2),(64409,.vote 2 3),(4024,.gap 1 3),(5357,.nested 2 3),(9381,.late 1 6),(9381,.late 1 7)],0x10000000dade54a610000000a413f600100000009e24d9181000000094965480100000006b5b660010000000f65f489a10000000a953b3b8100000009a94691c100000006fd48a401000000053df67b01000000053df67b010000000517d34c0100000003252d7d010000000218c8fe010000000218c8fe01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,13,45],⟨[0],[1]⟩⟩,[(21932,.vote 4 5),(1614,.both 1 2),(866,.successor 3),(23572,.both 4 5),(2003,.late 1 5),(50013,.late 1 7)],0x100000026a514a16100000022bbddbfe10000002055941f41000000210e4947410000001af3bf26c1000000231bfa3f010000001ce53e86c10000001e0116b74100000017e6889e810000000ebead72410000000bb16ef9810000001a7026e8c1000000159a6568a10000000b2dc44e010000000927d48201000000061a8cd281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,47],⟨[0],[1]⟩⟩,[(22829,.vote 4 5),(885,.successor 3),(24094,.both 4 5),(1559,.late 1 5),(50633,.late 1 7)],0x100000026c750b5c100000023726a43c100000020d8c526c100000020d8c526c10000001b1ce41e2100000023382c4fb10000001d62ef5b810000001dc8446841000000180c5cb7410000000eda77f3610000000bc9e33bc10000001e22f5849100000015cf10b0f10000000b513e56010000000621356ac1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,13,63],⟨[0],[1]⟩⟩,[(4085,.height 0),(55611,.vote 4 5),(3386,.successor 0),(2709,.nested 2 3),(1355,.successor 3),(32855,.late 1 7)],0x10000001c50bbf6e10000001c50ab542100000018cb7ad58100000018cb68860100000015462bf88100000019bd86a3e10000001607dcee81000000154619a90100000011c0e0c5010000000e3bb687010000000ab66efd010000000eaff4d4010000000b03f79f010000000757fa6a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,1],⟨[0],[]⟩⟩,[(16875,.height 6),(38507,.vote 2 3),(27973,.vote 5 6),(229,.successor 3),(6243,.both 4 5),(10173,.nested 5 6)],0x10000000ed396ee210000000e34f5cca10000000ca17a2c610000000bb0e27e41000000097cd3a1510000000bad49dc3100000009884798710000000988479871000000077d86eb9100000005fe031bb1000000047e89c06100000003beb80411000000017f7dd4010000000815e0b42100000006a382dc610000000672aa184100000004fe5a2551000000066f1176310000000509ce1c710000000509ce1c7100000003becc5991000000023f4889b1000000017f8e1861000000017f7bc8e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,2],⟨[0],[1]⟩⟩,[(38738,.vote 2 3),(25029,.vote 5 6),(248,.successor 3),(6749,.both 4 5),(10996,.nested 5 6),(18241,.late 1 7)],0x10000000f423aa6a10000000ee04620c10000000da73a96210000000be66c05010000000a417655710000000bda9b0ab10000000a4dcbca3100000009b07f3c310000000818bf3951000000067a2a1f9100000004dba1e521000000040c68c461000000019e8fee010000000796be71c1000000072cfade210000000565c68b7100000005721c0031000000040c576651000000026dc24c91000000019e820921000000019e90af21000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,15,3],⟨[0],[1]⟩⟩,[(38263,.vote 2 3),(18301,.vote 5 6),(297,.successor 3),(8090,.both 4 5),(13182,.nested 5 6),(21867,.late 1 7)],0x1000000124ab8b5810000001118beada1000000105e082b410000000e43fbb9810000000c4b596c610000000e35db96e10000000c5a29a2a10000000b9d97b5a100000009b4c7746100000007c3d03ca100000005d2e2b94100000004da5f265100000001f0f5ae01000000089a317341000000067878626100000006874898a100000004da61416100000002e96a09a100000001f0f75d4100000001f0f00a41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,5],⟨[0],[1]⟩⟩,[(22800,.vote 1 2),(7186,.vote 2 3),(11378,.vote 4 5),(21867,.vote 5 6),(252,.successor 3),(6848,.both 4 5),(11159,.nested 5 6),(18510,.late 1 7)],0x1000000116cc85f010000000e290e09c10000000d3b3663010000000ddad7dd810000000b80a49e410000000f8e636bc10000000b79a83fc10000000c1949ba4100000009dbe85f010000000692a42fc100000004edf1c881000000041b97aa8100000001a4a0aa01000000074855358100000005c0724b41000000065917674100000004ee06610100000002771286c100000001a4b0748100000001a4a57801000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,15,7],⟨[0],[1]⟩⟩,[(16316,.vote 1 2),(42987,.vote 2 3),(15654,.vote 5 6),(128,.successor 3),(3495,.both 4 5),(7627,.nested 5 6),(12586,.late 1 7),(1207,.slope 4 5)],0x10000000bc7c4da6100000009933b16a100000008f0449e6100000007e53c16c100000006cbabc491000000091c95e3710000000653bba7710000000653bba77100000005348eeb11000000046f1d597100000003535cb7e100000002c561da31000000011bc19a01000000037866f691000000026f2aea1100000001a9b95871000000011bd983e1000000011bbfe161000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,15,9],⟨[0],[1]⟩⟩,[(37003,.vote 2 3),(10361,.vote 5 6),(9543,.nested 2 3),(9602,.nested 5 6),(11885,.late 1 5),(21546,.late 1 7),(59,.slope 4 5)],0x1000000160548d621000000142588c52100000012af3383010000001004a1f6810000000d5931068100000018ac74a2610000001400aa80c1000000115618f4410000000d54f335c100000008024f268100000008024b7d0100000006ac9a580100000002ab70f0010000000f54695a610000000bfe57b0c10000000953c6244100000006a858ddc100000002ab699d0100000002ab70f001000000000000000,0x80000,6⟩,
  ⟨⟨[0,0,1,1,7,15,11],⟨[0],[1]⟩⟩,[(48301,.vote 2 3),(1421,.vote 5 6),(7633,.nested 2 3),(10952,.nested 5 6),(7051,.late 1 5),(21323,.late 1 7),(3320,.slope 4 5)],0x100000011f8874a61000000105fae28810000000f1ea291810000000cfcae2a010000000a8d9316a100000012b724c4610000000f6343fef10000000c9b55828100000009bde1d6810000000608774d0100000006087ea00100000005cb955d0100000002516ef201000000095168100100000004de0c09810000000251604c0100000002516ef201000000000000000,0x400000,6⟩,
  ⟨⟨[0,0,1,1,7,15,13],⟨[0],[1]⟩⟩,[(49866,.vote 2 3),(9810,.vote 5 6),(6161,.gap 1 3),(8737,.nested 5 6),(5768,.late 1 5),(17082,.late 1 7),(2576,.slope 4 5)],0x10000000ec7184a410000000baf30ec010000000b30f31fc10000000c917c25c1000000092832bf010000000f502177810000000aea78d3a10000000cc7fdb321000000089b385a6100000005988576c10000000598874b8100000004a9b0b78100000001dd813601000000072f7a112100000003f175536100000001dd84df8100000001dd729001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,15,15],⟨[0],[1]⟩⟩,[(56986,.vote 2 3),(3290,.vote 5 6),(5402,.nested 2 3),(9408,.nested 5 6),(3748,.late 1 5),(17161,.late 1 7),(4006,.slope 4 5)],0x10000000db3ebf4410000000c85d77e210000000b97aae68100000009e13e928100000007d84f32810000000d469a1d410000000a8fcba181000000090d6a0e8100000006fa7e878100000004e24f588100000004e256ab81000000045525a68100000001bba1560100000002f5ffda0100000001bbaffc0100000001bbaffc01000000000000000,0x2000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,1],⟨[0],[]⟩⟩,[(16186,.height 7),(17760,.vote 2 3),(15569,.vote 5 6),(34073,.vote 6 7),(226,.successor 3),(226,.successor 4),(6139,.both 5 6),(9822,.nested 6 7)],0x1000000125aa7f46100000011d1625a61000000104f0470e10000000e230c8f610000000c17690be10000000dff7c8e610000000bf09d67e10000000bf09d67e100000009f51e56510000000aab27c6210000000888e2cda100000005b09fdf7100000004446fd0e100000004bde96441000000038e649ad1000000016c26a8010000000a87d3586100000009324328e100000007bc5e9b610000000666ce6be10000000798ce9a61000000064002c7e1000000064002c7e100000004fa970a5100000005b0a07a2100000004446ed5a100000002223f3b71000000016c2280e100000002224a37f1000000016c29d3e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,15,23,2],⟨[0],[1]⟩⟩,[(48119,.vote 5 6),(7957,.vote 6 7),(100,.gap 5 6),(20861,.nested 6 7),(22963,.late 1 8)],0x100000017e18e30c100000018403655e1000000167aff6b410000001505f956e10000001354cfc0810000001505f956e10000001354cfc081000000122a647d01000000102ea015c100000010317c81c10000000d0b4cd70100000009e240c04100000006beed818100000000869520010000000083b8b401000000007847040100000015e6d341e1000000145dbfd9410000001173b3b0810000001173b3b0810000000e89a787c10000000e8c83f3c10000000ba277cb0100000008b58f364100000005ce5f798100000000089544010000000005b8d801000000000000000,0x1800,4⟩,
  ⟨⟨[0,0,1,1,7,15,23,3],⟨[0],[1]⟩⟩,[(43837,.vote 5 6),(114,.gap 5 6),(26639,.nested 6 7),(29410,.late 1 8)],0x10000001e98df74410000001d9356d8c10000001ccc851cc10000001af02d72a100000018c48e5f810000001a9872f3a1000000186cd3e08100000016efc0f2010000001464dd234100000014bfda984100000010b7e3db010000000cacaa27c100000008a7f6608100000000aedda00100000000ab9aaa01000000009e8ed2010000001a03026bc1000000164a5317810000001641e00181000000128930ad410000001294e6b9410000000edc3765010000000b20451ac1000000076ad8bc810000000009c8e201000000000685ec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,15,23,5],⟨[0],[1]⟩⟩,[(26479,.vote 6 7),(509,.successor 3),(509,.successor 4),(13845,.both 5 6),(22152,.nested 6 7),(36506,.late 1 8)],0x100000020b18058a10000001e292c5f210000001c546fb7e10000001dc62345e10000001921cfd8e10000001be2a74ce1000000178d8ca2e100000018ca6faee10000001451c976f10000001451c976f1000000100aa7fc510000000cd55bd01100000009a00144210000000ab1cb12c1000000080553fe21000000033557ac0100000010f0c495e10000000de71cfee10000000d8fbcd4e10000000ab1c272f10000000ab1c272f100000008054cce5100000004d000a211000000033551ec2100000004d000a211000000033551ec21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,7],⟨[0],[1]⟩⟩,[(7192,.vote 5 6),(26781,.vote 6 7),(457,.successor 3),(457,.successor 4),(12434,.both 5 6),(19894,.nested 6 7),(32785,.late 1 8)],0x10000001e04af07410000001c2885fbb10000001a838f89110000001a838f891100000017c6ab3b410000001991a873c100000015f4bf1bc100000015f4bf1bc1000000130d5987e100000013db1fc0e10000000f9cbddb610000000b86784e2100000008a4da3841000000099ac25f81000000073410ab9100000002e1a102010000000cf73d15410000000a159eff610000000b363cbae10000000868ab5661000000045265c92100000002e1983441000000045270c5a100000002e19f8741000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,9],⟨[0],[1]⟩⟩,[(42191,.vote 2 3),(7410,.vote 5 6),(11522,.vote 6 7),(9719,.nested 2 3),(9719,.late 1 6),(9719,.late 1 7),(9719,.late 1 8)],0x1000000162be4dea1000000148e7860610000001351faa781000000109ad273010000000e6eb24901000000187f743fa1000000148f79f38100000011d851bf010000000e962180010000000c42921f010000000c1aa1830100000008b080a8010000000684607e01000000056e506901000000056e506901000000022c202a010000000f57a328a10000000c7db8f18100000009c690bd01000000079a7093010000000684607e010000000342303f01000000022c202a01000000022c202a01000000000000000,0x10000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,15,23,11],⟨[0],[1]⟩⟩,[(45582,.vote 2 3),(8569,.vote 5 6),(11488,.vote 6 7),(8590,.nested 2 3),(8590,.late 1 6),(8590,.late 1 7),(8590,.late 1 8)],0x10000001445eac64100000012d884b1c100000011c0cacc010000000f5a6333010000000d6edd1f0100000015e0b8ca410000001265d5c6010000000fff6e2d010000000d1e250f010000000b83570b010000000b095c3c8100000007ae18500100000005c2923c0100000004cccf320100000004cccf320100000001eb8614010000000b0a42f30100000006b855460100000005c2923c0100000002e1491e0100000001eb86140100000001eb861401000000000000000,0x40000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,13],⟨[0],[1]⟩⟩,[(40233,.vote 2 3),(18881,.vote 5 6),(12465,.vote 6 7),(7105,.gap 1 3),(7105,.late 1 6),(7105,.late 1 7),(7105,.late 1 8)],0x100000012a8fa7e810000000f652648e10000000f163ce9010000000fe1837c010000000be9229d0100000011ddb3eb810000000d7fafc3010000000f163ce9010000000b1ddc0a010000000a5295770100000009874ee401000000065a34980100000004c3a7720100000003f860df0100000003f860df0100000001968d260100000008bc085101000000058eee050100000004c3a772010000000261d3b90100000001968d260100000001968d2601000000000000000,0x100000000000,7⟩,
  ⟨⟨[0,0,1,1,7,15,23,15],⟨[0],[1]⟩⟩,[(40886,.vote 2 3),(19112,.vote 5 6),(12882,.vote 6 7),(6780,.nested 2 3),(6780,.late 1 6),(6780,.late 1 7),(6780,.late 1 8)],0x1000000122f74e00100000011274c5581000000104a835e010000000d429a8e010000000b5da90c010000001185b9f2810000000ec68ef6010000000ce19d74010000000a9baed80100000009d9b4a4010000000917ba7001000000060fd1a001000000048bdd380100000003c9e3040100000003c9e304010000000183f46801000000054dd76c01000000048bdd38010000000245ee9c010000000183f468010000000183f46801000000000000000,0x800000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,23],⟨[0],[1]⟩⟩,[(18449,.vote 1 2),(35788,.vote 2 3),(14111,.vote 5 6),(8732,.vote 6 7),(162,.successor 3),(4395,.both 5 6),(6903,.nested 6 7),(11460,.late 1 8)],0x10000000cb54ae2210000000aaf5bfea10000000a1c46be2100000008cb2226210000000783429a2100000009f7328e210000000770b882210000000770b882210000000636b9721100000007a397ebe1000000061c7108a1000000039dc37a31000000030e3f9a610000000365245141000000028bd09bd10000000104c0ee010000000412f4aae1000000030e2e3ea10000000104bdbe6100000001871a4ef10000000104b2c1e1000000000000000,0x120000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,31],⟨[0],[1]⟩⟩,[(62141,.vote 2 3),(16608,.vote 5 6),(5753,.vote 6 7),(5166,.late 1 6),(5166,.late 1 7),(5166,.late 1 8)],0x10000000f02cfc4010000000e14963a410000000d476906010000000b8c02480100000009d09b8a010000000b8c02480100000009d09b8a0100000009d09b8a01000000081534cc0100000008a901b60100000006ed9af801000000049e6750010000000376cd7c01000000040a9a660100000002e3009201000000012799d4010000000376cd7c01000000012799d401000000012799d401000000000000000,0x80000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,47],⟨[0],[1]⟩⟩,[(2239,.vote 1 2),(75144,.vote 2 3),(4136,.vote 5 6),(3342,.late 1 7),(11207,.late 1 8),(3932,.slope 6 7)],0x10000000bffb1c2810000000abff8342100000009ff5b5001000000085f1b410100000006bedb320100000008bf31a48100000006bedb320100000006bedb3201000000051e9b230100000005eebed401000000044e7ec501000000037e5b140100000002ae3eb60100000003408ec40100000002706b130100000001a04762010000000270551a0100000001a038bc01000000000000000,0xc000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,63],⟨[0],[1]⟩⟩,[(18513,.vote 1 2),(62589,.vote 2 3),(1797,.late 1 7),(12000,.late 1 8),(5101,.slope 6 7)],0x10000000c55f09e0100000009f7205e21000000094078200100000007f16a33010000000666adf401000000097c2672010000000666adf4010000000666adf40100000004dbf1b50100000004dbf1b5010000000351357601000000035135760100000001c679370100000003158724010000000250255b01000000018ac39201000000018ab4ec01000000000000000,0x60000000400000000000,6⟩,
  ⟨⟨[0,0,1,1,7,15,23,87],⟨[0],[1]⟩⟩,[(18941,.vote 5 6),(825,.successor 3),(825,.successor 4),(22457,.both 5 6),(6018,.late 1 6),(50932,.late 1 8)],0x10000002fbd17f1a10000002c3e06f4e10000002963acc4210000002963acc4210000002329ba3aa100000028e1db1fa1000000229c1b58a1000000229c1b58a10000001c9d2f53f10000001fe383e3e10000001956f4abe10000000f840841510000000c3dc4f6a10000001bc1c49551000000166aae97410000000b625a380100000009d2db2551000000068c97daa1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,95],⟨[0],[1]⟩⟩,[(20047,.vote 5 6),(22110,.wait 5 6 5),(5774,.late 1 6),(52068,.late 1 8)],0x1000000306ab164410000002cf195bb8100000029f3d1ee4100000029f3d1ee41000000237cf2784100000029f3d1ee41000000237cf27841000000237cf278410000001d4168d6810000002023d7864100000019e84de4810000000fdcfe42010000000c83e350010000001f9f0f866100000016eaf36aa10000000ba35ad80100000006b234b081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,23,127],⟨[0],[1]⟩⟩,[(56328,.vote 5 6),(4781,.successor 0),(3294,.gap 5 6),(35597,.late 1 8)],0x100000021740d76010000002118d4d0210000001da7359c010000001eb8c7ca010000001abe5793010000001eb8c7ca010000001abe5793010000001abe57930100000016c3e75c0100000017222556010000001327b51f010000000ecf06ee010000000b32d4b10100000011047aca010000000cabcc990100000007f4e06e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,15,31],⟨[0],[1]⟩⟩,[(13463,.vote 1 2),(65496,.vote 2 3),(4813,.nested 2 3),(8114,.late 1 6),(8114,.late 1 7)],0x10000000e5007a3610000000b260701410000000a719c94810000000833a6ae6100000006b06124010000000d9c4803610000000934297d8100000007dbe8d401000000060b9f680100000005459a0c010000000488b78e0100000002b86e220100000001d0496c0100000001d0496c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,15,47],⟨[0],[1]⟩⟩,[(79995,.vote 2 3),(6351,.vote 4 5),(109,.gap 4 5),(13546,.late 1 7)],0x10000000c1313eb010000000b42db9d410000000a8f860d0100000009bc3cb2010000000838aed40100000009bc3cb2010000000838aed4010000000838aed40100000006b520f6010000000604dc730100000004846cec01000000031395180100000003071bbc0100000000063cae01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,15,63],⟨[0],[1]⟩⟩,[(64190,.vote 2 3),(4832,.successor 0),(3865,.nested 2 3),(1933,.successor 3),(25181,.late 1 7)],0x10000001500776d61000000150078fce100000012675169810000000fe449ef010000000d47753b0100000011434c06e10000000e650e06010000000d509bc2810000000ab77a52810000000a9be21d010000000802b2070100000008714d750100000005a0de4e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,23,1],⟨[0],[]⟩⟩,[(18145,.height 6),(12671,.vote 1 2),(16413,.vote 3 4),(35240,.vote 5 6),(6553,.wait 3 4 3),(10977,.nested 5 6)],0x10000000f8d7467f10000000f33ca40a10000000d8cc1c7410000000d8cc1c7410000000bf297f2810000000bf29e978100000008be4aee0100000008be4aee01000000072421194100000009d77b9311000000064572df8100000004015dfbb1000000019a2800010000000857c067f1000000072421c741000000072421c74100000006570bf2810000000589fe978100000003efd2ee0100000003efd2ee010000000322bd194100000005d6179311000000031122df81000000019a232fc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,2],⟨[0],[1]⟩⟩,[(8809,.vote 3 4),(34691,.vote 5 6),(10378,.wait 3 4 3),(17384,.nested 5 6),(28736,.late 1 7)],0x100000015cf7498810000001752576ec100000015756b478100000013840f0f8100000012ebda37810000000f2b777b010000000dd8c00e010000000ce011f2010000000b4f2efe010000000f961636e100000009ee88ac010000000657e0b3e100000002899110010000000be74aa6c10000000b4f2707810000000a0a5e7f81000000063c0cde0100000004f7445601000000093e2b8ee100000004db668c010000000289891981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,3],⟨[0],[1]⟩⟩,[(3785,.vote 3 4),(25566,.vote 5 6),(12978,.wait 3 4 3),(21738,.nested 5 6),(35933,.late 1 7)],0x10000001b45c089410000001bc14be7a10000001aa3e4b7c10000001867435c8100000016dfd786c100000012f7fe27c1000000115077ea01000000101980fb010000000e243d0181000000137d7822210000000c6b4fcf0100000007eea295e1000000032c3e92010000000e2436f2810000000c8e1b530100000007cbbc34010000000635a094810000000b8edbb5210000000612d2ab01000000032c437f81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,5],⟨[0],[1]⟩⟩,[(4321,.vote 3 4),(25677,.vote 5 6),(4745,.both 1 2),(12549,.wait 3 4 3),(5094,.successor 4),(16945,.nested 5 6),(30670,.late 1 7)],0x100000016651da641000000138e63029100000012abc2928100000018726fe09100000014bf6d9fe10000000ff98033710000000c890275210000000f9a6e92a10000000c890f2a410000000fffcb2f5100000009bb38af8100000007ab749571000000031159ce010000000c893395810000000b0084a18100000006666128a100000004ddaea74100000008546aac510000000398851381000000031169dcc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,7],⟨[0],[1]⟩⟩,[(36273,.vote 1 2),(29246,.vote 3 4),(54,.wait 3 4 3),(16274,.nested 5 6),(18154,.late 1 7)],0x10000000f830fc5210000000e6c90d2810000000d7c5f1b810000000d7c5f1b810000000cd3ba80010000000d78fde501000000096d4d2d01000000096d4d2d0100000007dbdb6681000000056d4b9a81000000056327f7010000000072557d01000000006b9310010000000b5b37c80100000006ceebbe810000000492c44401000000048c01d7010000000003613681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,9],⟨[0],[1]⟩⟩,[(12714,.vote 1 2),(43630,.vote 2 3),(27750,.vote 3 4),(7266,.vote 5 6),(4321,.late 1 6),(4321,.late 1 7)],0x100000009a87efc01000000082c684f4100000007b9ff300100000006c2bf4a0100000005cb7f640100000006c2bf4a0100000004d43f7e0100000004d43f7e0100000003dcff980100000003615fa50100000002e5bfb2010000000172dfd90100000000f73fe60100000002e5bfb20100000001ee7fcc0100000001ee7fcc010000000172dfd90100000000f73fe601000000000000000,0x2000101000,6⟩,
  ⟨⟨[0,0,1,1,7,23,11],⟨[0],[1]⟩⟩,[(11700,.vote 1 2),(43437,.vote 2 3),(29859,.vote 3 4),(7694,.vote 5 6),(2203,.wait 5 6 6),(5107,.late 1 7)],0x100000005e6bd90210000000506206f0100000004c283fe21000000042a7db881000000039e4a6c21000000043650b1c10000000312171fc10000000306442681000000027a10da21000000022363a6a100000001e20a948100000000ff2a14a100000000b1fe094100000000fc1d040100000000bd15c301000000007e0e8201000000000000000,0x200000080000800000,9⟩,
  ⟨⟨[0,0,1,1,7,23,13,1],⟨[0],[]⟩⟩,[(20567,.height 7),(20013,.vote 5 6),(38300,.vote 6 7),(267,.both 1 2),(287,.successor 3),(287,.successor 4),(7800,.both 5 6),(12480,.nested 6 7)],0x100000014b3aa46b100000013d78d69f100000011f4cd1ee100000012135b62e10000000f5d44040100000012bbcc29f10000001005279f61000000104483d6610000000d8e7198010000000ca72204810000000ad854b901000000073af28781000000056c2f7d01000000073ae7874100000006067236010000000484cdf7c100000001cebdea010000000ba9f4b4b100000009d27681e100000009f104c5e100000008224c5c010000000a99758cf100000008ca2ff76100000009098c2e61000000073ad8e5010000000653895181000000056c1afb0100000002b617be8100000001ceb3a901000000039d71336100000002b617be8100000001ceb3a901000000000000000,0x2400000000,4⟩,
  ⟨⟨[0,0,1,1,7,23,13,2],⟨[0],[1]⟩⟩,[(18685,.vote 5 6),(40212,.vote 6 7),(324,.successor 3),(7317,.nested 5 7),(8823,.both 6 7),(24639,.late 1 8)],0x100000016d1dfbbb100000015f5d283b100000014720287e100000013e43b81010000001160ec8b7100000014982a38f1000000124190454100000011d8e49dc10000000f559210810000000e4fd68f010000000c44787c61000000082daa96210000000622455421000000084e39d36100000006d09d7ed1000000051c786491000000020b6c71610000000bbcb44cd10000000b3e9a89b100000009333ac5f10000000a13de7fc1000000082d9683b10000000727db0231000000062233284100000003111b7ab1000000020b6c71610000000311076841000000020b5a4581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,3],⟨[0],[1]⟩⟩,[(19928,.vote 5 6),(36221,.vote 6 7),(399,.successor 3),(10863,.both 6 7),(11262,.late 1 6),(21327,.late 1 8)],0x10000001cb9d212110000001ab979a8d1000000192c4a8fe100000018fe9acd810000001565a75ab100000019fc5b6f11000000167a3cb641000000167a3cb64100000012e1461c41000000119f0425810000000f1a9fbfe10000000a11bdbb21000000078d5307210000000abad5e661000000086417cd91000000064b12a3f100000002847102610000000dd84e05310000000b53e351310000000c6878acc10000000a11ba93f100000008cf789d31000000078d4cb8c100000003c6a33531000000028471026100000003c6a00e0100000002846ab401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,5],⟨[0],[1]⟩⟩,[(19107,.vote 5 6),(24597,.vote 6 7),(8224,.both 1 2),(10683,.nested 6 7),(13353,.late 1 6),(24036,.late 1 8)],0x100000021ea5bec610000001c7e6368610000001b8bfbb3410000001fd1f783c1000000195eadf0810000001eee45d821000000188fe59f010000001cd5e16f81000000166297dc4100000014e48f914100000011e8797d010000000bf052d2c100000008f43cbe810000000e8815054100000009f2e1f401000000077629770100000002fc1096010000001263ace0c10000000d6e6b988100000010e59f17810000000bf05dcf410000000a7255844100000008f447bb01000000047a295bc100000002fc1b928100000007f14c6001000000047a18e10100000002fc109601000000000000000,0x24000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,23,13,7],⟨[0],[1]⟩⟩,[(34330,.vote 5 6),(27231,.vote 6 7),(350,.successor 3),(9522,.both 6 7),(9872,.late 1 6),(18695,.late 1 8)],0x100000019244c6701000000175928a16100000015e8f9f80100000015e8f9f80100000012c1ad83a100000016bd4fe291000000138c016a4100000013b40d5f81000000108cc1e4810000000f72551a010000000d3d6a744100000008d3a446c1000000069ebb93c10000000967de1141000000075b024ce100000005844350110000000234ee134100000009edf536a100000008d380a12100000007b913d6a1000000069ea03a81000000034f5116a10000000234df6d41000000034f5210010000000234e16001000000000000000,0x5300000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,9],⟨[0],[1]⟩⟩,[(32674,.vote 5 6),(22275,.vote 6 7),(10011,.nested 6 7),(12514,.late 1 6),(22526,.late 1 8)],0x10000001e35a710410000001c1b0a9c410000001a4b2670410000001a4b2670410000001660a5d0410000001d5ecdd7c1000000192cb28781000000192cb2878100000014fa973741000000127625304100000010c87be7010000000aa123f04100000008644546810000000b3048d6010000000952f1210100000006fe36ad8100000002cc1d320100000010c84a76c10000000dfc3dbf810000000dfc3dbf810000000b30310841000000086424510100000002cc0ae28100000005981d1801000000043215d20100000002cc0e8c01000000000000000,0x12000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,11],⟨[0],[1]⟩⟩,[(28860,.vote 5 6),(20599,.vote 6 7),(8629,.wait 5 6 6),(16246,.both 6 7),(992,.late 1 6),(24673,.late 1 8)],0x1000000163a7b1de100000014aff9d681000000135c330ae1000000135c330ae1000000107deaf7e100000015afa61bd100000012e7f3a20100000013164414c10000001020d3c8610000000d9fa2e4e10000000ce710104100000007e312bee1000000067388a001000000090d42f5c1000000072b112ba100000005604d06b1000000022685cdc10000000a4ddc6b010000000899ff784100000006737ea70100000002267d04810000000339c6ed010000000226849e01000000000000000,0x23000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,7,31,95,47,0,0,0,0] [0,0,1,1,7,23,13,11,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.all validated4)) (Vetted.join (Vetted.all validated5) (Vetted.join (Vetted.all validated6) (Vetted.all validated7)))) (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.all validated11) (Vetted.join (Vetted.all validated12) (Vetted.all validated13))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.all validated15)) (Vetted.join (Vetted.single Bulk.Sheets.Split11242.finish) (Vetted.join (Vetted.all validated16) (Vetted.all validated17)))) (Vetted.join (Vetted.join (Vetted.all validated18) (Vetted.join (Vetted.all validated19) (Vetted.all validated20))) (Vetted.join (Vetted.all validated21) (Vetted.join (Vetted.all validated22) (Vetted.all validated23)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated24) (Vetted.all validated25)) (Vetted.join (Vetted.all validated26) (Vetted.join (Vetted.all validated27) (Vetted.all validated28)))) (Vetted.join (Vetted.join (Vetted.all validated29) (Vetted.join (Vetted.all validated30) (Vetted.all validated31))) (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37))) (Vetted.join (Vetted.all validated38) (Vetted.join (Vetted.all validated39) (Vetted.all validated40)))) (Vetted.join (Vetted.join (Vetted.all validated41) (Vetted.join (Vetted.all validated42) (Vetted.all validated43))) (Vetted.join (Vetted.all validated44) (Vetted.join (Vetted.all validated45) (Vetted.all validated46)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H1_R1.H2 := by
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
