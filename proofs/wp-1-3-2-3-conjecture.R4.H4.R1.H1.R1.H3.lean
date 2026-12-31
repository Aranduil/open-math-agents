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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,23,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,23,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,7,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,31],true⟩ [⟨[],[0]⟩],.reserve]],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,23,13,11,0,0,0,0,0] [0,0,1,1,7,31,31,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,23,13],⟨[],[0]⟩⟩,[(11367,.height 6),(11367,.height 7),(67559,.vote 2 3),(142,.vote 4 5),(9563,.vote 6 7)],0x100000015a4ccd301000000131a600901000000108ff33f010000000e058675010000000e058675010000000b7b19ab0100000011c8f986010000000cb41ff2010000000cb41ff2010000000a29b3280100000008e47cc301000000079f465e0100000003cfa32f01000000028a6cca010000000514d9940100000003cfa32f01000000028a6cca01000000000000000,0x48800,5⟩,
  ⟨⟨[0,0,1,1,7,23,15],⟨[],[0]⟩⟩,[(5825,.height 6),(7298,.height 7),(49729,.vote 2 3),(20751,.vote 4 5),(16398,.vote 6 7)],0x10000000d5d3614010000000be5c25b010000000be5c25b010000000a6e4ea2010000000a6e4ea20100000008f6dae9010000000a6e4ea201000000077f673001000000077f6730010000000607f3770100000005614be40100000004907fbe01000000027264720100000001a1984c0100000001f3f6b901000000014d4f2601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,23],⟨[],[0]⟩⟩,[(17344,.height 6),(17344,.height 7),(15375,.vote 2 3),(11663,.vote 4 5),(22419,.vote 6 7),(15856,.wait 4 5 4)],0x10000001d34797801000000193a144d0100000019dd12d20100000016273194010000001627319401000000140c67e4010000001246cd70010000000e113a10010000000e113a10010000000bf670600100000013621b8d010000000ba14b800100000009b1074d0100000003e06e800100000009b1074d0100000003e06e800100000003e0642401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,31],⟨[],[0]⟩⟩,[(7671,.height 6),(7671,.height 7),(56111,.vote 2 3),(20459,.vote 4 5),(8088,.vote 6 7)],0x10000000f6e717a010000000db78150010000000db78150010000000c009126010000000c009126010000000a49a0fc010000000c009126010000000892b0d2010000000892b0d20100000006dbc0a80100000006004893010000000524d07e010000000292683f0100000001b6f02a0100000001b6f02a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,55],⟨[],[0]⟩⟩,[(43720,.height 7),(56243,.vote 4 5),(37,.wait 4 5 4)],0x10000002bf56b07610000002712ad9ac10000002713a32e610000002230e5c1c10000002230e5c1c10000001d4f1de8c10000001d4ccd1401000000186b053b01000000186b053b0100000013893d62010000000eae4e9be10000000ea884880100000009ca4f598100000009c5adb001000000000250d4c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,23,63],⟨[],[0]⟩⟩,[(41750,.height 7),(58250,.vote 4 5)],0x100000029fe4b32010000002553d110010000002553d1100100000020a956ee0100000020a956ee010000001bfedccc010000001bfedccc01000000175462aa01000000175462aa0100000012a9e8880100000012a9e888010000000dff6e66010000000dff6e66010000000954f44401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,31,0],⟨[],[0]⟩⟩,[(51473,.height 7),(48527,.nested 6 7)],0x1000000326acc03c10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d10100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,0],⟨[0],[]⟩⟩,[(51473,.height 6),(48527,.nested 5 6)],0x10000002b4f0ce9810000002b4f0ce98100000024334dcf4100000024334dcf410000001d178eb50100000024334dcf410000001d178eb5010000001d178eb50100000015fbcf9ac100000015fbcf9ac10000000ee010808100000000a8924c010000002f7439adc100000028acc3b98100000028acc3b98100000021e54dc54100000021e54dc5410000001b1dd7d10100000021e54dc5410000001b1dd7d1010000001b1dd7d101000000145661dcc1000000145661dcc10000000d8eebe881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,1],⟨[],[0]⟩⟩,[(51392,.height 7),(48608,.nested 6 7)],0x10000002f3f32bd110000002b3b5a30010000002884026001000000242158080100000024215808010000001d0755e00100000024215808010000001d0755e0010000001d0755e00100000015ed53b80100000015ed53b8010000000ed3519001000000009f4d400100000028be25300100000021f3c9a80100000021f3c9a8010000001b296e200100000021f3c9a8010000001b296e20010000001b296e2001000000145f129801000000145f1298010000000d94b71001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,2],⟨[],[0]⟩⟩,[(52770,.height 7),(47230,.nested 6 7)],0x10000002f51c0d3d100000028bf3eb6510000002c8a76c3010000002552e30681000000223ea6b2010000001e1b4f4a010000002206593e410000001e1b4f4a010000001b77addd0100000016e3bb8d8100000016e3bb8d810000000fac27d101000000013d005801000000279675630100000020fd61d2810000001a644e42010000001a644e420100000013cb3ab18100000013cb3ab1810000000d32272101000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,3],⟨[],[0]⟩⟩,[(52679,.height 7),(47321,.nested 6 7)],0x10000002edb2c1ac100000028a73e611100000029cf66cd01000000253eb59ec10000002228f47f010000001e0915c30100000021f08b45e10000001e0915c3010000001b6427158100000016d375e74100000016d375e7410000000f9dd60b810000000132965401000000210da778c10000001a7152c7010000001a7152c70100000013d4fe154100000013d4fe15410000000d38a96381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5],⟨[],[0]⟩⟩,[(52611,.height 7),(47389,.nested 6 7)],0x10000002e4c27004100000028954f027100000027f9f494010000002218be1b01000000252fa1c1c10000001dfb776f0100000021e04021610000001b558fbb810000001dfb776f0100000016c74d1c4100000016c74d1c410000000f9322c981000000012ace24010000002119d043c10000001a7b0d03010000001a7b0d030100000013dc49c24100000013dc49c2410000000d3d868181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,7],⟨[],[0]⟩⟩,[(52459,.height 7),(47541,.nested 6 7)],0x10000002d85039bd10000002798b1976100000027d15df40100000021f480c30100000021f480c3010000001ddd0677010000002111cf50810000001b34f21f810000001b34f21f8100000016ac1f1a4100000016ac1f1a410000000f7b37bd8100000001196904010000001a90cb6b0100000013ec98904100000013ec9890410000000d4865b581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,9],⟨[],[0]⟩⟩,[(24689,.height 6),(24689,.height 7),(25933,.vote 6 7),(24689,.nested 3 4)],0x100000029635e8d010000002436f2bb61000000248f3e2fc10000001fbb1dd28100000018d538bb0100000014b1af468100000029bbaa0161000000227d7975810000001b97945e010000001612dd1801000000108e25d201000000108e25d2010000000584b74601000000166b288c6100000011ef53a3810000000b096e8c01000000084712e9010000000584b74601000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,31,11],⟨[],[0]⟩⟩,[(19394,.height 6),(27156,.height 7),(27156,.vote 6 7),(22844,.nested 3 4),(3450,.nested 6 7)],0x1000000275ae0b3810000002278c4a00100000022ca76ee810000001e3a0d298100000017cfe8fa8100000013dec6f74100000027879a494100000020e05414010000001a4d0bab010000001531ea6c810000000fe56b3d810000000fe56ee701000000054c77dc0100000010faec800100000007f2bec681000000054c7f2f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,13],⟨[],[0]⟩⟩,[(39507,.height 7),(26685,.vote 6 7),(16249,.gap 2 4),(17559,.nested 6 7)],0x1000000217459c1410000001df27d75c100000018f37842c1000000165a0d94c10000001a70a12a4100000012c342b46100000020bf9841a1000000178c4686810000001c293bf701000000139f901ac10000000f029aaa410000000eb7aab48100000004e7dfe8010000000d719c3f01000000075be056c100000004e7eae481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,15],⟨[],[0]⟩⟩,[(35181,.height 7),(8578,.vote 3 4),(24969,.vote 6 7),(15636,.nested 3 4),(15636,.nested 6 7)],0x10000001f047459010000001b4dd631810000001b85c1610100000018070e69010000001383673e010000001061e6ea810000001e5cb2ca81000000195691860100000014f831d00100000011797ed8010000000d1b1f22010000000d1b1f2201000000045e5fb601000000068d8f9101000000045e5fb601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23],⟨[],[0]⟩⟩,[(18529,.height 7),(57284,.vote 2 3),(15951,.vote 6 7),(8235,.nested 6 7)],0x10000001318e158410000001106c2e5410000000f0846b1010000000cf6283e010000000cf6283e010000000aeddaea610000000ef4a472410000000ad0678c410000000ad0678c4100000008be49194100000009341691c100000006e7116281000000024d07040100000003738507c1000000024d035a81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,31],⟨[],[0]⟩⟩,[(10248,.height 6),(10248,.height 7),(62423,.vote 2 3),(6832,.vote 6 7),(10248,.nested 3 4)],0x100000013c1a8be0100000012532980010000000f2cde5e010000000d2bc5d4010000000a4ec758010000000896fb740100000015c2c148010000000e50f86c010000000b73f9f001000000092994c00100000006df2f900100000006df2f9001000000024a653001000000024a653001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,23,13,11,0,0,0,0,0] [0,0,1,1,7,31,31,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,23,13,11,0,0,0,0,0] [0,0,1,1,7,31,31,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,23,13,11,0,0,0,0,0] [0,0,1,1,7,31,31,0,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,23,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,13,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,23,15,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]],.leaf ⟨[0,0,1,1,7,23,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,23,31,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,63,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]],.leaf ⟨[0,0,1,1,7,23,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,55,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,55,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,23,63,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]]],.split [.leaf ⟨[0,0,1,1,7,31,2],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,31,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,3,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,31,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,69],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,5,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,31,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,7,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,13],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,31,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,31,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,31,23,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,31,23,63,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,87],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,191],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,319],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,383],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,447],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,511],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,31,23,63,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,191],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]],.leaf ⟨[0,0,1,1,7,31,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve]],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,23,13,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,77],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,13,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,23,15,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,55],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,23,15,63,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,63,255],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,23,15,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,15,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,23,23],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,23,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,23,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,31,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,23,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,23,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,15],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,31,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,31],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,31,23,63,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,31],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,31,23,63,63,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,255],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,319],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,383],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,447],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,63,511],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,31,23,63,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,63,255],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,31,23,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,23,127],true⟩ [⟨[0],[1]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve]],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,23,13,11,0,0,0,0,0] [0,0,1,1,7,31,31,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,23,13,11],⟨[0,1],[]⟩⟩,[(631,.height 5),(2634,.height 7),(15721,.vote 1 2),(36936,.vote 2 3),(24406,.vote 3 4),(10121,.vote 5 6),(8964,.vote 6 7),(588,.both 6 7)],0x10000000405edbd0100000003a8842a01000000034b1a970100000002edb10401000000034b1a9701000000029047710100000002904771010000000232ddde010000000216ebfb0100000001d2fb3781000000015c18d501000000011335ea81000000011d2a15c100000000d1cfb08100000000bfc21b8100000000778bc78100000000b2185301000000009074a3c1000000006c57e10100000000241e5b81000000003628bf0100000000241b2a01000000000000000,0xe98100e9803800c018008603000c00000000d3010032000800001dac06003b4e8089fffcf3007ce82201e6034c0000,22⟩,
  ⟨⟨[0,0,1,1,7,23,13,13],⟨[0,1],[]⟩⟩,[(6644,.height 7),(28781,.vote 1 2),(14068,.vote 3 4),(25138,.vote 5 6),(24046,.vote 6 7),(17,.both 1 2),(18,.successor 4),(501,.both 5 6),(787,.nested 6 7)],0x100000007fab596c1000000073d252491000000074b0c9c51000000068916b9a1000000073e30783100000005c1dfa4f100000005d12f2d91000000050be2d5a100000004e2549f710000000446a02d61000000036514ab5100000002bc02bca100000001a848db510000000199684711000000018aa11a41000000014f23e60100000000949f95910000000076e530a10000000059347b61000000001dbaf0a1000000003b6ec3b1000000002c91d711000000001dbe9a21000000000000000,0x3a60200e0040000001a60080200800120001d30060060012000350000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,13,15],⟨[0,1],[2]⟩⟩,[(30705,.vote 1 2),(14941,.vote 5 6),(11579,.vote 6 7),(9959,.both 1 2),(6054,.wait 5 6 6),(10750,.both 6 7),(16013,.late 2 8)],0x10000000a9f70e4710000000a072d4d210000000d84c0c9410000000a4d03eac10000000c9485750100000009a29f34210000000d6de71f810000000a25eb15c10000000882e133c1000000081e531ac100000004ee9bc5c1000000040f2324c1000000071d6988410000000482a23e210000000361f81471000000015a5cd2c10000000569a63421000000040f3ca281000000015a697f4100000002079e7601000000015a69a401000000000000000,0x9000000000048000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,15],⟨[0,1,2],[]⟩⟩,[(199,.height 5),(5749,.height 7),(35034,.vote 1 2),(12628,.vote 3 4),(23298,.vote 5 6),(22906,.vote 6 7),(186,.both 6 7)],0x100000006883b2341000000068903658100000005ded6f18100000006883b23410000000533e23b410000000534aa7d81000000048a7e09810000000481ab7b8100000003df895341000000032d52938100000002899fe6c10000000200072221000000015b911d410000000155df9841000000013f198441000000002da4baa100000000223cc681000000000b6cde410000000011148f01000000000b630a01000000000000000,0x3a6008038100400000007ba600c0543e38001200150fc6980001000000002,15⟩,
  ⟨⟨[0,0,1,1,7,23,13,23],⟨[0,1],[]⟩⟩,[(645,.height 5),(3644,.height 7),(21440,.vote 1 2),(20989,.vote 2 3),(26410,.vote 3 4),(14908,.vote 5 6),(11323,.vote 6 7),(40,.wait 3 4 3),(601,.both 6 7)],0x1000000055efa902100000004e4607821000000046990f54100000003eebe5c2100000004648a87d100000003716951d10000000373f0647100000002f91c402100000002eb6cca810000000280b09d2100000001f0f9abe100000001863751e100000001c8cbbf5100000001606cff5100000000fa76c0a100000000b0a644a1000000008126da51000000006ebdcf4100000000375a00510000000024eac8a10000000024e83e01000000000000000,0x30e0e10414000000020e00e0000060e8c4e1831000841000010c1000002,9⟩,
  ⟨⟨[0,0,1,1,7,23,13,31],⟨[0,1],[2]⟩⟩,[(51432,.vote 1 2),(12948,.vote 5 6),(6906,.vote 6 7),(1043,.both 1 2),(4887,.both 5 6),(9104,.both 6 7),(13681,.late 2 8)],0x10000000ba79415d10000000a4032164100000009e54330e100000008f012d0610000000c0875ccb100000009c326265100000009a30ece51000000089072a7210000000772eeff110000000709080421000000044f8c15b1000000038483a361000000045c5b3b8100000003dfd1160100000002ee7874b1000000012c2fd0010000000384789421000000012c240361000000012c308d61000000000000000,0x1200004012000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,31],⟨[0,1,2],[3]⟩⟩,[(51490,.vote 1 2),(11482,.vote 5 6),(6528,.vote 6 7),(4595,.both 1 2),(4575,.both 5 6),(8523,.both 6 7),(12807,.late 3 8)],0x100000008d8aa0b010000000a21a8e361000000085ddb17210000000aa23b576100000008639e974100000009e3b387e100000008045aaf8100000006f910ae510000000695f16a810000000409006bf1000000034af2b00100000004f344bdf100000003a06af5b100000002be80c0d10000000118fa47e1000000034b0292e10000000118fe20410000000119065261000000000000000,0x120012000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,31],⟨[0,1,2,3],[]⟩⟩,[(2936,.height 5),(2936,.height 6),(2936,.height 7),(76890,.vote 1 2),(3660,.vote 5 6),(4306,.vote 6 7),(6337,.both 1 2)],0x100000008154011a10000000593fe680100000006c556fce1000000049809f5a1000000076d4041a100000004ebfe98010000000490b5740100000003e5110601000000029fff400100000001f7ff700100000004794119a1000000024bff580100000001a3ff880100000000a7ffd00100000001f7ff700100000000a7ffd00100000000a7ffd001000000000000000,0x9108040,7⟩,
  ⟨⟨[0,0,1,1,7,23,13,55],⟨[0,1],[2]⟩⟩,[(26419,.vote 1 2),(9257,.vote 2 3),(17869,.vote 3 4),(24356,.vote 5 6),(10576,.vote 6 7),(1649,.both 1 2),(207,.wait 3 4 3),(3078,.both 6 7),(6589,.late 2 8)],0x100000007cc0976110000000742b9bd0100000006dd16ab510000000620029f21000000061457050100000004fe91f7a10000000562f25f8100000004a5dfa4e100000004b4f7b8f100000003eebb9d0100000003323b06810000000268c3194100000001eaf7e2a1000000018c6e14e10000000133d2f9e100000000d5d89fc1000000011b9d772100000000bd11d9c1000000000000000,0x28000818000000000400001400000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,55],⟨[0,1,2],[3]⟩⟩,[(38174,.vote 1 2),(12062,.vote 3 4),(23624,.vote 5 6),(11770,.vote 6 7),(2116,.both 1 2),(257,.wait 3 4 3),(103,.successor 4),(3820,.both 6 7),(8075,.late 3 8)],0x10000000776eb63c100000008730d690100000007887a0381000000076cb053610000000617aa0381000000069dc371e100000005b325f7c100000005bb949bf100000004c9f3f20100000003e8d6994100000002f1b9c281000000025882e92100000001e3385ec1000000016f5948c1000000010389f181000000015ffdbd8100000000eaa5df81000000000000000,0x28000100000400000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,23,13,55],⟨[0,1,2,3],[]⟩⟩,[(3217,.height 6),(3217,.height 7),(78818,.vote 1 2),(2668,.vote 2 3),(6089,.vote 5 6),(5992,.vote 6 7)],0x100000005c0a0300100000005088c2a010000000678b4360100000005088c2a0100000005088c2a0100000004507824010000000427eb48010000000398641e0100000002e050180100000002283c120100000001cc320f010000000170280c0100000001141e090100000000b814060100000001141e090100000000b8140601000000000000000,0x10000300,7⟩,
  ⟨⟨[0,0,1,1,7,23,13,63],⟨[0,1],[2]⟩⟩,[(23874,.vote 1 2),(15762,.vote 2 3),(23754,.vote 3 4),(21348,.vote 5 6),(8511,.vote 6 7),(1760,.both 6 7),(4990,.late 2 8)],0x1000000066dc81e0100000005df04440100000004ba8bfd8100000004c17c900100000004ffd902c1000000042f05400100000003e9b83ac100000003a3f4dc010000000391738e0100000003117d8c010000000273ebda0100000001ec8eec0100000001850da6c10000000175585e010000000118ef240100000000c0396001000000006c1c2c01000000000000000,0x300040c000000400000020000040000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,63],⟨[0,1,2],[3]⟩⟩,[(40393,.vote 1 2),(14651,.vote 3 4),(23427,.vote 5 6),(11202,.vote 6 7),(2693,.both 6 7),(7634,.late 3 8)],0x1000000081b506681000000073bf35f21000000074691099100000007a5f829c100000006667e3a8100000005fc796fe10000000591bedd9100000005756e404100000004b1ac0e8100000003c09c144100000002f18670610000000253224f51000000023b1d951100000001adc09e1100000001260d602100000000a56bb021000000000000000,0x4000200000040100000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,63],⟨[0,1,2,3],[]⟩⟩,[(3486,.height 6),(3486,.height 7),(79736,.vote 1 2),(1880,.vote 2 3),(6598,.vote 5 6),(4814,.vote 6 7)],0x1000000063213da91000000056342d20100000007033c140100000005744b2c0100000005744b2c0100000004acd2b8010000000480e0b80100000003df66d401000000031de1d0010000000256695c0100000001f2ad2201000000018ef0e801000000012b34ae0100000000c778740100000000c7787401000000000000000,0x100020,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,77],⟨[0,1],[]⟩⟩,[(35756,.height 7),(44440,.vote 5 6),(612,.both 1 2),(657,.successor 3),(657,.successor 4),(17878,.both 5 6)],0x10000001e5b8a83010000001a8225a3410000001ac82f534100000016a39accc10000001c4a8a06910000001824abebe100000018b5e623a10000001491515f41000000127f0640a1000000106cbc95410000000a35dc30e100000008239209c1000000146bb79ce100000012596dbee10000000f2b32813100000007fdf988010000000849298e610000000636df6ce100000004249545c1000000000000000,0x5300000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,79],⟨[0,1],[]⟩⟩,[(35844,.height 7),(44917,.vote 5 6),(659,.successor 3),(659,.successor 4),(17922,.both 5 6)],0x10000001ea21445410000001ab36da2410000001ab36da24100000016b1ec56410000001c55d630f10000001854579421000000189fb77b61000000149e3b8dc1000000128ab059e1000000107704efc10000000a3c4ddaa10000000828ad2d4100000018546d0da1000000126505c4a10000000f34ba17910000000803029801000000063acc8ea100000004272be141000000000000000,0x5300000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,95],⟨[0,1],[]⟩⟩,[(27595,.height 7),(38131,.vote 5 6),(8497,.wait 3 4 3),(17791,.both 5 6),(7986,.successor 6)],0x100000019609f08c10000001661ecc1a10000001661ecc1a100000013359f66c100000014d307bd01000000122baf7cf1000000143f78c55100000011132e33210000001121d55d110000000eff66f22100000008983404f10000000675cb2b61000000102dea80410000000cf2fe9b410000000ad096077100000004620936010000000444d53661000000000000000,0x298000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,127],⟨[0,1],[]⟩⟩,[(28219,.height 7),(71781,.vote 5 6)],0x10000001c622b2901000000193ad10801000000193ad10801000000161376e701000000193ad10801000000161376e701000000161376e70100000012ec1cc60100000012ec1cc6010000000fc4c2a5010000000c9d68840100000009760e63010000000fc4c2a5010000000c9d68840100000009760e6301000000064eb44201000000000000000,0xc00000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,2],⟨[0,1],[]⟩⟩,[(8536,.height 7),(24941,.vote 3 4),(25295,.vote 5 6),(36352,.vote 6 7),(67,.successor 4),(1829,.both 5 6),(2980,.nested 6 7)],0x10000000a3e466c510000000934be595100000008df7c2d510000000834cf0c6100000007f5ecead10000000721ae335100000006f70d1d51000000061de9746100000005d84b7931000000050ea1366100000003c15f8f1100000002f0041621000000024d27791100000002150a18a1000000013deab8010000000369bb785100000002ff28c151000000029e2ed061000000022a03535100000001c533f061000000017f95f5310000000154e10e6100000000a694c31100000000742ea62100000000a2bf5111000000006c83c221000000000000000,0x190180300600e000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,15,3],⟨[0,1],[]⟩⟩,[(7950,.height 7),(24162,.vote 3 4),(25451,.vote 5 6),(39228,.vote 6 7),(44,.successor 4),(1204,.both 5 6),(1962,.nested 6 7)],0x1000000097fb26dc100000008aa476b410000000872254d4100000007bf1a4c010000000795b6070100000006c74f484100000006ab3e394100000005d99da10100000005abcc064100000004e45ac38100000003c6481ec100000002f9c68f8100000002092d964100000001e583d1010000000156a2d80100000001f919334100000001b93d8001000000016cc3e841000000012a63ad0100000000fc92124100000000e0723b81000000006db102c1000000004c80df81000000006b217e410000000047707c81000000000000000,0x7f9200c01803003000000000000000000000000000000,12⟩,
  ⟨⟨[0,0,1,1,7,23,15,5],⟨[0,1],[]⟩⟩,[(10045,.height 7),(42927,.vote 1 2),(6998,.vote 3 4),(16265,.vote 5 6),(13581,.vote 6 7),(140,.successor 3),(140,.successor 4),(3810,.both 5 6),(6095,.nested 6 7)],0x10000000ae4ee202100000009c98bbd210000000a4a06d8910000000944f9658100000009b9862d210000000782c1672100000007d9f1f5a1000000069efbb901000000062df84a21000000054bfce2c10000000387fa1a6100000002a5fe2fc100000002f1676f8100000002350df61100000000e2055401000000060dd23621000000054be16b810000000451dca5a10000000387e913010000000316e5a42100000002a5ece6c10000000152ecc86100000000e1f387c10000000153083fa100000000e205d741000000000000000,0x1a8000012000001a60000400,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,7],⟨[0,1],[]⟩⟩,[(6452,.height 7),(35853,.vote 1 2),(15175,.vote 3 4),(17661,.vote 5 6),(21104,.vote 6 7),(52,.successor 4),(1408,.both 5 6),(2294,.nested 6 7)],0x1000000076b218a0100000006b289ae0100000006b289ae01000000063297af8100000006b289ae01000000054159f601000000054159f601000000049d9d5e810000000467fc628100000003d0267e0100000002d3099181000000023547bd0100000001bec340010000000191cb470100000000edec34010000000203f0c581000000015ce2a881000000012741ac81000000010661e20100000000803b0f8100000000596f5501000000007d4c54010000000053833801000000000000000,0x1904062100000090100400000000006401801c00000100000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,9],⟨[0,1],[]⟩⟩,[(4005,.height 7),(16984,.vote 1 2),(40811,.vote 2 3),(24286,.vote 3 4),(5810,.vote 5 6),(4098,.vote 6 7),(56,.successor 4),(1536,.both 5 6),(2413,.nested 6 7)],0x100000004eb86aac10000000478f12bc1000000040c959ba10000000393c62dc10000000432195601000000032a69ac81000000032a69ac8100000002ab66dfc1000000022bec70c10000000222c0930100000001438002c1000000011159b981000000012faf200100000000e3cd3001000000005b185001000000026a9fc60100000001be086c8100000001be086c81000000016c91c7c1000000011177a301000000005b2919810000000088ab0801000000005b257001000000000000000,0xd3006b010100480000004800000069800d30020081200,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,11],⟨[0,1],[]⟩⟩,[(2978,.height 7),(16147,.vote 1 2),(35793,.vote 2 3),(23225,.vote 3 4),(9137,.vote 5 6),(12323,.vote 6 7),(6,.successor 4),(152,.both 5 6),(239,.nested 6 7)],0x100000003f305a541000000039dd21f41000000034613508100000002f36b134100000003497e8f01000000029f178301000000029bac44810000000248ac2341000000023c030dc100000001f13f28010000000191503ec100000001427d738100000000b34e238100000000aeb6b801000000009cba1201000000002c2f3b01000000002420e441000000001b10f2010000000009094f81000000000d899d810000000008fe5301000000000000000,0x4d30001b20058003a40e0ed0000a81fff0bfffbfffff7ffffbc3e00092499924920fffffbffdffffbffffffec0306a00fffffea0083400fffffd01ffffff401ffffffe4800047fff6907f0743ffc1dc00fbe0700000ffe3fffffffb0000490003fff03df8ffffffffd807fc3ffffffffb0000012492492007ffffeffffffffffe0100001ffbfcfffffffffe821d69800803fffeda6003fffffff58003fdda601fa0ffffffdb00003d900000ffc074003c01e9000007fc3ffffb000002555541ffff8befffffffb80079fffffe480000000,60⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,13],⟨[0,1],[2]⟩⟩,[(43341,.vote 1 2),(16578,.vote 5 6),(12043,.vote 6 7),(198,.successor 4),(5377,.both 5 6),(8445,.nested 6 7),(14019,.late 2 8)],0x10000000c4d25a8610000000abc0f6f6100000009e491d9410000000930a368610000000ce69ff7f10000000a9bf11c110000000a3d42097100000009583af0a10000000799dd33310000000779bedfe1000000046c67f19100000003bcdde72100000004273b1ac1000000031d61d001000000013ef26401000000054178797100000004fbea92a100000003bce7b3e1000000013ef91f2100000001de7bc4d1000000013ef575a1000000000000000,0x11800000000002000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,13],⟨[0,1,2],[3]⟩⟩,[(47428,.vote 1 2),(15083,.vote 5 6),(10951,.vote 6 7),(187,.successor 4),(5089,.both 5 6),(7993,.nested 6 7),(13269,.late 3 8)],0x10000000a29147661000000095d1e2b8100000008b2cd08610000000c35f5b9310000000a0aa9e61100000009b10ad8b100000008d841a6a10000000731d2a63100000007136815e1000000042fdcaa910000000389b3bd2100000003ee5197c100000002f2bda681000000012de5280100000004f97638b100000004b79f9aa10000000389b89de1000000012de96d2100000001c4d809d1000000012de5c3a1000000000000000,0x460000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,13],⟨[0,1,2,3],[]⟩⟩,[(3085,.height 5),(5553,.height 7),(80199,.vote 1 2),(5196,.vote 5 6),(3499,.vote 6 7),(2468,.nested 6 7)],0x1000000067b560a01000000058433700100000007ffb0fc0100000006116bc8010000000634b9de01000000052bf03901000000048d10d6010000000423269401000000029ecba2010000000211934a01000000024c6ac40100000001b950130100000000b0866e010000000372a0260100000002c219b8010000000211934a0100000000b0866e010000000108c9a50100000000b0866e01000000000000000,0xd80000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,15],⟨[0,1],[2]⟩⟩,[(41673,.vote 1 2),(17093,.vote 5 6),(12019,.vote 6 7),(206,.successor 4),(5602,.both 5 6),(8799,.nested 6 7),(14607,.late 2 8)],0x10000000cd1491c810000000b2f603f810000000a4ed8d8e100000009935c2c810000000d712d82810000000b0de32f210000000a2d5bc88100000009bc96490100000007eb8cab2100000007ca0f9ac1000000049bf511e100000003e509a7c10000000453c74781000000033ed2ae11000000014c562001000000053168d90100000003e50d3ac1000000014c5d67c100000001f27f55a1000000014c526b41000000000000000,0x118000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,15],⟨[0,1,2],[3]⟩⟩,[(48738,.vote 1 2),(14808,.vote 5 6),(10564,.vote 6 7),(182,.successor 4),(4965,.both 5 6),(7798,.nested 6 7),(12945,.late 3 8)],0x100000009e98988a100000009228e3341000000087c6287a10000000be99d13f100000009cbe063510000000904e50df100000008a0f0c1e10000000704d84db100000006e72f28610000000415a8ad91000000037390c92100000003d5bf6ac100000002e059c0a10000000126838201000000049a247ae10000000373a4a261000000012689c52100000001b9cc0e110000000126911821000000000000000,0x4600001000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,15],⟨[0,1,2,3],[]⟩⟩,[(5416,.height 7),(79878,.vote 1 2),(4730,.vote 5 6),(4561,.vote 6 7),(76,.successor 4),(2077,.both 5 6),(3262,.nested 6 7)],0x10000000425b86ea1000000038cf11aa1000000054f31d6d1000000041949e6d1000000041949e6d1000000039c3595e100000002efd5533100000002e366cb6100000001b58a72110000000171b5e421000000019ac35dc100000001341b99e1000000007b40bc0100000001ecd303e10000000171a49761000000007b346c2100000000b8cff591000000007b3bbf21000000000000000,0x8c102004004700,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,23],⟨[0,1],[2]⟩⟩,[(41232,.vote 1 2),(9942,.vote 3 4),(17855,.vote 5 6),(8503,.vote 6 7),(738,.wait 3 4 3),(3837,.both 5 6),(7149,.both 6 7),(10743,.late 2 8)],0x10000000b329ceba10000000a013bda6100000008b6f72f2100000008fa172381000000092de8f14100000007968da8e100000006f16b5341000000068f68f2010000000671f7db31000000058647690100000003aedaed7100000002c326de8100000002e08889b1000000024d42e8d100000000ebb787210000000338f5824100000002c320d3a10000000161901ba100000000ebb7d04100000000ebb13321000000000000000,0x6800c44420000014000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,23],⟨[0,1,2],[]⟩⟩,[(219,.height 5),(3144,.height 7),(22695,.vote 1 2),(23563,.vote 2 3),(26169,.vote 3 4),(13403,.vote 5 6),(10589,.vote 6 7),(14,.wait 3 4 3),(204,.both 6 7)],0x10000000401481d8100000003a0292c410000000340c62f01000000039f48dbc100000002dfa73dc100000002dfa73dc10000000280444081000000027bb251010000000220d9fb8100000001b987ab01000000015eb40281000000011b4c5ec100000000c2260f8100000000a9160b81000000002be528c1000000002597d9010000000012d08e41000000000c87eb81000000000c880201000000000000000,0x30e044e1041000000000320e4382390e0e2000000,10⟩,
  ⟨⟨[0,0,1,1,7,23,15,31],⟨[0,1],[2]⟩⟩,[(44081,.vote 1 2),(10248,.vote 3 4),(17711,.vote 5 6),(10232,.vote 6 7),(2958,.both 5 6),(5511,.both 6 7),(9259,.late 2 8)],0x10000000a04b9461100000008fbd2551100000007df2cead10000000804ba8221000000086d7f9ff100000006ea047311000000065bb1bdf100000005f2eca02100000005461a05e100000004ea05af210000000327db61210000000290fb54e100000002ba396a11000000020c2c522100000000eda3d16100000002211a3b0100000000b5b3b22100000000b5b2d6c1000000000000000,0x190003000000480001ac000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,31],⟨[0,1,2],[3]⟩⟩,[(49304,.vote 1 2),(9506,.vote 3 4),(15864,.vote 5 6),(8792,.vote 6 7),(2812,.both 5 6),(5239,.both 6 7),(8483,.late 3 8)],0x1000000082f0aa0f1000000072a406cb1000000074d45606100000007aca586d10000000649a3eef100000005c73ed4d10000000567deae6100000004c393c20100000004752b556100000002d2597e81000000024c0c41a10000000277d148a100000001db7be91100000000cfa82761000000020632df4100000000acbbf2e100000000acbaf981000000000000000,0x190008006b000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,31],⟨[0,1,2,3],[]⟩⟩,[(1623,.height 5),(1623,.height 6),(1623,.height 7),(82222,.vote 1 2),(7839,.vote 2 3),(1963,.vote 5 6),(3109,.vote 6 7)],0x100000003a0b024010000000315628501000000045a6cf8010000000343d1ba010000000343d1ba0100000002b8841b01000000028454bb010000000224963b81000000017379a80100000001169b3e0100000001450a730100000000e82c0901000000005cde6a0100000001169b3e01000000005cde6a01000000005cde6a01000000000000000,0x800000000f00,9⟩,
  ⟨⟨[0,0,1,1,7,23,15,55],⟨[0,1],[2]⟩⟩,[(22361,.vote 1 2),(23426,.vote 2 3),(26563,.vote 3 4),(14158,.vote 5 6),(9259,.vote 6 7),(4,.both 6 7),(4230,.late 2 8)],0x100000005ac1a2141000000053314af410000000438027d81000000044109cb41000000047907c9c100000003c80232010000000386fce5c1000000034efee741000000034ef8718100000002d5f74e01000000025ced8d8100000001e3e81b8100000001e3a2bf41000000016aba994100000000f1d49a8100000000005a0b4100000000003ee681000000000000000,0x4000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,15,55],⟨[0,1,2],[3]⟩⟩,[(24537,.vote 1 2),(23913,.vote 2 3),(26490,.vote 3 4),(13588,.vote 5 6),(6087,.vote 6 7),(85,.wait 3 4 3),(1263,.both 6 7),(4037,.late 3 8)],0x100000004c22d453100000003cd06798100000003dab8bc710000000405c265a10000000361ad9a8100000003239fc5a100000002f34433b100000002f977e2410000000281f98981000000020e7bc0e10000000195a9f921000000013b40533100000000f0c00f3100000000a40a966100000000746148f1000000004d94cc61000000000000000,0x4402000000000004010000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,55],⟨[0,1,2,3],[]⟩⟩,[(1493,.height 6),(1493,.height 7),(62976,.vote 1 2),(15779,.vote 2 3),(8868,.vote 3 4),(5880,.vote 5 6),(3512,.vote 6 7)],0x10000000300df0e0100000002ab70f0010000000300df0e01000000025602d201000000025602d201000000020094b401000000020094b40100000001ab2696010000000155b8780100000001004a5a0100000000aadc3c010000000080252d0100000000556e1e010000000080252d0100000000556e1e01000000000000000,0x2000000038000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,2],⟨[0,1],[]⟩⟩,[(13052,.height 8),(29579,.vote 5 6),(14835,.vote 6 7),(29925,.vote 7 8),(4714,.wait 6 7 6),(7896,.nested 7 8)],0x100000010f0ea4ac10000000f430494c10000000ed21090c10000000d951edec10000000edbc748010000000dbb1297010000000d4a1e93010000000c19d373c10000000be73928c10000000a5f472b01000000088b6dbcc100000006ea2e998100000005c324b801000000049c1d6001000000037516080100000002e19587e100000001270758010000000a06be3ac100000008ec5c30c100000007d1fa26c100000007f7eddf0100000006ea3267c100000006b7981cc100000005c329cb010000000482d408c10000000375189181000000024e0eb00100000001ba8b04010000000127075801000000012709e181000000000000000,0x60000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,3],⟨[0,1],[]⟩⟩,[(11757,.height 8),(33024,.vote 5 6),(17171,.vote 6 7),(26690,.vote 7 8),(4246,.wait 6 7 6),(7112,.nested 7 8)],0x10000000edce1dd410000000dbf617c410000000d59a490410000000c3c242f410000000d62647d010000000c5e5357010000000bf8966b010000000ae67b17410000000ab8e6e2410000000957d8bd0100000007b26c4841000000063a9408810000000530d4aa01000000042711ff01000000031d4f540100000002986bb3a10000000109c9fe0100000008098a8741000000070b323941000000072d616101000000063a6e2041000000060cd9eb410000000530b0c5010000000410294f41000000031d360e81000000021376b001000000018e9904010000000109bb58010000000109bf5e81000000000000000,0x60020000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,5],⟨[0,1],[]⟩⟩,[(13178,.height 8),(39754,.vote 1 2),(3674,.vote 5 6),(22691,.vote 7 8),(7972,.both 1 2),(4759,.wait 6 7 6),(7972,.nested 7 8)],0x10000000ad937db910000000a55098ad10000000efd9b25c10000000b114ebbb10000000c3eba055100000009099ea4510000000d0bfbaa51000000097d04f3f10000000951ac3f6100000007c7b262610000000776adf83100000005d167bc5100000005d172d40100000004a78f1001000000037dab4c0100000002e8ae52510000000129e3c40100000009c11a33c10000000669bfabb100000008646c9a51000000056a67c5f1000000053f0f1161000000044a07166100000003f902ac3100000002e8ae52510000000253c7880100000001bed5a6010000000129e3c4010000000129dae441000000000000000,0x18000000000000000000100000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,63,7],⟨[0,1],[]⟩⟩,[(8545,.height 8),(28605,.vote 1 2),(23980,.vote 5 6),(12649,.vote 6 7),(17967,.vote 7 8),(3086,.wait 6 7 6),(5169,.nested 7 8)],0x10000000aa86bb58100000009b3f2428100000009b3f2428100000008e47188410000000a9c4b578100000008b358718100000008b358718100000007ec1fd58100000007caff5c8100000006ca658b8100000005981b05010000000486f0f78100000003c5cba7010000000304a4054100000002437c638100000001e2e70ca100000000c12d2001000000051e8fe8410000000486d4c5810000000465b44c8100000003c5b10b8100000002f3fd1501000000024369978100000001824447010000000121b3354100000000c122238100000000c1255081000000000000000,0x600200000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,9],⟨[0,1],[]⟩⟩,[(8038,.height 8),(14356,.vote 1 2),(60532,.vote 2 3),(2773,.vote 6 7),(6535,.vote 7 8),(2903,.wait 6 7 6),(4863,.nested 7 8)],0x1000000091ad927610000000834e11561000000075aff1d210000000668f0f161000000089ab5cf2100000006a5ddf94100000006a5ddf94100000005a4e7e121000000059464e3f100000004ce0c7ca100000004bed98a9100000004037448f1000000038c75eb0100000002d6c3a2c10000000221115a8100000001c6357dd100000000b5acca0100000004d8cc6b61000000037cf83ae1000000037cf83ae100000002d6d887c1000000027bfca481000000022120c141000000016b6f8d01000000011093a9c100000000b5b7c68100000000b5b13441000000000000000,0x1883000c00000004000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,11],⟨[0,1],[]⟩⟩,[(5269,.height 8),(26144,.vote 1 2),(49740,.vote 2 3),(1272,.vote 5 6),(4305,.vote 6 7),(8974,.vote 7 8),(1606,.wait 6 7 6),(2690,.nested 7 8)],0x100000006592df7c100000005c26ea8c10000000552b01c8100000004bee7cc6100000006093ec10100000004dbc0230100000004b5451001000000043612a1c1000000042187b68100000003a94fde410000000367716cc100000002e83efe810000000283baec010000000207b0c581000000018ba69f0100000001361bfda10000000093925201000000025b1b93c100000001ff373b8100000001af80a6a1000000012d88088100000000c903f6010000000096c2f881000000006481fb010000000064841281000000000000000,0x6061118084081c0c0300001800000018080400010000000001c060441c04008380600600006000180000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,13],⟨[0,1],[]⟩⟩,[(6717,.height 8),(34989,.vote 1 2),(18899,.vote 5 6),(12854,.vote 6 7),(23247,.vote 7 8),(1231,.wait 6 7 6),(2062,.nested 7 8)],0x1000000087538a3a100000007b50bdca100000007b50bdca100000006f4df15a100000008ab60ad81000000072b071f810000000748866481000000067ce7b1210000000634b24ea100000005aaad918100000004b458c0a1000000040639524100000003b92dac01000000030d795f810000000261c5130100000001a473c681000000010a5c7a010000000214b8028100000001ce478c2100000001813ba98100000000e723e441000000009a183e010000000073922e81000000004d0c1f01000000004d0ba641000000000000000,0x790c104000100000100000701008040400600000020000003c23828600300300038000000038000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,15],⟨[0,1],[]⟩⟩,[(5807,.height 8),(33363,.vote 1 2),(17887,.vote 5 6),(13613,.vote 6 7),(28419,.vote 7 8),(343,.both 6 7),(568,.nested 7 8)],0x100000007a49ed6c100000006fe7b19c100000006fe7b19c10000000658575cc100000007b3b18b8100000006676a118100000006676a118100000005c60f043100000005b2339fc1000000051b2297810000000465ec25c100000003c549be2100000003ae0e17b1000000030daa85b1000000026dff99610000000155ea94c1000000012bc72a0100000000810ec731000000006c05ef810000000041f44021000000002ab899b10000000020389cb10000000016714561000000001511b561000000000000000,0x3e187045838000601c00003000038000000000f0c30c1c000380001c00001c021080200700084104000f863d08b838000003800000e000001e10c30c06180007861861800c060c000600000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,63,23],⟨[0,1],[]⟩⟩,[(3297,.height 8),(21075,.vote 1 2),(20667,.vote 2 3),(26327,.vote 3 4),(15083,.vote 5 6),(5805,.vote 6 7),(4536,.vote 7 8),(1207,.both 6 7),(2002,.nested 7 8)],0x100000004cf6930b10000000471153db1000000041037870100000003b46d57b1000000041037870100000003538fa10100000003538fa10100000002f7c571b10000000307b82a4100000002a5398081000000022e6cb94100000001c6da882100000001587580b1000000012afba83100000000e368086100000000b94d6631000000004a19ba0100000001ba446541000000017cd29881000000012b12ae4100000000e88d5a210000000071bb5731000000004f349461000000004a243161000000000000000,0x20400ea080e6220600c011000000000000010000010000000000022001844406004308880c0018040000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,31],⟨[0,1],[2]⟩⟩,[(4375,.vote 1 2),(37738,.vote 5 6),(18525,.vote 6 7),(12302,.vote 7 8),(4971,.wait 6 7 6),(8326,.nested 7 8),(13763,.late 2 9)],0x1000000103c499e210000000eb28665210000000ddef82f010000000d28c32c210000000f04f5f1d10000000dc7e34d010000000cf45516e10000000c4b7736a10000000b9efff3210000000aefea3781000000088b798121000000074a9ac741000000059c60670100000004dc633b8100000003a54b57010000000309ca029100000001371b8e0100000006137bff8100000003a5481d4100000001d29e58810000000137143b0100000001371fa741000000000000000,0x40400000000000000400000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,31],⟨[0,1,2],[3]⟩⟩,[(15124,.vote 1 2),(33355,.vote 5 6),(16424,.vote 6 7),(10957,.vote 7 8),(4434,.wait 6 7 6),(7428,.nested 7 8),(12278,.late 3 9)],0x10000000d1c9400c10000000c5fd95a810000000bbd4d3ec10000000e4d14e3c10000000c4b4206010000000b8e875fc10000000af7e179c10000000a5e067cc100000009c1d59501000000079f78f8c10000000681397f81000000050173c201000000045629a90100000003409d6a0100000002b5caa461000000011584ec01000000056bc1e5010000000340aabb8100000001a05d5b0100000001159392010000000115839781000000000000000,0x101000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,31],⟨[0,1,2,3],[]⟩⟩,[(4524,.height 8),(70755,.vote 1 2),(10744,.vote 5 6),(5548,.vote 6 7),(3967,.vote 7 8),(62,.successor 5),(1674,.both 6 7),(2727,.nested 7 8)],0x100000004d56ec2410000000453fffe41000000058dbadb41000000048add5341000000048add5341000000040cf3b96100000003d4575441000000039d472e8100000002cded98410000000268d08bc100000001d78312a1000000019b406fe1000000013467fcc1000000010110d1d10000000066d33e010000000201fa3681000000013456d1c1000000009a3054e10000000066c180c10000000066d3d041000000000000000,0x1100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,55],⟨[0,1],[2]⟩⟩,[(29359,.vote 1 2),(24130,.vote 2 3),(28132,.vote 3 4),(6273,.vote 5 6),(2443,.vote 7 8),(1832,.both 6 7),(2932,.nested 7 8),(4899,.late 2 9)],0x1000000062f0b344100000005a2e1db41000000047c429581000000048a8f294100000004c7906fa100000003fa8b97c100000003af3dbda100000003723c77410000000373173d8100000002e238e5c100000002cc3682010000000232c8f30100000001e85ddd8100000001909e7c810000000151b1fb0100000001195b51c100000000708d7a01000000017a8e1401000000011967420100000000709707010000000070886101000000000000000,0x2004402000000000102000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,55],⟨[0,1,2],[3]⟩⟩,[(38765,.vote 1 2),(17178,.vote 2 3),(24285,.vote 3 4),(6364,.vote 5 6),(2812,.vote 7 8),(2009,.both 6 7),(3215,.nested 7 8),(5371,.late 3 9)],0x1000000062de8969100000004eae64e0100000004fa93d491000000053d758121000000045caff241000000040a20bf2100000003c73f129100000003c82ebae100000003295b304100000003113252d10000000268fc1d31000000021756789100000001b726729100000001722ec52100000001347730c1000000007b5e0801000000019f183ad10000000134910931000000007b72b521000000007b67b8a1000000000000000,0x4100c004044080000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,55],⟨[0,1,2,3],[]⟩⟩,[(1319,.height 6),(2374,.height 8),(84263,.vote 1 2),(8016,.vote 2 3),(335,.vote 6 7),(2639,.vote 7 8),(1055,.nested 7 8)],0x10000000309553141000000029facda4100000003693431110000000295e383110000000295e38311000000022c3b2c11000000024a95294100000001d5f39e0100000001f8ee63e10000000187ba49a10000000162b3d541000000011ec8234100000000e268348100000000bcaf3901000000004b794a0100000001168285e100000000cb0b10a1000000004b75a081000000004b794a01000000000000000,0x800000000000001e00,10⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,63],⟨[0,1],[2]⟩⟩,[(18596,.vote 1 2),(20477,.vote 2 3),(25962,.vote 3 4),(17693,.vote 5 6),(7564,.vote 6 7),(4914,.vote 7 8),(727,.both 6 7),(1164,.nested 7 8),(2902,.late 2 9)],0x1000000044d3bd93100000003fa34f731000000034c6fa301000000035427333100000003790b2d4100000002ff98f38100000002d2fd694100000002ae196f31000000029e2141c100000002598b2f8100000001f8137dc100000001b06eb02100000001663666b10000000127fc39b100000000f39cc36100000000b421e9b1000000006372fc01000000008615bc21000000002cb6cb61000000002ca82561000000000000000,0x18101a200d6080400a002d504000358201002005000800010000000000000000000800400000000000006040540805005a200000000000000000000000000000000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,63,63],⟨[0,1,2],[3]⟩⟩,[(21251,.vote 1 2),(20997,.vote 2 3),(25701,.vote 3 4),(16449,.vote 5 6),(6592,.vote 6 7),(3899,.vote 7 8),(900,.both 6 7),(1441,.nested 7 8),(2770,.late 3 9)],0x100000003ba8fcc41000000031442fd81000000031c0fa041000000033ed71a4100000002caeb0b0100000002a056ee41000000027d8f74410000000269ca6b41000000022c6adf0100000001cb4a3f41000000018a21b481000000012e3ffa0100000000f8bfb00100000000cf72720100000000a42973a1000000004c0bc60100000000a5fe628100000000375ae6010000000037489681000000000000000,0x61014820280015040000000a900000000000000000000001002020080490400000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,63],⟨[0,1,2,3],[]⟩⟩,[(1386,.height 6),(2495,.height 8),(84726,.vote 1 2),(7616,.vote 2 3),(191,.vote 6 7),(2477,.vote 7 8),(1109,.nested 7 8)],0x1000000032d69505100000002c1e0f4c1000000039232e1b100000002b4204bb100000002b4204bb100000002451700b1000000025fbcb04100000001e943770100000001fbdb4aa10000000194c0a3610000000174c513c1000000012d6326c100000000edefdd8100000000c644d601000000004f4ebc0100000000ce7bcd61000000004f526581000000004f4ebc01000000000000000,0x20000000000000f00,9⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,79],⟨[0,1],[]⟩⟩,[(1182,.height 7),(5760,.height 8),(39494,.vote 1 2),(13695,.vote 3 4),(31591,.vote 5 6),(5990,.vote 6 7),(2289,.slope 7 8)],0x100000007414a4f01000000067aad9501000000067aad950100000005b410db01000000067aad950100000004ed74210100000004ed7421010000000426d767010000000426d7670100000003603aad0100000002999df30100000001d301390100000001d3013901000000016fb2dc01000000010c647f010000000129eb170100000000c69cba01000000018d3974010000000129eb170100000000c69cba01000000000000000,0x3da6c90c00000000000000019080000000000000000f6b694600000000000060000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,95],⟨[0,1],[]⟩⟩,[(543,.height 7),(6198,.height 8),(39693,.vote 1 2),(14893,.vote 3 4),(32026,.vote 5 6),(4214,.vote 6 7),(2433,.slope 7 8)],0x100000006d6dc37010000000615ffa8010000000615ffa80100000005552319010000000615ffa8010000000494468a010000000494468a0100000003d369fb0100000003d369fb0100000003128d6c010000000251b0dd010000000190d44e0100000001e5f92e0100000001251c9f0100000000cff7bf010000000143270d0100000000d76f5e0100000000ff6ea00100000000aa49c001000000000000000,0x3b47621800000000000000001908000000000000000003b4d928c0000000000000600000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,127],⟨[0,1],[]⟩⟩,[(3611,.height 8),(26058,.vote 1 2),(14786,.vote 2 3),(30144,.vote 3 4),(24170,.vote 5 6),(583,.vote 6 7),(646,.slope 7 8)],0x10000000438faf50100000003d1ab3401000000036a5b730100000003030bb201000000036a5b7301000000029bbbf101000000029bbbf10100000002346c300100000002346c300100000001cd1c6f010000000165ccae0100000000fe7ced010000000165ccae0100000000fe7ced0100000000972d2c0100000000fe7ced0100000000a9a89e010000000024f6e401000000000000000,0x763809880ee9c00012000888000000000000090000100000000000d301ac40769c000000080000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,191],⟨[0,1],[]⟩⟩,[(2521,.height 8),(17274,.vote 1 2),(19587,.vote 2 3),(25291,.vote 3 4),(21463,.vote 5 6),(13859,.vote 6 7),(6,.both 6 7)],0x100000003a969cce100000003614971e1000000031925dc0100000002d108bbe1000000031925dc010000000288e526010000000288e526010000000240c805e10000000240b7df8100000001f8a4700100000001b077298100000001685d44410000000167f539e1000000012000d0e100000000d80fa2c10000000090fd6981000000009040b60100000000005e59c1000000000000000,0x4a1018000e000000000000000000c8000000000000000009700080000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,255],⟨[0,1],[2]⟩⟩,[(62709,.vote 5 6),(3948,.successor 1),(3948,.gap 5 6),(29395,.late 2 9)],0x10000001d6e96fb010000001a968b96010000001a9683ba5100000017c7e9dc010000001a7a45d9d100000017a243300100000017a23c33e100000014ca37cb010000001573a5d1010000001263206a010000000ee1a6ff010000000c099b9a0100000011bfd919010000000e05e5ac0100000009dafe3b0100000008f91633010000000691fed201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,255],⟨[0,1,2],[3]⟩⟩,[(63091,.vote 1 2),(27627,.vote 5 6),(9282,.late 3 9)],0x100000009560a960100000008b587b861000000084c7b300100000009d0ecc541000000084c7b300100000007bdcdf9410000000742ebca010000000742ebca0100000006395c6401000000052fccfe0100000004263d9801000000052fccfe0100000004263d9801000000031cae3201000000031cae320100000002131ecc01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,63,255],⟨[0,1,2,3],[]⟩⟩,[(5814,.height 8),(77825,.vote 1 2),(16361,.vote 5 6)],0x100000005d90f12010000000532b81001000000067f6614010000000532b810010000000532b81001000000048c610e01000000048c610e0100000003e60a0c01000000033fb30a0100000002995c0801000000033fb30a0100000002995c080100000001f305060100000001f3050601000000014cae0401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,79],⟨[0,1],[]⟩⟩,[(29382,.height 7),(6289,.vote 3 4),(48559,.vote 5 6),(540,.successor 3),(540,.successor 4),(14691,.both 5 6)],0x10000001b381106e100000017fee3e8e100000017fee3e8e100000014b643b6e1000000172ab2db3100000013f185bd3100000013f185bd3100000010e6b04ea10000000f32f1c7510000000d7f29f4a10000000863e82c7100000006b02372e10000000f140eb8710000000c76f48e110000000691406401000000051b47fa7100000003678340e1000000000000000,0x53000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,95],⟨[0,1],[]⟩⟩,[(23153,.height 7),(6189,.vote 3 4),(41902,.vote 5 6),(7129,.wait 3 4 3),(14927,.both 5 6),(6701,.successor 6)],0x100000016fedd8481000000147b959661000000147b9596610000001231394ac100000011096b7af10000000f3ef832f10000000f3ef832f10000000e53a029210000000e5fd330110000000c956ba5210000000736087bf1000000056b9a94610000000add5214410000000912dfc87100000003ad6418010000000394e88861000000000000000,0x34c000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,127],⟨[0,1],[]⟩⟩,[(19166,.height 7),(8468,.vote 3 4),(72365,.vote 5 6)],0x100000014b2800401000000128e280a01000000128e280a0100000010e2f2ce010000001122bfd0010000000efe67d6010000000efe67d6010000000cda0fdc010000000cda0fdc010000000ab5b7e20100000008915fe801000000066d07ee0100000008915fe801000000066d07ee010000000448aff401000000000000000,0xa60000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,23,2],⟨[0,1],[]⟩⟩,[(14945,.height 7),(27031,.vote 3 4),(36248,.vote 5 6),(8450,.vote 6 7),(106,.wait 3 4 3),(92,.nested 5 6),(13128,.nested 6 7)],0x100000012afdb8cc100000010a6a9d6810000000f2f117e810000000ea037ab810000000daed613010000000c93231f010000000bd756f3010000000a8cb0f40100000008a47922010000000889ef9c01000000048990c4810000000475a9a0010000000085b3d9e10000000075215a0100000000753cf9010000000067f8360100000010740663c10000000e9ed0c8810000000ccc5ab8810000000af34247010000000920cc37010000000765ee1e81000000075206fa0100000003b2fdf70100000003a5b93401000000001084b06100000000069492010000000006a26181000000000000000,0x2088880000,5⟩,
  ⟨⟨[0,0,1,1,7,23,23,3],⟨[0,1],[]⟩⟩,[(14741,.height 7),(27342,.vote 3 4),(35549,.vote 5 6),(9580,.vote 6 7),(96,.wait 3 4 3),(84,.nested 5 6),(12608,.nested 6 7)],0x100000011b8cf6001000000106d80f5010000000f04c935010000000e7053d6010000000d88ded6010000000c6d248f010000000bb8c8af010000000a6ff77001000000088e2be001000000087623400100000004871d9c010000000475172401000000009516a9810000000086114a010000000086116e01000000007a0d1e010000000e0b3f5f010000000c4b18cf010000000a84f0170100000008c4c98701000000071a025e010000000707fbe601000000038d0138010000000380fce801000000000f054d8100000000060216010000000006022801000000000000000,0x4111100000,5⟩,
  ⟨⟨[0,0,1,1,7,23,23,5],⟨[0,1],[]⟩⟩,[(17103,.height 7),(3608,.vote 1 2),(12548,.vote 3 4),(13091,.vote 5 6),(26761,.vote 6 7),(3978,.both 1 2),(6408,.wait 3 4 3),(801,.successor 4),(5608,.nested 5 6),(10094,.nested 6 7)],0x10000000e983002610000000d3a3d7c8100000011b8e64a510000000ecb621f810000000c9d87fec10000000a18190c410000000c6fbd59410000000a181e6c810000000d17d9cc810000000938a14a0100000007d554efc100000004b3340501000000070cda900100000003eab78e8100000003eaa6890100000001910ee60100000009e39bcc5100000007be9f1481000000062b81c141000000049c6a4781000000079c25a781000000048574980100000003eaafb0c1000000019116390100000003eab8d88100000001911d8c0100000001910fee01000000000000000,0x200000020000,5⟩,
  ⟨⟨[0,0,1,1,7,23,23,7],⟨[0,1],[]⟩⟩,[(13682,.height 7),(12468,.vote 1 2),(11268,.vote 3 4),(20472,.vote 5 6),(23780,.vote 6 7),(5127,.wait 3 4 3),(641,.successor 4),(4486,.nested 5 6),(8075,.nested 6 7)],0x10000000d5ff839a10000000be64892c10000000be64892c10000000bd5cfa7810000000aa5656a8100000008bbe0088100000008bbe00881000000081335eec10000000a79757a51000000076072620100000006444b637100000003c28c5a8100000005a3e116e100000003221fa0c10000000322272ed10000000140d5ca0100000006320d9a8100000003b049abc10000000616893751000000039df10401000000032234ea710000000140e0c68100000003223056910000000140dd1d010000000140e32841000000000000000,0x8111020000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,23,9],⟨[0,1],[]⟩⟩,[(4744,.height 7),(22267,.vote 1 2),(24541,.vote 2 3),(26534,.vote 3 4),(7974,.vote 5 6),(9128,.vote 6 7),(209,.wait 3 4 3),(1486,.nested 5 6),(3115,.both 6 7)],0x100000005974ed38100000005102451610000000487dbea0100000003ff90f5a10000000487e24ab1000000037749d4d1000000037749d4d100000002eefd99e100000002b2f2b8f1000000027dd9fa6100000001740e2651000000013ef04da100000001625071210000000109bff791000000009f730cb1000000006a5019e1000000027451c95100000001ce096d5100000001ce096d51000000017ae53f51000000013ee9acc1000000006a5019e1000000006a497901000000000000000,0x8c16000000841000010c22c000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,23,11],⟨[0,1],[]⟩⟩,[(3176,.height 7),(16512,.vote 1 2),(37593,.vote 2 3),(28197,.vote 3 4),(5472,.vote 5 6),(5836,.vote 6 7),(138,.wait 3 4 3),(994,.nested 5 6),(2084,.both 6 7)],0x100000003be6a8a410000000363eba10100000002fffbac4100000002ad72938100000003001c554100000002524661410000000249829ec100000001f6f9860100000001ce5b4dc100000001ab1d5b8100000000f900dec100000000d5a2438100000000ed1ea74100000000b1eeabe1000000006abf1ec100000000473fda81000000013546f74100000000fd9a094100000000d55dcc010000000047228e81000000004718af01000000000000000,0x46090c31000100d01b30010800008c22206e380000,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,23,23,13],⟨[0,1],[]⟩⟩,[(4386,.height 7),(21384,.vote 1 2),(23906,.vote 2 3),(26201,.vote 3 4),(9078,.vote 5 6),(12088,.vote 6 7),(955,.nested 5 6),(2002,.both 6 7)],0x100000005698ae08100000004ec0eda810000000470adb2d100000003f116ce81000000046a5d17e1000000036f650be10000000377d0852100000002f61ec28100000002ae9fa5a1000000027f7764c1000000019d92cfe10000000165ff15c100000001662a4741000000010a6ce6b100000000d0d48ca10000000090d5594100000001347b202100000000fb340a2100000000ccf75901000000004454634100000000444e9281000000000000000,0x8c160100000002101000000218448820000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,23,15],⟨[0,1],[]⟩⟩,[(4032,.height 7),(21341,.vote 1 2),(23307,.vote 2 3),(25567,.vote 3 4),(9709,.vote 5 6),(14256,.vote 6 7),(578,.nested 5 6),(1210,.both 6 7)],0x1000000051f8bbcc100000004ac307cc1000000043649dba100000003c579fcc1000000043649dba1000000034f935ba1000000034f935ba100000002dec37cc100000002b38ea2a1000000026f8a964100000001bf7cad61000000017661dec1000000015c1cf4a100000000f93fa44100000000f4c2372100000000a690a6410000000097c936e1000000007bd8a38100000000294092410000000029577f01000000000000000,0x108120040000000042020000000803082221100000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,23,23],⟨[0,1],[]⟩⟩,[(6352,.height 7),(14377,.vote 1 2),(26338,.vote 2 3),(30244,.vote 3 4),(7743,.vote 5 6),(6734,.vote 6 7),(2380,.wait 3 4 3),(2083,.nested 5 6),(3749,.nested 6 7)],0x1000000072165810100000006720d2781000000056b73e68100000004f9d01a8100000004d67e718100000003f336d98100000003f336d9810000000381930d8100000004f2235c21000000037dbd9b8100000002e8c275a100000001bed94f81000000029e56504100000001746a70a10000000174612cc10000000094f1e20100000002e8d4c52100000001bee7f581000000017465c0a10000000094f58b8100000001746ee8610000000094fcde810000000094f57501000000000000000,0x312c4ac4a804000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,23,31],⟨[0,1],[]⟩⟩,[(1148,.height 6),(3154,.height 7),(22604,.vote 1 2),(24521,.vote 2 3),(25377,.vote 3 4),(10348,.vote 5 6),(12338,.vote 6 7),(510,.nested 5 6)],0x10000000569c0328100000004eeab68810000000473969e8100000003f881d4810000000473969e81000000037d6d0a81000000037d6d0a81000000030258408100000002e525e301000000028ae94d0100000001e7b0a201000000018d740c010000000169e7b48100000000fd6dee01000000010eb5c20100000000b4792c01000000006d7dc901000000002481b40100000000247a6101000000000000000,0x110500800000221000020622c4100000,7⟩,
  ⟨⟨[0,0,1,1,7,23,23,55],⟨[0,1],[2]⟩⟩,[(30698,.vote 1 2),(29222,.vote 2 3),(30408,.vote 3 4),(5199,.vote 6 7),(32,.wait 3 4 3),(35,.late 2 7),(4406,.late 2 8)],0x1000000055ebb300100000004dfc2510100000003d715ed4100000003e178a301000000041958cda10000000361537001000000031d0fd7a100000002e32ef501000000026bf702010000000265f4da0100000002003ce20100000001fa3aba01000000017f2d5201000000017a2b860100000001001e740100000000fc1d0401000000000501c481000000000200b201000000000200b801000000000000000,0x108000,6⟩,
  ⟨⟨[0,0,1,1,7,23,23,55],⟨[0,1,2],[3]⟩⟩,[(30441,.vote 1 2),(29570,.vote 2 3),(31716,.vote 3 4),(3466,.vote 6 7),(30,.wait 3 4 3),(33,.late 3 7),(4744,.late 3 8)],0x100000005019f230100000003e512d8c100000003f01e5481000000042c9ff2a100000003666d9701000000031cffd0a100000002de9d8601000000025d4b34810000000257a92f0100000001ef1dc7c100000001ea6c1881000000019bdff74100000001972e48010000000113358901000000010f7430010000000004b517210000000001e366010000000001e0ac81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,23,55],⟨[0,1,2,3],[]⟩⟩,[(1848,.height 6),(1848,.height 7),(37420,.vote 1 2),(33472,.vote 2 3),(23722,.vote 3 4),(1690,.wait 3 4 3)],0x1000000027f77ef810000000246138d810000000215b1fa0100000001a2e9360100000001a2e93601000000016984d4010000000245a046e100000001607a600100000001dbe3e04100000001085bc801000000016085d841000000009e9d780100000001086556e10000000069be500100000001086556e10000000069be50010000000069c5f581000000000000000,0x4510298,8⟩,
  ⟨⟨[0,0,1,1,7,23,23,63],⟨[0,1],[2]⟩⟩,[(28037,.vote 1 2),(31083,.vote 2 3),(32923,.vote 3 4),(3759,.vote 6 7),(25,.late 2 7),(4173,.late 2 8)],0x100000004f4175901000000047bfc47010000000382d27481000000038bc6230100000003c359d4c10000000313ab110100000002d323b0c1000000029b8fff01000000028a448181000000022374ed01000000022374ed0100000001cd95488100000001dd8fdc0100000001662be50100000001662be50100000000eec7ee0100000000016e3601000000000000000,0x4000,6⟩,
  ⟨⟨[0,0,1,1,7,23,23,63],⟨[0,1,2],[3]⟩⟩,[(52048,.vote 1 2),(15968,.vote 2 3),(24145,.vote 3 4),(3920,.late 3 7),(3920,.late 3 8)],0x1000000074d33a001000000057be00801000000058c97e00100000005f462e40100000004ac4a00010000000433c7240100000003cbfc2001000000038137800100000002ebae400100000002ebae40010000000230c2b00100000001c09bc001000000015074d001000000015074d00100000000e04de00100000000e04de001000000000000000,0x401000400,6⟩,
  ⟨⟨[0,0,1,1,7,23,23,63],⟨[0,1,2,3],[]⟩⟩,[(1674,.height 6),(1674,.height 7),(36187,.vote 1 2),(32393,.vote 2 3),(28072,.vote 3 4)],0x100000002be703801000000025ea6bc0100000002be70380100000001fedd400100000001fedd4001000000019f13c401000000017f25f001000000013f4a4801000000013f4a480100000000ef77b60100000000bf92f801000000008fae3a01000000008fae3a01000000005fc97c01000000005fc97c01000000000000000,0x84098,8⟩,
  ⟨⟨[0,0,1,1,7,23,23,87],⟨[0,1],[]⟩⟩,[(35682,.height 7),(14312,.vote 3 4),(15922,.vote 5 6),(17042,.wait 3 4 3),(17042,.nested 5 6)],0x10000001f0273f1410000001b335139010000001b33513901000000191e05c90100000014f367018100000012de1b918100000012de1b918100000010c8d0218100000019904adc210000001114fcdd01000000106d71e341000000082775a601000000195af2ffc10000000febd95bc10000000f2d73686100000007f9bd8c010000000b28f2e62100000004c2f05701000000042a9ec781000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,23,95],⟨[0,1],[]⟩⟩,[(28412,.height 7),(509,.vote 3 4),(38607,.vote 5 6),(8118,.wait 3 4 3),(16236,.nested 5 6),(8118,.successor 6)],0x10000001ba0d182e10000001889baf8210000001889baf82100000015fdc2c9c100000014699295010000001224f4e3010000001224f4e3010000000fe057310100000015c26aa4a10000000fe05e84010000000b8d92b42100000006cdd91601000000116fa0ab410000000b5726c98100000008c9ef6c8100000004893b640100000004894a0a01000000000000000,0x64000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,23,119],⟨[0,1],[]⟩⟩,[(29793,.height 7),(11567,.vote 3 4),(30182,.vote 5 6),(14229,.wait 3 4 3),(14229,.nested 5 6)],0x100000019e454842100000016b6218e8100000016b6218e8100000014f8d76a81000000117e47d1c10000000fc0fdadc10000000fc0fdadc10000000e03b389c10000001558349cd10000000e4347c8810000000db75cfd2100000006cef6bb0100000016109c9be10000000df6e41e810000000cac299e7100000006a8c4e601000000037a8f98c1000000000000000,0x20000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,23,23,127],⟨[0,1],[]⟩⟩,[(23806,.height 7),(37146,.vote 3 4),(39048,.vote 5 6)],0x10000001a9af3840100000017f1db2a0100000017f1db2a010000001548c2d0010000001548c2d001000000129faa7601000000129faa76010000000ff6921c010000000ff6921c010000000d4d79c2010000000aa461680100000007fb490e010000000aa461680100000007fb490e0100000007fb490e01000000055230b401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,31,2],⟨[0,1],[]⟩⟩,[(9451,.height 7),(11968,.vote 2 3),(31099,.vote 3 4),(12883,.vote 5 6),(25830,.vote 6 7),(221,.wait 3 4 3),(3288,.both 5 6),(5260,.nested 6 7)],0x10000000c4ca33b210000000b1936858100000009473247c100000008affdc8c100000008441a7381000000077476ef010000000729383d010000000646c50c01000000060a183801000000052d39df010000000386661e4100000002a988ad01000000022839a74100000000efcf9a0100000006adc59f2100000005f240b6810000000478d793c100000003b538870100000002ff6e710100000002c2c19d01000000025dcb1101000000012edf1d4100000000c9e9790100000000c9f81f01000000000000000,0x41010400000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,3],⟨[0,1],[]⟩⟩,[(7375,.height 7),(8893,.vote 1 2),(14262,.vote 2 3),(29739,.vote 3 4),(11216,.vote 5 6),(22358,.vote 6 7),(155,.wait 3 4 3),(2308,.both 5 6),(3693,.nested 6 7)],0x1000000096bbb94e100000008b3900a41000000075739464100000006d7e6ab81000000078259f68100000005e5383e8100000005b064130100000004fc3d4cc100000004d1a002010000000421668a8100000002e36332c1000000023328480100000001b892572100000000d2af8c01000000042cca88410000000323d0b581000000029a7a0e81000000021ad6e2c100000001f039980100000001a957e68100000000d4ac54c1000000008dc93001000000008dc58681000000000000000,0x10410100000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,5],⟨[0,1],[]⟩⟩,[(11273,.height 7),(48124,.vote 1 2),(5949,.vote 3 4),(8859,.vote 5 6),(14551,.vote 6 7),(283,.wait 3 4 3),(4216,.both 5 6),(6746,.nested 6 7)],0x10000000c11aeceb10000000acfeb50510000000b3c7bfa310000000a19c708e10000000ae1f6d101000000086d1c7d0100000008cd9d14010000000762ef9e8100000007151155810000000612161d01000000040c135a410000000309134a010000000287831c410000000103097a0100000006a57ef84100000005bc563fc100000004c1772c0100000003d84e7381000000038a702a810000000308f9af0100000001847ba94100000001030056010000000102f90301000000000000000,0x10000000100000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,7],⟨[0,1],[]⟩⟩,[(7230,.height 7),(40105,.vote 1 2),(13569,.vote 3 4),(10764,.vote 5 6),(23562,.vote 6 7),(120,.wait 3 4 3),(1788,.both 5 6),(2861,.nested 6 7)],0x1000000083044fb010000000761bd52010000000761bd520100000006d3b61141000000075a3aa00100000005c3643c0100000005c3643c01000000050c6fafc100000004eb68a701000000043781d1810000000315bf64010000000261d62f0100000001c1c85f6100000000f9ff0601000000026eba764100000001a1731ac100000001806c1201000000014984bf8100000000a4c1d501000000006dd82301000000006dd47981000000000000000,0x2002000000000000000200080000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,9],⟨[0,1],[]⟩⟩,[(3324,.height 7),(15701,.vote 1 2),(39207,.vote 2 3),(28332,.vote 3 4),(4157,.vote 5 6),(6637,.vote 6 7),(1016,.both 5 6),(1626,.nested 6 7)],0x10000000420b9838100000003c19fcf81000000036856c14100000003036c6781000000038569fe0100000002aff3ff0100000002aff3ff01000000024538ff8100000001f77f780100000001dec3e3010000000135062d010000000100c21e0100000000c7762ec10000000061290c01000000019f9cc201000000012b4fcf01000000012b4fcf0100000000f129558100000000bb48bf01000000003e700601000000003e68b301000000000000000,0x404100002000100000000010000108000,10⟩,
  ⟨⟨[0,0,1,1,7,23,31,11],⟨[0,1],[2]⟩⟩,[(39422,.vote 1 2),(32505,.vote 2 3),(772,.vote 3 4),(9340,.vote 6 7),(3406,.both 5 6),(5449,.nested 6 7),(9106,.late 2 8)],0x10000000848ac91810000000744263b81000000066ea3576100000006075f15c100000007dbe13e41000000065ecd37010000000584e1bcc100000005334d764100000004c16d36a1000000041620d04100000002e8a072210000000273af5e41000000020b1745f100000000d14156010000000382688a0100000002bf897441000000020afd794100000000d12cb24100000000d137aec1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,11],⟨[0,1,2],[3]⟩⟩,[(41975,.vote 1 2),(32176,.vote 2 3),(3316,.vote 3 4),(7244,.vote 6 7),(2899,.both 5 6),(4639,.nested 6 7),(7751,.late 3 8)],0x100000007138a2c2100000005db5fa74100000005aa98804100000006b078f2d1000000056c198c7100000004b2986251000000046d294431000000040c396c91000000037a6a38d10000000279cc25b1000000021641eb6100000001bd2e3e9100000000b211f00100000002fcdac4710000000256f3743100000001bd3d60d100000000b21e0b6100000000b2130ee1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,11],⟨[0,1,2,3],[]⟩⟩,[(3101,.height 7),(73629,.vote 1 2),(14072,.vote 2 3),(1779,.vote 3 4),(4403,.vote 6 7),(1160,.both 5 6),(1856,.nested 6 7)],0x1000000029efa6c91000000025ba4760100000002dcc99a81000000022b58cc810000000210cbec8100000001c559f581000000019e90db8100000001643c0b8100000000fd8d218100000000d5bbb90100000000b21e05c100000000473d4e010000000132023b8100000000efa20b8100000000b222c8810000000047411d010000000047411d01000000000000000,0x1111fe00a3c48404800000,11⟩,
  ⟨⟨[0,0,1,1,7,23,31,13],⟨[0,1],[2]⟩⟩,[(56255,.vote 1 2),(7304,.vote 5 6),(11652,.vote 6 7),(4701,.both 5 6),(7521,.nested 6 7),(12567,.late 2 8)],0x10000000b132af4e100000009ab9f7fe100000008ea739e410000000844140ae10000000b8da5b1a1000000097fbaa941000000092a258121000000084dfa910100000006e66b467100000006c469206100000004038efb51000000036230baa100000002d1df9fe10000000120bc040100000004a7357121000000045b68830100000003623514610000000120b8b2a10000000120c3af21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,13],⟨[0,1,2],[3]⟩⟩,[(60733,.vote 1 2),(6161,.vote 5 6),(9463,.vote 6 7),(4483,.both 5 6),(7173,.nested 6 7),(11986,.late 3 8)],0x100000009393cefa10000000880ff52e100000007e250d9a10000000af9f3c3f100000009045934b100000008b2b7e77100000007e0bb46710000000694d2191100000006695bb39100000003d41f4231000000033a31226100000002b0782d91000000011366ee0100000004701b6f810000000427d24581000000033a2629a1000000011363466100000001135f9ce1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,13],⟨[0,1,2,3],[]⟩⟩,[(2908,.height 5),(5234,.height 7),(87227,.vote 1 2),(1048,.vote 5 6),(1256,.vote 6 7),(2326,.nested 6 7)],0x100000005f36e976100000005036d210100000006ec12aa51000000051a2f165100000005266c1d010000000441e054d10000000403b961b1000000034f9ef781000000025af7bdc100000001d5dbd041000000019ffe240100000000a665a8010000000319b2a541000000027350a6c100000001cceea84100000000a65e550100000000a665a801000000000000000,0x20040,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,23,31,15],⟨[0,1],[2]⟩⟩,[(52958,.vote 1 2),(3846,.vote 3 4),(8448,.vote 5 6),(11953,.vote 6 7),(4322,.both 5 6),(6916,.nested 6 7),(11556,.late 2 8)],0x10000000b79400a410000000a2ea15e41000000097cffd4c100000008e402b2410000000a9fbefd0100000008bc232e81000000080a81a50100000007a2fc158100000006585fd9e100000006391329c100000003b0f52ea1000000031c8c05410000000297bbc711000000010980c0010000000401b97581000000031c90e9c100000001098a854100000001097bdf41000000000000000,0x400000008000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,15],⟨[0,1,2],[3]⟩⟩,[(59455,.vote 1 2),(2004,.vote 3 4),(7018,.vote 5 6),(10640,.vote 6 7),(3960,.both 5 6),(6336,.nested 6 7),(10587,.late 3 8)],0x100000008d19ba801000000082edf30e100000007a2b6270100000009bbaba8e100000008009d1e01000000075de0a6e100000006ff092d0100000005d0233b8100000005b379af010000000361b0a68100000002d9bc670100000002601d5e4100000000f33e820100000003abae660100000002d9be290100000000f33f630100000000f33f6301000000000000000,0x40004000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,15],⟨[0,1,2,3],[]⟩⟩,[(4717,.height 7),(81587,.vote 1 2),(3912,.vote 2 3),(1260,.vote 5 6),(3936,.vote 6 7),(1764,.both 5 6),(2823,.nested 6 7)],0x100000003a1430cc1000000031a4eb5c100000004685aab61000000035a71fd61000000035a71fd6100000002e7aeb7a100000002970ffc010000000253f489e10000000181bc13810000000145265701000000010eea0421000000006c60240100000001a28e4ba10000000145042fe1000000006c660f01000000006c5b1281000000000000000,0x800000380,8⟩,
  ⟨⟨[0,0,1,1,7,23,31,23],⟨[0,1],[2]⟩⟩,[(44297,.vote 1 2),(9129,.vote 3 4),(11108,.vote 5 6),(10864,.vote 6 7),(310,.wait 3 4 3),(4606,.both 5 6),(7370,.nested 6 7),(12315,.late 2 8)],0x10000000d2185de410000000bc20516810000000a476c98410000000a6a8dd7810000000af151e0e100000008ffafa20100000008426362e100000007a838630100000007bcba2ca100000006a1b59e41000000046bdadc610000000350de2bc100000002c35ae771000000011af4860100000003de6257a10000000350d80c4100000001a8778d61000000011af51fc1000000011aedccc1000000000000000,0x100000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,23],⟨[0,1,2],[]⟩⟩,[(382,.height 5),(3352,.height 7),(25015,.vote 1 2),(25757,.vote 2 3),(25480,.vote 3 4),(7561,.vote 5 6),(12147,.vote 6 7),(305,.nested 6 7)],0x1000000046083324100000003f5ae9041000000038ad9ee4100000003f5ae90410000000320054c410000000320054c4100000002b530aa4100000002ae9fc1c1000000024c8a810100000001d4998c410000000172844b8100000000da11320100000000ae59ca01000000004c657ec100000000417d23010000000020b913410000000015d0b7810000000015dbb401000000000000000,0x84120100000028448040000,7⟩,
  ⟨⟨[0,0,1,1,7,23,31,31],⟨[0,1],[2]⟩⟩,[(34197,.vote 1 2),(16452,.vote 2 3),(22488,.vote 3 4),(7617,.vote 5 6),(5715,.vote 6 7),(2566,.both 5 6),(4105,.nested 6 7),(6859,.late 2 8)],0x10000000822ccedc1000000075e901cc100000005c776298100000005d6167ac10000000630e4baa10000000511d9a9c100000004a86b18a1000000044d9cd8c100000003c414966100000003b18738410000000230d03ea100000001d8bf3541000000018a017f31000000009d95cc0100000001d8c5d441000000009d939d41000000009d9e99c1000000000000000,0x200400000040000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,31],⟨[0,1,2],[3]⟩⟩,[(43189,.vote 1 2),(10004,.vote 2 3),(19171,.vote 3 4),(7716,.vote 5 6),(5761,.vote 6 7),(2685,.both 5 6),(4296,.nested 6 7),(7178,.late 3 8)],0x100000007b6513841000000060c4846c1000000061b96bc41000000067a9e2081000000054e397e4100000004dfe3a4810000000480dc404100000003f0f0e2b100000003dd840d61000000024aeb919100000001eebf7b21000000019c4c5ae100000000a4e8cc0100000001eec9a96100000000a4ede32100000000a4ede321000000000000000,0x2108008000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,31],⟨[0,1,2,3],[]⟩⟩,[(1445,.height 5),(2602,.height 7),(82005,.vote 1 2),(10188,.vote 2 3),(744,.vote 3 4),(1859,.vote 6 7),(1156,.nested 6 7)],0x10000000304ee0c21000000029941aa0100000003646f5601000000027cdd1c01000000027cdd1c01000000020913ff0100000001f88a9901000000019d8f9501000000013a57310100000000f82a460100000000cec7ca810000000052bda40100000000ceb57b010000000052aefe010000000052aefe01000000000000000,0x40080780,8⟩,
  ⟨⟨[0,0,1,1,7,23,31,55],⟨[0,1],[2]⟩⟩,[(28767,.vote 1 2),(30700,.vote 2 3),(31737,.vote 3 4),(3828,.vote 6 7),(4,.late 2 7),(4964,.late 2 8)],0x100000005cb6bdc01000000053d49240100000004166bae01000000042103b4010000000462c90d010000000392e0fc010000000346839d010000000304be440100000002f34f600100000002769b8c0100000002652ca80100000002079e760100000001aa104401000000011c0ad801000000000057e40100000000003a9801000000000000000,0x102000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,55],⟨[0,1,2],[3]⟩⟩,[(32647,.vote 1 2),(31439,.vote 2 3),(30019,.vote 3 4),(2117,.late 3 7),(3225,.late 3 8),(554,.slope 6 7)],0x100000004df371c0100000003a226f78100000003ad8b280100000003f4440cc10000000314b52e0100000002c29818c1000000027bdf3401000000026082cf0100000001e3093a0100000001c7acd501000000015676e60100000000e540f7010000000098d5fa0100000000e540f7010000000098d5fa01000000000000000,0x100002440,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,55],⟨[0,1,2,3],[]⟩⟩,[(1391,.height 6),(1391,.height 7),(60453,.vote 1 2),(22287,.vote 2 3),(13915,.vote 3 4),(563,.vote 6 7)],0x10000000254f3d30100000002055bd9010000000254f3d30100000001b5c3df0100000001b5c3df0100000001662be50100000001662be501000000011693eb01000000012986fe0100000000df253e81000000007763f701000000004f97fa01000000007763f701000000004f97fa01000000000000000,0x10400,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,2],⟨[0,1],[]⟩⟩,[(17381,.height 8),(32900,.vote 3 4),(32574,.vote 7 8),(236,.successor 5),(6430,.both 6 7),(10478,.nested 7 8)],0x100000014de7be74100000012a243ddc100000011767cb3c100000010660bd4410000000faaaf5a010000000e29d3cac10000000d93f035c10000000bed9bc1410000000c0aa2128100000009c5a9b22100000009d1706ae100000007b703d221000000062c0812e100000004a10aadc100000003db742d71000000018afe2a010000000c620600410000000aeb4d0bc1000000097494174100000007fddb22c10000000687222e4100000006a4287f810000000524af3421000000053075ece100000003db88692100000002508ca9e1000000018b0e59c1000000018af860c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,3],⟨[0,1],[]⟩⟩,[(16182,.height 8),(37206,.vote 3 4),(30651,.vote 7 8),(220,.successor 5),(5987,.both 6 7),(9755,.nested 7 8)],0x100000012e263a0210000001159310e610000001042194d610000000f44729c210000000e9603c3810000000d2fb429e10000000ca42849610000000b1af5b7a10000000b35feb1c100000009191994d1000000092409beb1000000072ec4975100000005bf00dd31000000044f4183610000000397649591000000016fc182010000000a2a69846100000008cd8bd3210000000770ae21e10000000613d070a1000000062ed96ac100000004c9d50ed100000004d4c538b1000000039760d25100000002279d1831000000016fbe7f61000000016fc228e1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,23,31,63,5],⟨[0,1],[]⟩⟩,[(14913,.height 8),(39522,.vote 3 4),(28341,.vote 7 8),(2514,.both 1 2),(203,.successor 5),(5517,.both 6 7),(8990,.nested 7 8)],0x10000000f4e9adb410000000df1273ae100000010bdf2f8f10000000e11f398e10000000d8ba173c10000000b211a87a10000000cc1693ca10000000a3c0515e10000000a54f03c810000000862769cf1000000086c80cef1000000069e8c4d91000000054bb21a1100000003f8c01421000000034f4192e10000000152eab2010000000a1f5d7ef1000000081cd377e10000000775be74a10000000599cfa6e100000005b2bacd810000000469b686f10000000473c0b8f1000000034f41909100000001fc675d110000000152eab0210000000152e35d21000000000000000,0x10000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,7],⟨[0,1],[]⟩⟩,[(12508,.height 8),(14436,.vote 1 2),(34107,.vote 3 4),(26611,.vote 7 8),(170,.successor 5),(4628,.both 6 7),(7540,.nested 7 8)],0x10000000df6fcba810000000c912166810000000c912166810000000bcd1087810000000c9121668100000009c56abe8100000009c56abe8100000008957d918100000008aa63830100000007084c98c10000000710c43e41000000058d4ea9c1000000047100ef410000000354c3fa8100000002c6b07ca1000000011c45700100000006cdd80f8100000004b28a898100000004c7707b0100000003b37c48c100000003bbf3ee4100000002c6a111c100000001aa535741000000011c391a81000000011c47c081000000000000000,0x10000400000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,9],⟨[0,1],[]⟩⟩,[(3536,.height 8),(18316,.vote 1 2),(44214,.vote 2 3),(24014,.vote 3 4),(2047,.vote 6 7),(4385,.vote 7 8),(48,.successor 5),(1308,.both 6 7),(2132,.nested 7 8)],0x1000000049ca33b81000000043778cb8100000003d9ee4301000000036d23eb8100000004000dc8810000000317394a810000000317394a8100000002a2cf0b8100000002870e8d810000000232847f41000000023134980100000001e229cc810000000141709bc100000000f113e38100000000c8da8ae100000000505668010000000246328c8100000001adb4768100000001adb476810000000161756b81000000011956134100000000f126948100000000789897c100000000506713810000000050586d81000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,11],⟨[0,1],[]⟩⟩,[(2295,.height 8),(16581,.vote 1 2),(38755,.vote 2 3),(31838,.vote 3 4),(1515,.vote 6 7),(7294,.vote 7 8),(24,.successor 5),(646,.both 6 7),(1052,.nested 7 8)],0x100000003132e46c100000002d18531c1000000028855d7c1000000024e3307c100000002976261c100000002141037c1000000020503adc100000001cae0ddc100000001bd33e3c10000000183bd0ea10000000183097981000000014c4df74100000000ed4744e100000000b5dfc7c1000000008a8206b1000000004720020100000000d4002ec100000000ae60d5c1000000008acd07a10000000076edf141000000003b773fe100000000279fc3c10000000027ae69c1000000000000000,0x80040000c00002000000400000000000000441004044410222020c000000000000000000000000000000000080001002200020000080000010000000000000000000000000000000000002,15⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,13],⟨[0,1],[]⟩⟩,[(3235,.height 8),(22015,.vote 1 2),(24109,.vote 2 3),(30130,.vote 3 4),(3814,.vote 6 7),(15968,.vote 7 8),(10,.successor 5),(273,.both 6 7),(445,.nested 7 8)],0x10000000497204221000000043a92692100000003df9bf901000000038176b72100000003dad5be610000000321ba0c61000000032817afe100000002c85b052100000002c28fdda100000002697a8f31000000026935758100000002114599e100000001a848d011000000015012e52100000000c12f0b41000000009fa524010000000059b08de10000000049c67521000000003ab891310000000032562de100000000192bf6110000000010c89d210000000010c4f3a1000000000000000,0x40018040601020100000000000000000000000200008040802010203ffffcffff900000000000000800060100c0000230080c00060005ffffe7fffc80007ffffff9ffffff3fffff98000003fc100010000020000000000000001fff04000400000400001ffc000000000000002,39⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,23,31,63,15],⟨[0,1],[2]⟩⟩,[(20456,.vote 1 2),(33911,.vote 7 8),(312,.successor 5),(8499,.both 6 7),(13849,.nested 7 8),(22973,.late 2 9)],0x100000016e3207b510000001451dd345100000012c095d11100000011adfb345100000015b3a7a40100000011f2412fe100000010912116010000000fc40c2fa10000000efcae4b410000000cea870e510000000c33fa11f10000000a3270c29100000008285bd2b1000000061e4a9a6100000005192cef91000000020a14580100000008a0c4fba100000006cc4a065100000005193de691000000030f28f6b1000000020a21ea61000000020a0f9ae1000000000000000,0x1000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,15],⟨[0,1,2],[]⟩⟩,[(2673,.height 8),(23750,.vote 1 2),(26256,.vote 2 3),(29378,.vote 3 4),(3241,.vote 6 7),(14202,.vote 7 8),(7,.successor 5),(188,.both 6 7),(306,.nested 7 8)],0x100000003826120810000000333b7300100000002e96dda810000000333b73001000000029ac3ea01000000029ac3ea0100000002507a9481000000024c8083810000000202691dc1000000020234838100000001b8e8dc810000000163e44941000000011a66b281000000009e897d01000000008770da010000000032b72c8100000000285e22c10000000022964e8100000000114a2841000000000b84fe81000000000b8c5181000000000000000,0x2040708601c21808040001f0000000000ffc1fffe0ffffe07ffffc0fffffe07fffff81ffffff3fffff909fffffc53fe7ff3ffffe37fcffe7ffcfffffc6fff3ffe7ffe7fff3ffff8efffcfffe7fff9fffe7ffff1dfffcffff3fffe7fffcffffe3bfffcffff9ffff3ffff3ffff1dffff3ffff3ffff3ffff3ffff1dffff9ffff9ffffcffffe7fffc77fffe7ffff3ffff9ffff8dffffcffffe7ffff3ffff1bffff9ffffcffffe2ffffe7ffff3ffff17ffff3ffff87ffff3ffff0ffffc7ffffff8000ff9f9cc00000000000c0200180601c02040860180c0006000401cffe7ffe7fff3fffcffff9ffff3fffe7fff7ff90000007fcfffcffff3ffff3ffff9ffffcfffff3ffffcfffff3ffffcfffeffee00000000c1fff07fffc1ffffc0fffff81fffff81fffffc0ffffff03fffffc0ffffff09fffffe1fe7fffff87ff3fffffc3ffcfffffe1fff9fffffc3fff9fffff87fff3ffffe1fffffc7ffffc000011fffffe7ffffe7ffff34800182010200402000ffffffffcfffffffe7ffffff9ffffff9fffffcf0000000000002,61⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,23,31,63,23],⟨[0,1],[]⟩⟩,[(5338,.height 8),(34334,.vote 1 2),(20262,.vote 2 3),(26124,.vote 3 4),(1671,.vote 6 7),(7007,.vote 7 8),(73,.successor 5),(1975,.both 6 7),(3218,.nested 7 8)],0x100000006a73126a1000000060e7878a10000000575bfcaa100000004dd071ca10000000575bfcaa100000004444e6ea100000004444e6ea100000003ab95c0a100000003ec1c648100000003301f46d1000000034b94545100000002a63c633100000001e53f9a31000000016be71e61000000012f47b1b100000000794eb0010000000219a7196100000001a8a1f69100000001d4952741000000016be48e2100000000b5fae231000000007949be610000000079511161000000000000000,0x100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,31],⟨[0,1],[2]⟩⟩,[(27767,.vote 1 2),(20252,.vote 3 4),(20018,.vote 7 8),(219,.successor 5),(5953,.both 6 7),(9700,.nested 7 8),(16091,.late 2 9)],0x100000011b1b0b8610000000fe552b7610000000df6a4a9210000000e18f4b6610000000eedfbb0410000000c4c96b5610000000b553fae410000000a8038b4610000000a7f5b7801000000090c049d31000000088c19967100000007246a2d1100000005b6c553d100000004490fd5a10000000392351681000000016db22a0100000004c2ee1f3100000003922cc411000000022487ead1000000016dab81a1000000016dab81a1000000000000000,0x40008000204000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,31],⟨[0,1,2],[]⟩⟩,[(2840,.height 8),(24890,.vote 1 2),(27542,.vote 2 3),(29381,.vote 3 4),(3177,.vote 6 7),(11630,.vote 7 8),(7,.successor 5),(203,.both 6 7),(330,.nested 7 8)],0x100000003b56d08e100000003642c40e10000000312eb78e100000003642c40e100000002c1aab0e100000002c1aab0e1000000027069e8e10000000270d072e1000000022225ed5100000002220f5f4100000001d438aba10000000179aac471000000012bb006e100000000a88ff7c1000000008f9f9401000000002b776751000000002559efa100000000129bd271000000000c70dee1000000000c7831e1000000000000000,0x1000c02030081000000000000002003082060102c50c0400000000000,9⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,55],⟨[0,1],[2]⟩⟩,[(50558,.vote 1 2),(12640,.vote 3 4),(5249,.vote 6 7),(6084,.vote 7 8),(4830,.both 6 7),(7727,.nested 7 8),(12912,.late 2 9)],0x10000000e3c13fc010000000ccaa9ac010000000b457ee8010000000b61078c010000000c0bf8620100000009ef9d3c01000000092923c201000000087e32ec01000000087e32ec010000000716f0be610000000840fbe08100000006ac9d4601000000041fcbd9a10000000379fe354100000002e5b876710000000128b026010000000479f292c10000000379ec0b4100000001289de9410000000128b038c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,55],⟨[0,1,2],[3]⟩⟩,[(52141,.vote 1 2),(14028,.vote 3 4),(4734,.vote 6 7),(5485,.vote 7 8),(4477,.both 6 7),(7164,.nested 7 8),(11970,.late 3 9)],0x10000000be2fcc7210000000a72ff79a10000000a8c85e1210000000b2afe206100000009360efb21000000087e10546100000007df98152100000007df98152100000006928b49b100000007a1201631000000062a3fb85100000003d2c94891000000033910b12100000002af8210e100000001130064010000000426814141000000033921156100000001130fe9210000000113014321000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,55],⟨[0,1,2,3],[]⟩⟩,[(1280,.height 6),(2305,.height 8),(71090,.vote 1 2),(12566,.vote 2 3),(8479,.vote 3 4),(1457,.vote 6 7),(1799,.vote 7 8),(1024,.nested 7 8)],0x1000000037dde910100000003174d3e01000000037dde910100000002b0bbeb0100000002b0bbeb01000000024a2a9801000000024a2a980100000001e3994501000000021ac6068100000001ace1b3810000000116769f0100000000dbd74c0100000000b72d4f8100000000494ca6010000000124f8000100000000dbba000100000000493e000100000000493e0001000000000000000,0x100c0,8⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,63],⟨[0,1],[2]⟩⟩,[(53187,.vote 1 2),(13454,.vote 3 4),(5034,.vote 6 7),(6157,.vote 7 8),(4204,.both 6 7),(6726,.nested 7 8),(11239,.late 2 9)],0x10000000c6ab240010000000b29255b0100000009cfa11bc100000009e79876010000000a7c633b6100000008a60b910100000007f949716100000007647eac0100000007647eac01000000062bc8eac100000006e2f0bc0100000005e32dcb01000000039700d9410000000306adc881000000028596e2e100000001023c66010000000306a64881000000010234fc8100000001023c4f81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,63],⟨[0,1,2],[3]⟩⟩,[(54517,.vote 1 2),(14748,.vote 3 4),(4550,.vote 6 7),(5661,.vote 7 8),(3892,.both 6 7),(6227,.nested 7 8),(10405,.late 3 9)],0x10000000a552065c100000009153fd401000000092b6fe6c100000009b5301ce10000000801bf67c10000000761cf1ee100000006d80ee8c100000006d80ee8c100000005b68d9801000000065b5f80a1000000056e9758610000000352ce3d8100000002cd30c3010000000255ac10a100000000ef112c0100000002cd2eea8100000000ef0e6b0100000000ef121481000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,63],⟨[0,1,2,3],[]⟩⟩,[(1293,.height 6),(2327,.height 8),(83370,.vote 1 2),(7062,.vote 2 3),(3012,.vote 6 7),(1902,.vote 7 8),(1034,.nested 7 8)],0x1000000031ef4788100000002b762cc81000000038686248100000002b762cc8100000002b762cc81000000024fd12081000000024fd1208100000001e83f7481000000021c084a8100000001bbdbee0100000001191c1c8100000000ddedf70100000000b8f713010000000049fc6e0100000000dde6a4010000000049f51b010000000049fc6e01000000000000000,0x400201209048242300780,11⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,95],⟨[0,1],[2]⟩⟩,[(59516,.vote 1 2),(18531,.vote 3 4),(9674,.vote 5 6),(6139,.late 2 8),(6139,.late 2 9)],0x10000000d092033010000000ba9d971010000000a306424810000000a4a92af010000000aed1ecac100000008eb4bed01000000082e9146c1000000078c052b01000000078c052b01000000062cbe690100000005f2329e010000000492ebdc010000000492ebdc01000000036e30e501000000020eea2301000000015f46c201000000020eea2301000000015f46c201000000000000000,0x10000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,95],⟨[0,1,2],[3]⟩⟩,[(60218,.vote 1 2),(19513,.vote 3 4),(9139,.vote 5 6),(5565,.late 3 8),(5565,.late 3 9)],0x10000000a92abb701000000093c814f8100000009543d290100000009e79683410000000815ce9b01000000076ab9674100000006d7600d0100000006d7600d010000000598f17f010000000563df120100000004257084010000000425708401000000031c14630100000001dda5d501000000013e6e8e0100000001dda5d501000000013e6e8e01000000000000000,0x10000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,95],⟨[0,1,2,3],[]⟩⟩,[(1982,.height 7),(1982,.height 8),(88180,.vote 1 2),(3661,.vote 2 3),(4195,.vote 5 6)],0x1000000035295060100000002e12bd20100000003c3fe3a0100000002e12bd20100000002e12bd201000000026fc29e01000000026fc29e0100000001fe596a0100000001eb728c01000000017a095801000000017a095801000000011b87020100000000aa1dce01000000007169340100000000aa1dce010000000071693401000000000000000,0x101008008102040801e00,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,23,31,63,127],⟨[0,1],[2]⟩⟩,[(63083,.vote 1 2),(3206,.vote 2 3),(19335,.vote 3 4),(3363,.vote 7 8),(5506,.late 2 8),(5506,.late 2 9)],0x10000000c3a9dfd010000000aff8fb10100000009236fcb01000000093aeb3a0100000009ccb4a88100000007ffdcee01000000075698108100000006c4cea20100000006c4cea2010000000589c056010000000589c05601000000044eb20a0100000004df050f8100000003a3f6c38100000001d8957201000000013b0e4c01000000013b0e4c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,127],⟨[0,1,2],[3]⟩⟩,[(68182,.vote 1 2),(17388,.vote 3 4),(3911,.vote 7 8),(5260,.late 3 8),(5260,.late 3 9)],0x100000009fe53a40100000008baea020100000008d158dc01000000095c9ed30100000007a45e14010000000702a943010000000677634c010000000677634c01000000054a688401000000054a688401000000041d6dbc0100000004b3eb20010000000386f0580100000001c3782c01000000012cfac801000000012cfac801000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,127],⟨[0,1,2,3],[]⟩⟩,[(1207,.height 7),(404,.height 8),(60847,.vote 1 2),(23468,.vote 2 3),(13653,.vote 3 4),(420,.vote 7 8)],0x10000000165502b01000000013738da010000000165502b010000000109218901000000010921890100000000db0a380100000000db0a380100000000acf2e70100000000acf2e701000000007edb960100000000a163eb0100000000734c9a010000000022acf40100000000171df801000000004510aa01000000000000000,0x7ce6000e660,11⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,191],⟨[0,1],[]⟩⟩,[(3198,.height 8),(22690,.vote 1 2),(26760,.vote 2 3),(30453,.vote 3 4),(6704,.vote 5 6),(10196,.vote 6 7),(1,.both 6 7)],0x100000004a56630b10000000449e756b100000003ee687cb10000000392e9a2b100000003ee687cb100000003376ac8b100000003376ac8b100000002dbebeeb100000002dbea514100000002806d9e810000000224ec9d4100000001c96ed6e1000000016de5f8d100000001126efba100000000b71d274100000000b6fdb40100000000000fb9a1000000000000000,0x2814040000000002808000000005035812055804000a00000,7⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,255],⟨[0,1],[2]⟩⟩,[(54397,.vote 1 2),(26032,.vote 3 4),(2317,.successor 1),(17254,.late 2 9)],0x100000011baab6a01000000100f518f01000000100f3446810000000e63f7b401000000100f42eac10000000cb89dd9010000000cb88f34c10000000b0d43fe010000000b91d86c0100000009a4345a0100000009a4345a0100000007b690480100000007b690480100000005c8ec360100000005c8ec360100000003db482401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,255],⟨[0,1,2],[3]⟩⟩,[(53216,.vote 1 2),(26271,.vote 3 4),(3757,.both 1 2),(1741,.successor 2),(15015,.late 3 9)],0x10000000e2145d7610000000e21258d010000000ca56b4c010000000e214ca5c10000000b29b64f210000000b299fe78100000009addff0010000000a117ede010000000863e9b9010000000863e9b90100000006b654940100000006b65494010000000508bf6f010000000508bf6f01000000035b2a4a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,63,255],⟨[0,1,2,3],[]⟩⟩,[(1343,.height 8),(58743,.vote 1 2),(22991,.vote 2 3),(13175,.vote 3 4),(3748,.vote 6 7)],0x100000001803c42010000000159cfd50100000001803c420100000001336368010000000133636801000000010cf6fb01000000010cf6fb0100000000e68a8e0100000000e68a8e0100000000c01e21010000000099b1b40100000000734547010000000073454701000000004cd8da01000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,23,31,95],⟨[0,1],[]⟩⟩,[(8649,.height 7),(47809,.vote 1 2),(19211,.vote 3 4),(13588,.vote 5 6),(2663,.wait 3 4 3),(5576,.both 5 6),(2503,.successor 6)],0x1000000084c244621000000075bd69e41000000075bd69e4100000006b093d84100000006b52ace01000000055ea54201000000055ea5420100000004b3627c01000000055ea04a0100000004b360150100000002b19aaec1000000020659cb010000000363bc8d41000000015fad4c010000000156832501000000000000000,0x10300004000030100000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,127],⟨[0,1],[]⟩⟩,[(4908,.height 7),(31240,.vote 1 2),(16668,.vote 2 3),(28434,.vote 3 4),(18750,.vote 5 6)],0x100000006089bec01000000057c30a80100000004efc5640100000004635a200100000004efc5640100000003d6eedc0100000003d6eedc01000000034a839801000000034a83980100000002be1854010000000231ad100100000001a541cc0100000001a541cc010000000118d68801000000000000000,0x80c0000000000010100000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,55,2],⟨[0,1],[]⟩⟩,[(21221,.height 7),(52283,.vote 3 4),(7320,.vote 6 7),(177,.wait 3 4 3),(19000,.nested 6 7)],0x100000017a8a8e6e100000014c21937c100000012a2810fc100000011e02051c100000010814d3f010000000ef31372010000000de3475e010000000c111a8c01000000095af7f3210000000934320901000000066e64ad41000000064d28c00100000000953e2181000000007f162e01000000152d3a00e100000012863568c10000000fe3c799c10000000d3645d1010000000a93d8020100000008122c866100000007f67a96010000000565245781000000054efc6401000000000b13f9c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,55,3],⟨[0,1],[]⟩⟩,[(21089,.height 7),(52608,.vote 3 4),(7164,.vote 6 7),(163,.wait 3 4 3),(18976,.nested 6 7)],0x100000016749abea100000014a1685f4100000012827fff4100000011c2fbad41000000106576c8010000000eda5b52010000000dcae722010000000bfbeea0010000000945e0976100000009222bc701000000065db037c1000000063f153c01000000008d4f78810000000078e82601000000128153b4410000000fdf5b15410000000d332ecd010000000a91362e01000000080d688f2100000007f3e768010000000561ac4281000000054d44f001000000000a33a941000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,55,5],⟨[0,1],[]⟩⟩,[(26011,.height 7),(13154,.vote 3 4),(27477,.vote 6 7),(4024,.both 1 2),(10642,.wait 3 4 3),(4320,.successor 4),(14371,.nested 6 7)],0x10000001574c1b7010000001324b989410000001858e7224100000015bed56b0100000010db527f610000000df09380c1000000108aaa4d410000000df095210100000011f14ec8810000000b8fc395c10000000ec68e67810000000937fc7e810000000681218d61000000029a0bd0010000000ca3b1fa410000000b56a62b01000000076f80f541000000062271b1010000000a232b5881000000050ea60dc1000000084570df810000000403e4de81000000029a0f0781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,55,7],⟨[0,1],[]⟩⟩,[(25021,.height 7),(12782,.vote 3 4),(32885,.vote 6 7),(10563,.wait 3 4 3),(5281,.successor 4),(13468,.nested 6 7)],0x100000016a6a149a100000013f71eea4100000013f71eea41000000153fbce4410000000fc45c1b010000000e26b68d010000000e26b68d010000000d807cd7010000001124646de10000000aeb72c4010000000e63321f1100000008ed713e010000000674ba511100000002951166010000000aeb774c4100000005c148a5010000000965303be10000000476c7450100000007ee86a01100000003c34e720100000002951d4141000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,55,9],⟨[0,1],[]⟩⟩,[(3194,.height 6),(3194,.height 7),(22922,.vote 1 2),(26088,.vote 2 3),(31266,.vote 3 4),(13337,.vote 6 7)],0x100000007239f1801000000066cdbfc0100000005b618e00100000004ff55c40100000005b618e001000000044892a801000000044892a8010000000391cf8c0100000003366dfe0100000002db0c7001000000027faae2010000000224495401000000011224aa0100000000b6c31c01000000027faae20100000001c8e7c60100000001c8e7c601000000016d863801000000011224aa0100000000b6c31c01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,23,55,11],⟨[0,1],[]⟩⟩,[(2325,.height 6),(2325,.height 7),(24049,.vote 1 2),(31488,.vote 2 3),(29414,.vote 3 4),(10398,.vote 6 7)],0x10000000532602c0100000004ad568e0100000004284cf00100000003a343520100000004284cf001000000031e39b401000000031e39b40100000002993016010000000256ab4701000000021426780100000001d1a1a901000000018f1cda0100000000c78e6d010000000085099e01000000014c980b01000000010a133c0100000000c78e6d010000000085099e01000000000000000,0x80000,6⟩,
  ⟨⟨[0,0,1,1,7,23,55,13],⟨[0,1],[]⟩⟩,[(1963,.height 6),(3057,.height 7),(24716,.vote 1 2),(26951,.vote 2 3),(28789,.vote 3 4),(14524,.vote 6 7)],0x100000005bb887a01000000052be8e601000000049c495201000000040ca9be01000000049c495201000000037d0a2a01000000037d0a2a0100000002ed6a960100000002b5412501000000025dcb02010000000225a1910100000001ce2b6e01000000010662690100000000aeec46010000000118cf350100000000e0a5c40100000000a87c5301000000007052e201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,55,15],⟨[0,1],[]⟩⟩,[(1739,.height 6),(3092,.height 7),(25150,.vote 1 2),(26773,.vote 2 3),(28657,.vote 3 4),(14589,.vote 6 7)],0x1000000058cdead010000000502a76001000000047870130100000003ee38c60100000004787013010000000364017901000000036401790100000002d9ca2c0100000002a8095b01000000024f92df01000000021dd20e0100000001c55b9201000000010963740100000000b0ecf80100000000c70344010000000095427301000000006381a201000000000000000,0x2008000000000000200400000,6⟩,
  ⟨⟨[0,0,1,1,7,23,55,23],⟨[0,1],[]⟩⟩,[(12026,.height 7),(25942,.vote 1 2),(9726,.vote 2 3),(24167,.vote 3 4),(16650,.vote 6 7),(5744,.wait 3 4 3),(5744,.nested 6 7)],0x10000000c97d59e010000000b4f2ec2010000000953e97a0100000008a02ebc0100000007ec6876010000000684f2fa010000000684f2fa0100000005d1383c010000000942d83e0100000005eae96201000000074594b5010000000469c2c0010000000382b420010000000167757c01000000050c77ca01000000026843ac0100000003c2eeff01000000019ad7c8010000000167810401000000000000000,0x10008000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,55,31],⟨[0,1],[]⟩⟩,[(2322,.height 6),(2322,.height 7),(26597,.vote 1 2),(29421,.vote 2 3),(30869,.vote 3 4),(8469,.vote 6 7)],0x10000000530a8b80100000004abcb0c010000000426ed600100000003a20fb4010000000426ed6001000000031d320801000000031d3208010000000298545c010000000255e58601000000021376b00100000001d107da01000000018e99040100000000c74c82010000000084ddac0100000000c74c82010000000084ddac01000000000000000,0x4080000002080000002,7⟩,
  ⟨⟨[0,0,1,1,7,23,55,55],⟨[0,1],[]⟩⟩,[(1014,.height 6),(3729,.height 7),(26257,.vote 1 2),(32612,.vote 2 3),(32631,.vote 3 4),(3750,.vote 6 7),(8,.wait 3 4 3)],0x1000000059a444001000000051296fa01000000048a9e9f010000000403267201000000048a1e7101000000037b2e1701000000037b2e170100000002f3b5ea01000000026e38f601000000026c78550100000001e6461a0100000001e4c5900100000000d660620100000000d5600601000000003b05e001000000003a0584010000000000802e01000000000000000,0xc000007000,7⟩,
  ⟨⟨[0,0,1,1,7,23,55,63],⟨[0,1],[2]⟩⟩,[(68209,.vote 1 2),(13158,.vote 3 4),(5558,.vote 6 7),(6538,.late 2 7),(6538,.late 2 8)],0x10000000d26f75c010000000bb0dbe0010000000a1ede39010000000a3ac064010000000ae7dd0c8100000008c4a4e80100000007fba61481000000074e896c0100000006937bae0100000005d86df001000000051d60320100000004625274010000000231293a0100000001761b7c0100000001761b7c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,55,63],⟨[0,1,2],[]⟩⟩,[(2309,.height 6),(2309,.height 7),(29107,.vote 1 2),(32056,.vote 2 3),(32482,.vote 3 4),(1738,.vote 6 7)],0x100000004a5192e010000000420f9f001000000039cdab2010000000420f9f0010000000318bb74010000000318bb740100000002949c360100000002528c970100000002107cf80100000001ce6d5901000000018c5dba0100000000c62edd0100000000841f3e0100000000841f3e01000000000000000,0x2400c0,6⟩,
  ⟨⟨[0,0,1,1,7,23,55,119],⟨[0,1],[]⟩⟩,[(6647,.height 7),(26981,.vote 1 2),(33064,.vote 2 3),(30134,.vote 3 4),(3175,.wait 3 4 3)],0x100000006d19bd161000000061bf4ff8100000004f1e7ff41000000048e924f41000000042b30af010000000364854f010000000364854f0100000003012f9f0100000004e312303100000002f8b0540100000003e35f4561000000023a843f0100000002d3d358d1000000017c582a0100000000c6b75041000000000000000,0x220000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,55,127],⟨[0,1],[]⟩⟩,[(6332,.height 7),(24813,.vote 1 2),(31021,.vote 2 3),(37833,.vote 3 4)],0x10000000713998801000000065e70940100000005a947a00100000004f41eac0100000005a947a001000000043ef5b801000000043ef5b8010000000389ccc4010000000389ccc40100000002d4a3d00100000002d4a3d001000000021f7adc01000000021f7adc01000000016a51e801000000000000000,0x9000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,63,2],⟨[0,1],[]⟩⟩,[(19395,.height 7),(59253,.vote 3 4),(3710,.vote 6 7),(17641,.nested 6 7)],0x100000015acf43a010000001303e15e41000000110b2ad341000000105ace82810000000f1f5c6ba10000000db1bba6c10000000cb56061410000000b08a8cb010000000b08a8cb01000000085f95ef41000000085f95ef4100000005b683138100000000645d5c0100000013b7216e0100000011403d40410000000ec95912810000000c5274e4c100000009db90b70100000009db90b7010000000764ac89410000000764ac894100000004edc85b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,63,3],⟨[0,1],[]⟩⟩,[(21840,.height 7),(28102,.vote 3 4),(40352,.vote 6 7),(9706,.nested 6 7)],0x100000017dda0f10100000015b2343881000000149c835a8100000012fbef1101000000124e6086410000001045a9e9810000000fbad17a810000000d8f64c2010000000d8f64c2010000000ad91f9a810000000ad91f9a810000000822da730100000002b6502401000000097dcb96810000000822ae810100000006c7916b81000000056c745601000000056c7456010000000411574081000000041157408100000002b63a2b01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,63,5],⟨[0,1],[]⟩⟩,[(20971,.height 7),(30726,.vote 3 4),(38983,.vote 6 7),(9320,.nested 6 7)],0x100000016228ac40100000013ca8e930100000014d5344b01000000123a8eac010000001193e719010000000f1a9631010000000f9fe90d010000000d05436e010000000d05436e010000000a6a9dcf010000000a6a9dcf0100000007cff83001000000029aacf201000000091d2a0a0100000007cfdae40100000006828bbe0100000005353c980100000005353c980100000003e7ed720100000003e7ed7201000000029a9e4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,63,7],⟨[0,1],[]⟩⟩,[(8925,.height 7),(60568,.vote 1 2),(22084,.vote 3 4),(238,.vote 6 7),(8186,.nested 6 7)],0x100000008d4b5748100000007d55ccd8100000007d55ccd810000000785ab310100000007d55ccd8100000005d6ab7f8100000005d6ab7f810000000511dfdc010000000511dfdc0100000003d7fa318100000003d7fa3181000000029e148701000000002a49320100000006dc86690100000004930446010000000493044601000000036e433481000000036e4334810000000249822301000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,23,63,9],⟨[0,1],[]⟩⟩,[(5329,.height 7),(29159,.vote 1 2),(20597,.vote 2 3),(29272,.vote 3 4),(13275,.vote 6 7),(2368,.nested 6 7)],0x100000006495aa10100000005b0e3de010000000520e51301000000047ff65801000000054b3ceb0100000003f86f850100000003f86f8501000000034f08d2010000000324b0fa0100000002a5a21f010000000283c23f0100000001fc3b6c0100000000a96e06010000000250cdd00100000001a76e700100000001a76e70010000000152bec00100000000fe0f100100000000a95f6001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,63,11],⟨[0,1],[]⟩⟩,[(3559,.height 7),(21515,.vote 1 2),(32354,.vote 2 3),(31370,.vote 3 4),(9620,.vote 6 7),(1582,.nested 6 7)],0x10000000432cced0100000003ccfa0801000000035bd668810000000301543e01000000037277dd8100000002a6d213810000000290309e810000000235ae7401000000021964a1c100000001c48ad48100000001ade95f81000000015367350100000000711ff601000000011ae2368100000000e24e920100000000a9baed810000000071274901000000000000000,0x800000,7⟩,
  ⟨⟨[0,0,1,1,7,23,63,13],⟨[0,1],[]⟩⟩,[(4161,.height 7),(23065,.vote 1 2),(26990,.vote 2 3),(31374,.vote 3 4),(12918,.vote 6 7),(1492,.nested 6 7)],0x100000004f2d51501000000047bc90201000000040a12e681000000038db0dc0100000003fa110001000000030bf8da01000000032150b801000000029f98b6010000000284eae081000000021de0b401000000020888d601000000019c28b2010000000098b8ae01000000010aca570100000000d56eac0100000000a0130101000000006ab75601000000000000000,0x8000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,63,15],⟨[0,1],[]⟩⟩,[(182793,.height 7),(1119316,.vote 1 2),(1285118,.vote 2 3),(1504992,.vote 3 4),(901902,.vote 6 7),(5879,.nested 6 7)],0x1000000e00f0c0401000000cba14c1901000000b7097f68c1000000a2c5cc4301000000b7097f68c10000008e2dff92c10000008e2dff92c100000079ea4c6d0100000079812c7fe100000065527fbcc100000064fe66324100000050bab30c81000000278b19ac010000000348ff69010000000276bf8ec100000001a47fb481000000000000000,0x7fffffffffffffa100000003ffffffffde07fffffffdff87fffffffffffffeff080000004002fffffffe0fffffffff4000001fefffffe1fffffffffde000002df7efefefefefefefefdfbefbddda7ffffffffff0ffffffffff807ffffffffff7ff077e0000,86⟩,
  ⟨⟨[0,0,1,1,7,23,63,23],⟨[0,1],[]⟩⟩,[(9740,.height 7),(11435,.vote 1 2),(23621,.vote 2 3),(36329,.vote 3 4),(14546,.vote 6 7),(4329,.nested 6 7)],0x10000000b3f84fb810000000a28db1781000000091231338100000007fb874f81000000091231338100000006e4dd6b8100000006e4dd6b8100000005ce338781000000060c20cd0100000004d680464100000004d680464100000003a0dfbf8100000001359eb201000000026b44b70100000001d073894100000001d07389410000000135a25b81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,63,31],⟨[0,1],[]⟩⟩,[(3973,.height 7),(23875,.vote 1 2),(27458,.vote 2 3),(30207,.vote 3 4),(14486,.vote 6 7)],0x100000004e25a55010000000470af360100000003ff041701000000038d58f80100000003ff041701000000031badd901000000031badd90100000002aa02ba0100000002aa02ba010000000238579b010000000238579b0100000001c6ac7c0100000000e3563e0100000000000000010000000000000001000000000000000,0x80200000000000020080000,6⟩,
  ⟨⟨[0,0,1,1,7,23,63,55],⟨[0,1],[2]⟩⟩,[(59682,.vote 1 2),(10562,.vote 3 4),(10834,.vote 6 7),(5822,.nested 6 7),(13100,.late 2 8)],0x10000000d8071da810000000c09a696810000000a76ec0d810000000a92db52810000000b40495201000000091c100e810000000852b2ca0100000007a544ca8100000007ba16fdc1000000062e7986810000000681c2538100000004e152a90100000001a07354010000000270a2018100000001a06c0101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,63,55],⟨[0,1,2],[]⟩⟩,[(3134,.height 6),(1304,.height 7),(29395,.vote 1 2),(32834,.vote 2 3),(33332,.vote 3 4)],0x1000000043743810100000003b84a9f01000000033951bd0100000003b84a9f0100000002ba58db0100000002ba58db01000000023b5ff901000000023926260100000001bc67170100000001b8b16201000000013d6e3501000000004a9d9001000000010cfe4e0100000000b3543401000000000000000,0x400c0,6⟩,
  ⟨⟨[0,0,1,1,7,23,63,63],⟨[0,1],[2]⟩⟩,[(55941,.vote 1 2),(4299,.vote 2 3),(15026,.vote 3 4),(9375,.vote 6 7),(4726,.nested 6 7),(10633,.late 2 8)],0x10000000badff74010000000a7dc90901000000087e67dac100000008951464810000000921d955210000000764ddf98100000006c16c7f210000000634a78e810000000634a78e810000000504712381000000050471238100000003f60849010000000152005201000000015207a501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,63,63],⟨[0,1,2],[3]⟩⟩,[(67293,.vote 1 2),(13208,.vote 3 4),(3979,.vote 6 7),(4775,.nested 6 7),(10744,.late 3 8)],0x100000009df67136100000008951a896100000008ac03ab61000000093a40ce610000000778a0436100000006d379fe6100000006453cdb6100000006453cdb610000000511d973610000000511d9736100000004009d54a100000001558c8601000000015588dc81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,63,63],⟨[0,1,2,3],[]⟩⟩,[(1855,.height 6),(1855,.height 7),(65068,.vote 1 2),(16315,.vote 2 3),(11973,.vote 3 4),(2934,.vote 6 7)],0x1000000035126d00100000002e701f601000000035126d001000000027cdd1c01000000027cdd1c010000000212b842010000000212b8420100000001a893680100000001a8936801000000013e6e8e01000000006a24da01000000006a24da01000000000000000,0x40,6⟩,
  ⟨⟨[0,0,1,1,7,23,63,127],⟨[0,1],[2]⟩⟩,[(59339,.vote 1 2),(7342,.vote 2 3),(19737,.vote 3 4),(1608,.successor 1),(11974,.late 2 8)],0x10000000c1fc08c010000000af72db20100000009ce88cf8100000008a607fe0100000009ce91d3c1000000077d752401000000077d6c1fc10000000654e24a0100000006b0e4fa01000000055a50c801000000055a50c8010000000403bc960100000002ad286401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,63,127],⟨[0,1,2],[3]⟩⟩,[(67381,.vote 1 2),(16491,.vote 3 4),(2954,.both 1 2),(1369,.successor 2),(11806,.late 3 8)],0x100000009ca6c065100000009ca4ccf01000000089fbcaa0100000009ca72f4810000000775322f4100000007751c6e01000000064a86ec010000000698dca201000000054716e801000000054716e80100000003f5512e0100000002a38b7401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,23,63,127],⟨[0,1,2,3],[]⟩⟩,[(3387,.height 7),(69174,.vote 1 2),(16084,.vote 2 3),(11354,.vote 3 4)],0x1000000030739080100000002a651e701000000030739080100000002456ac60100000002456ac60100000001e483a50100000001e483a50100000001839c840100000001839c84010000000122b5630100000000c1ce4201000000000000000,0x40,6⟩,
  ⟨⟨[0,0,1,1,7,31,2],⟨[0,1],[]⟩⟩,[(7026,.height 6),(10339,.vote 1 2),(44950,.vote 2 3),(36848,.vote 5 6),(837,.nested 5 6)],0x1000000070b270e41000000063c268081000000055f2de601000000049e25650100000006302d5101000000049e25650100000004922c358100000003cf24d74100000003cf24d74100000003002449810000000162232e0100000000d188bf4100000000b399c8810000000077bbdb010000000077bbdb010000000059cce4410000000059cce441000000003bdded81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,3,2],⟨[0,1],[]⟩⟩,[(22539,.height 7),(36622,.vote 5 6),(20148,.vote 6 7),(7390,.nested 5 6),(13302,.nested 6 7)],0x1000000185d07b00100000015ade5ed010000001454902a0100000012950d2d01000000143be5778100000012950d2d01000000116d0ccf010000000f7c346d010000000f7c346d010000000c635bad010000000631aa2d01000000094a8de9810000000842447101000000084244710100000006e1ded18100000006e1ded18100000005296632c100000002108b9e010000000e0a4d9a010000000c6371a6010000000a52deb5010000000a52deb50100000008424bc40100000008424bc4010000000631b8d301000000021092f10100000005296f5a81000000042125e201000000042125e2010000000318dc69810000000318dc6981000000021092f101000000000000000,0x600000,5⟩,
  ⟨⟨[0,0,1,1,7,31,3,3],⟨[0,1],[]⟩⟩,[(22058,.height 7),(37173,.vote 5 6),(20519,.vote 6 7),(7232,.nested 5 6),(13018,.nested 6 7)],0x1000000171db61501000000153777528100000013e581fd01000000122f8ad90100000013cd5e2dc1000000122f8ad901000000110ddd22010000000f279e5f810000000f279e5f810000000c1fb1e601000000060fd8f3010000000917ba70010000000815178001000000081517800100000006bc3e400100000006bc3e4001000000050d2eb001000000020545e0010000000c1fbce2810000000a1a7359010000000a1a735901000000081529cf81000000081529cf81000000060fe0460100000002054d3301000000050d2eb001000000040a8bc001000000040a8bc0010000000307e8d0010000000307e8d001000000020545e001000000000000000,0xe00000,6⟩,
  ⟨⟨[0,0,1,1,7,31,3,5],⟨[0,1],[]⟩⟩,[(18644,.height 7),(43046,.vote 5 6),(20227,.vote 6 7),(5841,.nested 5 6),(12243,.both 6 7)],0x100000012b888e9e100000010e6a6251100000010852ab3510000000eb00b252100000010398cc4b10000000e7c8d98410000000e28ff36c10000000c3d5dab810000000c3d5dab8100000009cab031e100000004e5553ea100000007f56169b1000000068719e96100000006ded94a61000000057091ca11000000057091ca1100000004146ca0f100000001a1c232e1000000092d40ce6100000008290259a100000007a1f66b41000000068735f971000000068735f97100000004e569994100000001a1d0d8e100000003438fcf010000000272abdb410000000272abdb4100000001a1c7e781000000000000000,0x3c000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,3,7],⟨[0,1],[]⟩⟩,[(18478,.height 7),(43558,.vote 5 6),(20041,.vote 6 7),(5789,.nested 5 6),(12134,.both 6 7)],0x1000000128ddcfec100000010c02027610000001023f951410000000e8e90a1410000001007cf3d910000000e5b886f810000000dd5b04a410000000c21778bc10000000c21778bc100000009b45e764100000004da2c4b4100000007e33dc621000000067839264100000006cf30554100000005642bb56100000005642bb561000000040b200c11000000019e09e1c10000000816691a41000000067854f5a1000000067854f5a100000004da40d101000000019e1887c1000000033c1f8301000000026d17a241000000026d17a241000000019e0fc181000000000000000,0xf000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,3,9],⟨[0,1],[]⟩⟩,[(403,.height 6),(17829,.height 7),(40926,.vote 5 6),(17319,.vote 6 7),(6268,.nested 2 3),(5695,.nested 5 6),(11560,.both 6 7)],0x100000011f8af4b01000000105cf023c10000000dba20fe010000000c54bda8c100000012429add610000001012286a010000000dcfc000810000000beedcb3c10000000a57961ac1000000098be37f8100000004c5f11701000000081dd065e100000005178bcc4100000008889f97b1000000054dc93cc100000003fa66122100000003fa56c3610000000197553f010000000b199b41e100000009b4d36e0100000007726b0481000000065d32574100000004c5e3c281000000019746990100000004eeffa301000000026301d8c10000000197569081000000000000000,0x380000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,3,11],⟨[0,1],[]⟩⟩,[(17803,.height 7),(41168,.vote 5 6),(17650,.vote 6 7),(6113,.nested 2 3),(5577,.nested 5 6),(11690,.both 6 7)],0x10000001195b3e38100000010048cee210000000d67d01aa10000000c13c728f100000011a0c7d6a10000000fbbb49a410000000d545c54c10000000bb01136c10000000a211d28810000000959aa32c100000004acdc2ac100000007f0dea79100000004fc8610e100000008597113b10000000531be452100000003e54966d100000003e5507831000000018ef40e41000000097fe46141000000063bbb04e100000004acce0801000000018ef40e4100000004d3083681000000025658e141000000018ee5eb81000000000000000,0x1c00000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,3,13],⟨[0,1],[]⟩⟩,[(16707,.height 7),(41547,.vote 5 6),(19804,.vote 6 7),(5736,.nested 2 3),(5234,.nested 5 6),(10971,.both 6 7)],0x10000001078d9e8f10000000f0064e0610000000c9c4099010000000b5574bcc1000000108addc2110000000e958857410000000cb06390410000000af7d594c100000009817a1ae100000008c644146100000004632113a10000000773b9762100000004adf5f43100000007c25cd0e100000004dfdf1e5100000003a7e80fa100000003a7e7191100000001765b79e100000006d6f5a8c100000005d9956a31000000046331a6c100000001766a1fe100000002318c1a8100000001765d6701000000000000000,0x380000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,31,3,15],⟨[0,1],[]⟩⟩,[(16556,.height 7),(47088,.vote 5 6),(20298,.vote 6 7),(5187,.nested 5 6),(10871,.both 6 7)],0x10000001088f746b10000000eeb4160a10000000e5f5905710000000cd1d061610000000e5cf970510000000cdd3e79410000000c6552bd610000000ade7907010000000ab0c0a7a100000008b1fb35610000000458ff9221000000077fe2cf11000000062994f6310000000619fda7e100000004d4b3415100000004e4d15561000000039f86eed1000000017304bd6100000005cbe870310000000458ecfd410000000172f61761000000022c8135c1000000017300ce81000000000000000,0x1e00000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,3,23],⟨[0,1],[]⟩⟩,[(15207,.height 7),(50301,.vote 5 6),(19741,.vote 6 7),(4764,.nested 5 6),(9986,.both 6 7)],0x10000000f290b65c10000000dad0ae9610000000d2c8975410000000bc66491b10000000d1c5bb7f10000000bbbe4afe10000000b4dbedea100000009d1be624100000009fbbde98100000007fc97d84100000003fe4bb5c100000006eec5d9e100000005a8e3a22100000005be5d4171000000047e9dc971000000046fd2d8e10000000353de15110000000154bf0541000000055321572100000003fe5ac8810000000154cdab4100000001ff1f2b010000000154bf7201000000000000000,0x7800000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,3,31],⟨[0,1],[]⟩⟩,[(13747,.height 7),(190,.vote 2 3),(49227,.vote 5 6),(18782,.vote 6 7),(4720,.nested 2 3),(4307,.nested 5 6),(9027,.both 6 7)],0x10000000d868638d10000000c50c49f810000000a4d4a9b910000000949e434d10000000d801d76410000000bed17c4d10000000a37ea457100000008e066182100000007d2517821000000073849b4e1000000039c22e8a10000000621d4f74100000003dfb0d0c10000000682e460c10000000410388581000000030223e581000000030221f3b100000001340ba2e1000000039c26cc4100000001340ba2e100000001340f8681000000000000000,0x78000000020000000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,3,63],⟨[0,1],[]⟩⟩,[(5117,.height 6),(5117,.height 7),(23942,.vote 2 3),(48146,.vote 5 6),(17678,.vote 6 7)],0x10000000b6ff88c010000000a4b2c7e010000000926607001000000080194620100000009266070010000000801946201000000080194620100000006dcc8540100000006dcc8540100000005b7fc4601000000036e642a010000000400ca310100000002dbfe230100000002dbfe23010000000249981c010000000249981c0100000001b73215010000000124cc0e010000000124cc0e01000000000000000,0xe0000200200000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,3,67],⟨[0,1],[]⟩⟩,[(33725,.height 7),(49530,.nested 5 6),(16745,.successor 6)],0x100000025be3f2801000000253ab60f810000001da23da3010000001e347c9a010000001d17599b410000001e347c9a0100000017b1cc3d01000000172e432481000000172e432481000000102809af01000000021b96c4010000002fb8ecf5810000002710222e010000002710222e010000001e3f0040810000001e3f004081000000156dde530100000003cb9a78010000002298a777810000001bad52c6010000001bad52c60100000014c1fe148100000014c1fe14810000000dd6a96301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,3,71],⟨[0,1],[]⟩⟩,[(33385,.height 7),(49535,.nested 5 6),(17080,.successor 6)],0x100000025967a7e0100000025264a66410000001d775f84010000001e202c68010000001ceae106210000001e202c6801000000178a3e8181000000171a0e69c1000000171a0e69c10000001013f06b810000000207b46f010000002f5afa0e41000000269cfa3301000000269cfa33010000001ddefa57c10000001ddefa57c10000001520fa7c8100000003a4fac6010000001bae09e10100000014c28768c100000014c28768c10000000dd704f081000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,3,75],⟨[0,1],[]⟩⟩,[(32872,.height 7),(49542,.nested 5 6),(17586,.successor 6)],0x1000000255a919401000000250795ae810000001d36c56e010000001e019e24010000001ca7db20410000001e019e2401000000174ea27f0100000016fba6998100000016fba699810000000ff5af0f0100000001e9bffa010000002e9026d68100000025ef0e460100000025ef0e46010000001d4df5b5810000001d4df5b58100000014acdd2501000000036aac04010000001baf0a3a0100000014c347ab810000000dd7851d01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,3,79],⟨[0,1],[]⟩⟩,[(32669,.height 7),(49545,.nested 5 6),(17787,.successor 6)],0x10000002542f7190100000024fb8fadc10000001d1d478d010000001df5a14b010000001c8d66f8610000001df5a14b0100000017371a538100000016efb2e84100000016efb2e8410000000fe9c4858100000001dde7c0010000002e3fc746c100000025aa223b0100000025aa223b010000001d147d2f410000001d147d2f41000000147ed8238100000003538e0c0100000014c39a11410000000dd7bc0b81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,3,87],⟨[0,1],[]⟩⟩,[(32282,.height 7),(49550,.nested 5 6),(18168,.successor 6)],0x10000002515acdc0100000024e44798810000001cec7ae0010000001dde7c00010000001c5ac7ae410000001dde7c0001000000170a15ab0100000016d8b0678100000016d8b067810000000fd2e4cf0100000001c74d9e010000002da6dd2881000000252703560100000025270356010000001ca72983810000001ca729838100000014274fb10100000003279c0c0100000014c42365810000000dd8179901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,3,95],⟨[0,1],[]⟩⟩,[(31842,.height 7),(49556,.nested 5 6),(18602,.successor 6)],0x100000024e24a900100000024c9f1a7010000001cb5124e010000001dc44704010000001c214b7e810000001dc447040100000016d6f54a0100000016be9c610100000016be9c61010000000fb8f1be0100000001ad9c78010000002cf8e63f010000002491d6dc010000002491d6dc010000001c2ac779010000001c2ac7790100000013c3b8160100000002f59950010000000dd8857601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,3,127],⟨[0,1],[]⟩⟩,[(31757,.height 7),(49592,.nested 5 6),(18651,.successor 6)],0x100000024d2624c0100000024be20c0010000001ca56231010000001db93bde010000001c115494810000001db93bde0100000016c898880100000016b456fc0100000016b456fc010000000faf721a0100000001a5a856010000002b6d88de01000000230905560100000023090556010000001aa481ce010000001aa481ce01000000123ffe460100000002edee6c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5,2],⟨[0,1],[]⟩⟩,[(18137,.height 7),(36364,.vote 5 6),(27908,.vote 6 7),(5682,.nested 5 6),(11909,.both 6 7)],0x1000000123224a2410000001012324e310000001071066db10000000e49d402e10000000fc8a45e710000000dc675f5c10000000e17be10c10000000be832a8410000000be832a8410000000986914da100000004c34e986100000007be0685910000000659adff2100000006af1c1d21000000054ac396b1000000054ac396b100000003f8142d610000000196746a210000000a41de8fa100000008ed2670a100000007f0025a61000000076ca44d4100000006599b34d100000006599b34d100000004c3340f41000000019665c421000000032cd10e0100000002619cca8100000002619cca810000000196688701000000000000000,0x1c0000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,31,5,3],⟨[0,1],[]⟩⟩,[(17866,.height 7),(42598,.vote 5 6),(22207,.vote 6 7),(5597,.nested 5 6),(11732,.both 6 7)],0x100000011bb2df8810000000fd4b32ac100000010321c21810000000e132674810000000f8c3d43210000000d91be40810000000de1cf14010000000bbaa02c410000000bbaa02c41000000096219e40100000004b10d538100000007a04e6b81000000064151490100000006956c0c0100000005366ee98100000005366ee98100000003e8d34781000000019054e48100000008cb35268100000007d1d2e28100000007506aae810000000641770c810000000641770c8100000004b11b36810000000190638a810000000320a8430100000002587e324100000002587e32410000000190542181000000000000000,0x7800000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,5,5],⟨[0,1],[]⟩⟩,[(21257,.height 7),(31045,.vote 5 6),(15638,.vote 6 7),(12545,.wait 1 2 1),(6970,.nested 5 6),(12545,.nested 6 7)],0x1000000108d3b72010000000f93fada0100000018063e6521000000118678608100000012a5249fc10000000da179aa010000001497a226410000000e9ab86d410000000e9ab86d410000000baef87a0100000005d77893810000000d15737db100000007ca1ab9010000000b7bb54991000000067dbc0d81000000067dbc0d8100000004de4c1fc100000001f28130010000000f42f90d2100000009bc73a0810000000ccd9d664100000007c9f4454100000007c9f4454100000005d774ea0100000001f276338100000008725b58e100000003e511060100000006f63acbc100000002ebccc48100000002ebccc48100000001f2888301000000000000000,0xc000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,5,7],⟨[0,1],[]⟩⟩,[(17038,.height 7),(41251,.vote 5 6),(21627,.vote 6 7),(3557,.both 1 2),(5338,.nested 5 6),(11188,.both 6 7)],0x10000000f802fe2410000000e05f8ee510000001070ddc3110000000d6c28a1810000000eed67afb10000000c051e21a10000000e179921210000000b2f76bf810000000b2f76bf8100000008f2c4dd810000000479611981000000082070fee100000005f73421810000000721e687a100000004f8a9aa4100000004f8a9aa4100000003ba7eea61000000017dcb08810000000774fc7f8100000005f73021c100000005f73021c1000000047963c401000000017dcb088100000002fb9b6601000000023cb48c81000000023cb48c81000000017dcdb301000000000000000,0xf00000000004000,7⟩,
  ⟨⟨[0,0,1,1,7,31,5,9],⟨[0,1],[]⟩⟩,[(16302,.height 7),(39328,.vote 5 6),(18640,.vote 6 7),(4663,.both 1 2),(5255,.gap 1 3),(5107,.nested 5 6),(10705,.both 6 7)],0x10000000bf7c8d0410000000b4af13bf10000000fa2164ac10000000b27958cd10000001010fad4810000000b6a714ba10000000f22da33c10000000ab3c64681000000095a0f16e1000000088fd204a10000000447e980e100000008312cad3100000004a862e3d100000008774e349100000004c19c06b100000003a4c66a1100000003913524a1000000016d48f3a1000000096dc37be100000005b54d7d21000000096db6654100000005b546f1d10000000447f729c1000000016d5799a10000000525af98610000000223ebf1c1000000016d47f681000000000000000,0xf000000010000800000,7⟩,
  ⟨⟨[0,0,1,1,7,31,5,11],⟨[0,1],[]⟩⟩,[(14793,.height 7),(11353,.vote 1 2),(38814,.vote 5 6),(20692,.vote 6 7),(4634,.nested 5 6),(9713,.both 6 7)],0x10000000e859f5e010000000cde6433010000000d549462210000000b745fd7510000000e8ac25cc10000000b3c4c06c10000000b7e963dc100000009b635f741000000098d5c5da100000007c4fc172100000003e28856e100000006b35dae71000000058186d79100000005739790a10000000450f3cbf1000000045f5d3071000000033cb96bc1000000014b87a9a1000000060e2d6041000000052ddb259100000003e2651a41000000014b7903a100000001f12c9c81000000014b731301000000000000000,0x780000000040004000,7⟩,
  ⟨⟨[0,0,1,1,7,31,5,13],⟨[0,1],[]⟩⟩,[(11830,.height 6),(6572,.height 7),(24178,.vote 1 2),(25695,.vote 5 6),(14635,.vote 6 7),(11830,.both 1 2),(5258,.nested 5 6)],0x10000000cc71baca10000000c23f55a8100000012bc68f1e10000000d38886e010000000efaa142410000000a7a26eec1000000100f3455c10000000b047078810000000b0470788100000008d058830100000004682898010000000b615444a10000000676b2c8810000000940ca9ad100000004e58fdd8100000005243c2d4100000003ac2afbc100000001780d88010000000a2efe35c100000005e0411c8100000004682feb0100000001780d880100000005c6d59dc100000002341f4881000000017814db01000000000000000,0x70000400060000,6⟩,
  ⟨⟨[0,0,1,1,7,31,5,15],⟨[0,1],[]⟩⟩,[(15266,.height 7),(8847,.vote 1 2),(36017,.vote 5 6),(15775,.vote 6 7),(9288,.both 1 2),(4783,.nested 5 6),(10025,.both 6 7)],0x10000000b963f77210000000afebf4ba1000000105b3f6d610000000bd21097910000000d394600a100000009819eeaa10000000e1721adc10000000a05a1838100000009db77fee100000008047e89a100000004023895e1000000098fad3a8100000005ae90d45100000007dab8f4210000000474471a3100000004831eccd1000000035733a7e100000001560dfaa1000000055870965100000004025499c100000001561ca0a100000002012904c100000001561b5881000000000000000,0x700000400020000,6⟩,
  ⟨⟨[0,0,1,1,7,31,5,23],⟨[0,1],[]⟩⟩,[(14179,.height 7),(9855,.vote 1 2),(36256,.vote 5 6),(17331,.vote 6 7),(8626,.both 1 2),(4442,.nested 5 6),(9310,.both 6 7)],0x10000000aaf9ce1410000000a22e120e10000000f2a9249410000000afaa5f5510000000c34bdd22100000008c0db15a10000000d02b8b9610000000927d88941000000094f003e01000000077268e4c100000003b93a324100000008aaa91a2100000005470fad61000000076cf487110000000430ee7d5100000004231f69a1000000031a58ff31000000013dc2f2c100000004f6d5ec6100000003b9200c81000000013db44cc100000001dc932c81000000013db77301000000000000000,0x7000002000200000,6⟩,
  ⟨⟨[0,0,1,1,7,31,5,31],⟨[0,1],[]⟩⟩,[(9797,.height 6),(5443,.height 7),(33914,.vote 1 2),(25651,.vote 5 6),(11044,.vote 6 7),(9797,.both 1 2),(4354,.nested 5 6)],0x10000000a951c05310000000a0dfc51410000000f84411c510000000af3005c010000000c67c7196100000008ad54d5210000000d4ccb2421000000091fd6da81000000091fd6da81000000074cad590100000003a65a5601000000096efe0d91000000057977064100000007d341ce610000000442073dc10000000442073dc1000000030a977541000000013773720100000003a6530301000000013773720100000001376c1f01000000000000000,0x1c0001800070002000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,31,5,63],⟨[0,1],[]⟩⟩,[(5727,.height 6),(5727,.height 7),(25389,.vote 1 2),(40250,.vote 5 6),(17181,.vote 6 7),(5727,.both 1 2)],0x1000000097333c44100000008db64fb710000000bd8080d7100000008f5e936010000000a85dee92100000007c64ba4610000000a55b2d86100000007ae359c0100000007ae359c01000000066682020100000003d71ace010000000571860b71000000033341010100000004930aa361000000028f673401000000028f67340100000001eb8d67010000000147b39a010000000147b39a01000000000000000,0x60000000100000018000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,5,69],⟨[0,1],[]⟩⟩,[(33598,.height 7),(49593,.nested 5 6),(16809,.successor 6)],0x1000000214abad9010000001d897bbf0100000025274715c10000001e2267b2010000001cfe365d61000000179b271e810000001e2267b201000000171d884e41000000171d884e410000001018a8ea81000000020eea23010000002fb02297c100000026f85bc10100000026f85bc1010000001e2a6ff8410000001e2a6ff841000000155c842f8100000003c0ac9e0100000022a3eb60c10000001bb655e7010000001bb655e70100000014c8c06d4100000014c8c06d410000000ddb2af381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5,71],⟨[0,1],[]⟩⟩,[(33325,.height 7),(49597,.nested 5 6),(17079,.successor 6)],0x100000021209b28010000001d672b910100000025170e40c10000001e123d83010000001cda9b5fe1000000177b7b35810000001e123d8301000000170d6cc541000000170d6cc54100000010089c078100000001fefa8c010000002f5a3f49c1000000269bb7ef01000000269bb7ef010000001ddd3094410000001ddd309441000000151ea9398100000003a19a84010000001bb6e8630100000014c92e4a4100000014c92e4a410000000ddb743181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5,77],⟨[0,1],[]⟩⟩,[(32775,.height 7),(49604,.nested 5 6),(17621,.successor 6)],0x100000020cb9394010000001d21e04f0100000024f60f99010000001df16ca2010000001c92b85c01000000173b8d3e010000001df16ca20100000016ecc9ab0100000016ecc9ab010000000fe826b40100000001dee0c6010000002e80cd650100000025e144000100000025e14400010000001d41ba9b010000001d41ba9b0100000014a231360100000003631e6c010000001bb7e8bc0100000014c9ee8d010000000ddbf45e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5,79],⟨[0,1],[]⟩⟩,[(32611,.height 7),(49606,.nested 5 6),(17783,.successor 6)],0x100000020b24416010000001d0d41fd0100000024ec4a60810000001de7b266010000001c7d53acc1000000172886a3010000001de7b2660100000016e31a6b8100000016e31a6b810000000fde82710100000001d5527c010000002e3fdf148100000025a997120100000025a99712010000001d134f0f810000001d134f0f81000000147d070d01000000035077080100000014ca257b810000000ddc18fd01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5,87],⟨[0,1],[]⟩⟩,[(32268,.height 7),(49611,.nested 5 6),(18121,.successor 6)],0x1000000207d368b010000001ce204a70100000024d7b2c5410000001dd33642010000001c507837210000001700a103810000001dd336420100000016ceb9bec100000016ceb9bec10000000fca3d3b8100000001c14435010000002db86169410000002535676b010000002535676b010000001cb26d6cc10000001cb26d6cc1000000142f736e8100000003297f720100000014caaecfc10000000ddc748a81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5,95],⟨[0,1],[]⟩⟩,[(31827,.height 7),(49617,.nested 5 6),(18556,.successor 6)],0x100000020391041010000001caa7c580100000024bd4e2dc10000001db8f2a0010000001c16db11e100000016cd6356810000001db8f2a00100000016b497124100000016b49712410000000fb03b848100000001a78469010000002d0a03f5c1000000249fe30d01000000249fe30d010000001c35c224410000001c35c2244100000013cba13b8100000002f75f6a010000000ddce26781000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,5,127],⟨[0,1],[]⟩⟩,[(31947,.height 7),(49652,.nested 5 6),(18401,.successor 6)],0x100000020465e04010000001cb45b330100000024bd69a5010000001db9ce5a010000001c216c740100000016d69d66010000001db9ce5a0100000016b6330f0100000016b6330f010000000fb297c40100000001ab612e010000002bc3cb630100000023508be20100000023508be2010000001add4c61010000001add4c6101000000126a0ce00100000003071bbc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,7,2],⟨[0,1],[]⟩⟩,[(20964,.height 7),(36565,.vote 5 6),(23225,.vote 6 7),(6873,.nested 5 6),(12372,.nested 6 7)],0x10000001667aa140100000013b763590100000012e8e876010000001148a8670100000012b962ef0100000010e656b98100000010355b1b810000000e6738d5410000000e6738d5410000000b85c9438100000005c2ea200100000007ae6c8a810000000666b71bc10000000666b71bc100000004cd0ab46100000001eba360010000000ccd7934010000000b13042901000000099a1ae7010000000937c9398100000007ae7d054100000007ae7d054100000005c2df238100000001eba3600100000003d730c70100000002e164954100000002e164954100000001eb986381000000000000000,0xe00000,6⟩,
  ⟨⟨[0,0,1,1,7,31,7,3],⟨[0,1],[]⟩⟩,[(20381,.height 7),(37070,.vote 5 6),(23838,.vote 6 7),(6682,.nested 5 6),(12028,.nested 6 7)],0x1000000151c174401000000132b044a01000000126247210100000010cd9af001000000123413bc81000000106e04b9010000000fc1f4df010000000e00ad00810000000e00ad00810000000b33bf11010000000599e332010000000777c39f01000000063927e681000000063927e68100000004aaded74100000001ddf666010000000ac42f7f010000000955c1580100000008f62b21010000000777ce9b810000000777ce9b810000000599dbdf0100000001ddf6660100000003bbde260100000002cce69c8100000002cce69c8100000001ddef1301000000000000000,0xe000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,7,5],⟨[0,1],[]⟩⟩,[(19389,.height 7),(36941,.vote 5 6),(25871,.vote 6 7),(6357,.nested 5 6),(11442,.nested 6 7)],0x100000013a7f04501000000117d36fe01000000123c2c7d810000000ffc3c4e0100000011514329410000000efd9e6b810000000fa14c46810000000d523415c10000000d523415c10000000aa82bdd8100000005541b6d01000000071acb928100000005ebb0f7c100000005ebb0f7c10000000470c6196100000001c6bb22010000000a3de2648100000008e14fc60100000008865fbe81000000071aa51ec1000000071aa51ec10000000553fa778100000001c6a52901000000038d604b0100000002aa08384100000002aa08384100000001c6b02581000000000000000,0x7000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,31,7,7],⟨[0,1],[]⟩⟩,[(17559,.height 7),(38699,.vote 5 6),(27621,.vote 6 7),(5757,.nested 5 6),(10363,.nested 6 7)],0x100000011ccfc22810000000fd69e2d810000000fd69e2d810000000e79fbb0810000000f89c071810000000d93627c810000000d93627c810000000c105121810000000c1051218100000009a6a6928100000004d3517481000000066f139c81000000055c8de6c1000000055c8de6c1000000040569f7e1000000019bc22801000000080af31081000000066f299581000000066f29958100000004d3601a81000000019bcd248100000003378ba3010000000269a8ba410000000269a8ba41000000019bc5d181000000000000000,0xe00000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,7,9],⟨[0,1],[]⟩⟩,[(12894,.height 7),(23225,.vote 2 3),(28313,.vote 5 6),(18636,.vote 6 7),(4427,.nested 2 3),(4039,.nested 5 6),(8466,.both 6 7)],0x10000000ce970b5210000000b98344f6100000009bb85ab0100000008bf4e1bb10000000cd9945bc10000000b07b72e8100000009cb12640100000008770f8b41000000075623e80100000006c5aa6ec10000000362e035c1000000039c9985e100000003c319fa2100000002d259e2d100000002d2563b310000000120fa494100000007c52e12210000000683ce09810000000547293f010000000483a38ae10000000362bb93010000000120eba34100000001b15672c10000000120e44c81000000000000000,0xe0010008000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,7,11],⟨[0,1],[]⟩⟩,[(11175,.height 7),(34402,.vote 2 3),(30728,.vote 5 6),(12857,.vote 6 7),(3501,.nested 5 6),(7338,.both 6 7)],0x10000000c5e9a31610000000b1ee20c6100000009b37d07a100000008a728e47100000009a55db9d1000000087ccafb01000000085dee72c100000007561d5bc1000000073740d38100000005de7e28c100000002ef3fc2c10000000428c935e10000000342b62021000000034d962351000000027208c3b100000000fa6a9641000000049320a20100000003e9a84de100000002ef3e660100000000fa6a964100000001779dd64100000000fa693981000000000000000,0x3c40400c00000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,7,13],⟨[0,1],[]⟩⟩,[(11722,.height 7),(32740,.vote 1 2),(30421,.vote 5 6),(13748,.vote 6 7),(3672,.nested 5 6),(7697,.both 6 7)],0x10000000b7c70f7110000000a2d1279110000000a3277a60100000009139af0510000000b65895e2100000008c6cc622100000008e72b6fc100000007b21093c10000000791b1862100000006280f662100000003140d0ae1000000045cddd211000000036b891f710000000376f2cbb10000000290a82d810000000106af03a100000004cc6f6141000000041aac07110000000314025b410000000106af03a10000000189f67e010000000106a45401000000000000000,0x1e0200060000600000,7⟩,
  ⟨⟨[0,0,1,1,7,31,7,15],⟨[0,1],[]⟩⟩,[(10134,.height 7),(36583,.vote 1 2),(29194,.vote 5 6),(14260,.vote 6 7),(3175,.nested 5 6),(6654,.both 6 7)],0x100000009ee1643e100000008cc26a1e100000008cc26a1e100000007d8d1855100000009da4884410000000796694041000000079669404100000006a72b5041000000068b2f3781000000055289fc4100000002a947544100000003c5ab3ca100000002f501a16100000002fee008710000000237c1ce9100000000e31ca8c1000000038c4701a100000002a934020100000000e30e02c10000000154a3fac100000000e317fc81000000000000000,0x3c020000300000e00000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,7,23],⟨[0,1],[]⟩⟩,[(8675,.height 7),(43539,.vote 1 2),(26583,.vote 5 6),(12789,.vote 6 7),(2718,.nested 5 6),(5696,.both 6 7)],0x1000000087c1aca010000000783e931010000000783e9310100000006b79ad40100000008632a97010000000672c765010000000672c76501000000059a00ee8100000005b1f59681000000048e5e87010000000247306801000000033aa91a8100000002907b9341000000028808fb8100000001e60705c100000000c26a5a010000000309815b8100000002471f790100000000c25bb40100000001239c198100000000c2681101000000000000000,0xf0080000700000003c118060018000,8⟩,
  ⟨⟨[0,0,1,1,7,31,7,31],⟨[0,1],[]⟩⟩,[(8259,.height 7),(41514,.vote 1 2),(28092,.vote 5 6),(15250,.vote 6 7),(2224,.nested 5 6),(4661,.both 6 7)],0x1000000083a1f49f1000000074dd490f1000000074dd490f10000000683d112b10000000828fbac910000000650663a910000000650663a91000000057dd0eda1000000057dd0eda100000004819df0a100000002620356610000000343d82311000000028d5e4511000000028d5e451100000001e0b18f2100000000e17b642100000001dd2bc441000000009f0c8e21000000009f12a801000000000000000,0x3c020000007000000000f044040060000,8⟩,
  ⟨⟨[0,0,1,1,7,31,7,63],⟨[0,1],[2]⟩⟩,[(57155,.vote 5 6),(23841,.vote 6 7),(9502,.late 2 7),(9502,.late 2 8)],0x1000000131d61140100000010fdaba0010000000fa8de21110000000eddf62c010000000f90864ee10000000eddf62c010000000db9d851810000000cbe40b8010000000cbe40b8010000000a9e8b4401000000065f205c01000000054f45a201000000043f6ae801000000043f6ae801000000032f902e01000000021fb57401000000021fb57401000000000000000,0xc0000800000100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,7,63],⟨[0,1,2],[]⟩⟩,[(1286,.height 6),(4903,.height 7),(42349,.vote 1 2),(33494,.vote 5 6),(17968,.vote 6 7)],0x100000005f0086b0100000005f0086b01000000053ef6d40100000006a11a0201000000053ef6d401000000053ef6d401000000048de53d01000000048de53d0100000003dcd3a601000000027ab0780100000002bd61390100000002311a940100000002311a940100000001a4d3ef0100000001188d4a01000000004995e401000000000000000,0x1c00800000070020000c000000002,8⟩,
  ⟨⟨[0,0,1,1,7,31,7,71],⟨[0,1],[]⟩⟩,[(32870,.height 7),(49684,.nested 5 6),(17446,.successor 6)],0x100000020cea0d4010000001d2235c2010000001d2235c2010000001de9209c010000001ae88acc01000000173c1fba01000000173c1fba0100000016e635190100000016e63519010000000fe349960100000001dd729001000000261b0eec010000001d70ef91010000001d70ef910100000014c6d0360100000003729180010000001bc35a6c0100000014d283d10100000014d283d1010000000de1ad3601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,7,79],⟨[0,1],[]⟩⟩,[(32138,.height 7),(49694,.nested 5 6),(18168,.successor 6)],0x1000000205d80de010000001cc60720010000001cc60720010000001dbd8680010000001a7e8a910100000016e710d30100000016e710d30100000016bad1eb8100000016bad1eb810000000fb81d570100000001b2b42e010000002522e4a6010000001ca20327810000001ca2032781000000142121a901000000031f5eac0100000014d39679810000000de2645101000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,31,7,87],⟨[0,1],[]⟩⟩,[(31968,.height 7),(49696,.nested 5 6),(18336,.successor 6)],0x100000020434700010000001cb0aa60010000001cb0aa60010000001db37460010000001a65f7100100000016d35a700100000016d35a700100000016b0cac80100000016b0cac8010000000fae21300100000001a8ce000100000024e92860010000001c71e028010000001c71e0280100000013fa97f001000000030c07800100000014d3cd68010000000de288f001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,7,95],⟨[0,1],[]⟩⟩,[(31502,.height 7),(49703,.nested 5 6),(18795,.successor 6)],0x10000001ffb2b87010000001c75e3fd010000001c75e3fd010000001d979696010000001a2266eb81000000169d1f6181000000169d1f618100000016951371c100000016951371c10000000f92904d81000000018d8a0501000000244b5f4f010000001bee4de7c10000001bee4de7c100000013913c808100000002d719b2010000000de3091c81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,7,127],⟨[0,1],[]⟩⟩,[(31788,.height 7),(49737,.nested 5 6),(18476,.successor 6)],0x100000020220d24010000001c9496e0010000001c9496e0010000001da24285010000001a4705eb8100000016b98fa78100000016b98fa78100000016a072d24100000016a072d2410000000f9ea31f81000000019b03ba01000000233b3b57010000001acba381410000001acba38141000000125c0bab8100000002f9b80001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,9],⟨[0,1],[]⟩⟩,[(14430,.height 6),(803,.vote 1 2),(52429,.vote 2 3),(14131,.vote 5 6),(5381,.both 1 2),(6413,.nested 2 3),(6413,.nested 5 6)],0x100000009876c369100000008bdb6aa61000000095ad39ce100000006b83ab9210000000d58b7637100000009a30472a10000000a40216521000000072ae19d4100000005603013c100000005602a958100000001cabc86010000000713238e710000000442cee0a100000004dfebd32100000002b00a4e4100000001cab18981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,11],⟨[0,1],[]⟩⟩,[(9336,.height 6),(13867,.vote 1 2),(63865,.vote 2 3),(8782,.vote 5 6),(4149,.nested 5 6)],0x1000000089436d5c100000007891bedc10000000691c9b8410000000581bca3a100000007e223110100000005cbed4101000000059093298100000004a3254d410000000467cb35c1000000037a5d59810000000128cd7201000000025184eb0100000001bd23b0410000000128c27581000000000000000,0x44300040000,6⟩,
  ⟨⟨[0,0,1,1,7,31,13],⟨[0,1],[]⟩⟩,[(7610,.height 6),(21609,.vote 1 2),(48816,.vote 2 3),(21959,.vote 5 6),(8,.nested 5 6)],0x100000007a71d340100000006cd63e60100000005f3b93e010000000519f89d0100000006cd728c010000000519fff001000000051a1d3c010000000440554801000000044037fc0100000003668d540100000001b2fd6c01000000000124f8010000000000dbba010000000000927c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,2],⟨[0,1],[]⟩⟩,[(15873,.height 7),(12218,.vote 2 3),(21987,.vote 5 6),(30145,.vote 6 7),(5204,.nested 2 3),(5204,.nested 5 6),(9368,.nested 6 7)],0x100000011287155010000000f44877f010000000c6d6b5c010000000b44de9c810000000ffe988d810000000e3feb30010000000c45b076010000000ae7c944010000000973912e0100000008b96dd001000000045cb6e80100000004d8baf40100000003a28c3701000000017438160100000009293cdc0100000007ff6f11010000000573fe4481000000086f0ad80100000005d104f701000000045ccce101000000045cc58e01000000017446bc01000000022e5421010000000174381601000000000000000,0x6000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,3],⟨[0,1],[]⟩⟩,[(14748,.height 7),(17893,.vote 2 3),(20544,.vote 5 6),(28441,.vote 6 7),(4835,.nested 2 3),(4835,.nested 5 6),(8704,.nested 6 7)],0x10000000f74a32b810000000e2f883dc10000000b8bf576c10000000a786ca8e10000000edc626ca10000000d3d5e39010000000b6707ba810000000a21ecccc100000008c8194e41000000081b249281000000040d941e010000000480c6794100000003609550210000000159d72801000000076e5475c100000005111008e100000007d601990100000005677bc0c1000000040da84241000000040d9f1a810000000159e5ce010000000206bd3dc10000000159d37e81000000000000000,0xc00000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,5],⟨[0,1],[]⟩⟩,[(14169,.height 7),(25617,.vote 1 2),(18956,.vote 5 6),(19888,.vote 6 7),(8362,.both 1 2),(4646,.nested 5 6),(8362,.nested 6 7)],0x10000000b35f06a010000000aa16231210000000f89630ea10000000b5b6843c10000000caa2fd1c10000000939180b410000000d6dab124100000009bc10c00100000009799a970100000007c9a5890100000003e4cf1b010000000453a65981000000033ebbd8c1000000014c477a0100000009b22169a1000000062a4a5bc1000000083c8d2a41000000053116950100000004eea06c0100000003e4cf1b01000000014c40270100000001f2763381000000014c4ecd01000000000000000,0x30000800100000,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,7],⟨[0,1],[]⟩⟩,[(9558,.height 7),(49899,.vote 2 3),(13260,.vote 5 6),(18508,.vote 6 7),(3134,.nested 5 6),(5641,.nested 6 7)],0x10000000ad26a130100000009c0f531010000000888a6050100000007a940b041000000087538e0010000000763c3fe010000000763c3fe010000000691129d4100000006643d90410000000540da3a0100000002a069738100000002eb29318100000002305dfac100000000e021ee010000000428b8f84100000003809bdc410000000353c6cf4100000002a074700100000000e025978100000001503de18100000000e0294101000000000000000,0x600100080000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,9],⟨[0,1],[]⟩⟩,[(17453,.height 7),(36408,.vote 2 3),(12927,.vote 5 6),(6888,.vote 6 7),(10300,.nested 2 3),(5722,.nested 5 6),(10300,.nested 6 7)],0x10000000fbb729c810000000e11c8e2810000000b311240810000000a646a48c100000013e55d5e0100000010f27bdb010000000e11c539010000000bfdb1108100000008cb1fd7810000000997c2510100000004cbe4d201000000055446268100000003ff35874100000001994c46010000000cb5d3bc810000000a8d4ac30100000007ac9421010000000665261b8100000004cbdd7f0100000001994c46010000000265e76c81000000019944f301000000000000000,0x1808000,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,11],⟨[0,1],[]⟩⟩,[(15513,.height 7),(42086,.vote 2 3),(11939,.vote 5 6),(7065,.vote 6 7),(9155,.nested 2 3),(5086,.nested 5 6),(9155,.nested 6 7)],0x10000000dfbc88f810000000c816f42c100000009f29e3441000000093cb41321000000110d8abc410000000f103ad3010000000bfe7328010000000aa87a99c100000007d0e80e410000000886c9f201000000044368a28100000004bca3ca81000000038d7bc241000000016bcec4010000000960ffc30100000005af26ebc100000004435da601000000016bcb1a810000000221ab2981000000016bc77101000000000000000,0x611000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,13],⟨[0,1],[]⟩⟩,[(13170,.height 7),(43328,.vote 2 3),(13172,.vote 5 6),(10467,.vote 6 7),(7773,.gap 1 3),(4318,.nested 5 6),(7773,.nested 6 7)],0x1000000090c4341c10000000871da72c10000000a2ea0c0c100000007d771a3c10000000def3dce610000000a2ead92010000000c5aa57381000000090c5ce44100000006a2a005c1000000073d15a601000000039e872981000000040572d18100000003041532c10000000134d19e0100000007875efb8100000004d37f3b41000000039ea0cc010000000134e3ed8100000001cf4569810000000134d8f101000000000000000,0x60804000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,31,15,15],⟨[0,1],[]⟩⟩,[(12486,.height 7),(44834,.vote 2 3),(13112,.vote 5 6),(10738,.vote 6 7),(7369,.nested 2 3),(4094,.nested 5 6),(7369,.nested 6 7)],0x10000000b41351c810000000a10aff54100000008019d89c1000000076f3782c10000000d9f5c96610000000bb65dc98100000009a74b5e0100000008940e8d41000000064a6b74c100000006dcd6fa01000000036e67d38100000003d00af18100000002dc074ac10000000124cc0e010000000493445c41000000036e72d0010000000124cfb78100000001b73d11810000000124d36101000000000000000,0x608040000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,15,23],⟨[0,1],[]⟩⟩,[(4665,.height 6),(2592,.height 7),(24243,.vote 1 2),(46631,.vote 2 3),(10512,.vote 5 6),(9284,.vote 6 7),(2074,.nested 5 6)],0x1000000077918328100000006a978578100000005e3bc39810000000511a36f4100000006b84df30100000005190e3d0100000005190e3d01000000045843fd81000000043a98c6810000000379ce870100000001bce39a0100000002072771410000000172d307c1000000009450c00100000002337e268100000001bcdc47010000000094421a010000000094581301000000000000000,0x18300c0002002000000c1030000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,15,31],⟨[0,1],[]⟩⟩,[(5854,.height 6),(3252,.height 7),(14978,.vote 1 2),(57516,.vote 2 3),(9221,.vote 5 6),(6576,.vote 6 7),(2602,.nested 5 6)],0x1000000096086e981000000085c0093810000000763e28281000000065c421b41000000086e9cfb010000000665904f010000000665904f010000000573a66081000000054e6d9181000000045c83a301000000022e3e2801000000028b55554100000001d13cf3c100000000ba14b801000000022e457b0100000000ba14b80100000000ba1c0b01000000000000000,0x1918010000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,15,63],⟨[0,1],[]⟩⟩,[(3264,.height 6),(3264,.height 7),(23286,.vote 1 2),(44053,.vote 2 3),(18174,.vote 5 6),(7959,.vote 6 7)],0x1000000074bad00010000000690e8800100000005d6240001000000051b5f80010000000690e88001000000051b5f8001000000051b5f800100000004609b000100000004609b000100000003a5d6800100000002304d80010000000175890001000000011826c00100000000bac4800100000000bac48001000000000000000,0x3108000010000180400000,6⟩,
  ⟨⟨[0,0,1,1,7,31,15,79],⟨[0,1],[]⟩⟩,[(40397,.height 7),(24976,.vote 5 6),(23084,.nested 5 6),(11542,.successor 6)],0x100000027fccc1e01000000237907a701000000237907a7010000001ea2b52781000000241e23b8010000001f9a5f41010000001f9a5f41010000001d05eefd0100000019274697010000001692d6530100000009aca4ff01000000157fa78c01000000101fbda901000000067318aa0100000009aca4ff01000000067318aa01000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,31,15,95],⟨[0,1],[]⟩⟩,[(40415,.height 7),(24943,.vote 5 6),(23094,.nested 5 6),(11547,.successor 6)],0x100000028015c5481000000237d140781000000237d1407810000001ea6348a4100000024224268010000001f9dfa1b010000001f9dfa1b010000001d093cef81000000192a26ac81000000169569810100000009adc2a40100000016956402c100000010219094410000000673d718010000000673cfc501000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,31,15,127],⟨[0,1],[]⟩⟩,[(34117,.height 7),(65883,.vote 5 6)],0x10000002250db57010000001e80c2f8010000001e80c2f8010000001ab0aa99010000001e80c2f8010000001ab0aa99010000001ab0aa990100000016e0923a0100000016e0923a01000000131079db010000000b70491d010000000f40617c010000000b70491d0100000007a030be01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,2],⟨[0,1],[]⟩⟩,[(13912,.height 7),(26954,.vote 5 6),(49592,.vote 6 7),(3408,.nested 5 6),(6135,.nested 6 7)],0x10000000ee9bfc0010000000d2fd7b2c10000000cc97426810000000b79ffaf810000000cba03d1a10000000b6dcf91810000000b160c870100000009b3e7844100000009e4a7fc4100000008125fb301000000046dcf2081000000041e66c201000000035cf40d8100000001bd00e6010000000638bb4201000000055d53a7c10000000485fc17810000000479cbf981000000039e645f4100000003cf24d74100000002db5d010100000000f3cd5481000000016da3840100000000f3c25801000000000000000,0xc00000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,3],⟨[0,1],[]⟩⟩,[(12282,.height 7),(26907,.vote 5 6),(55153,.vote 6 7),(2020,.nested 5 6),(3637,.nested 6 7)],0x10000000d258f40810000000be02ebe410000000ba37bcd810000000a692f99010000000b9a54f7e10000000a61f63b810000000a2def240100000008e88ea1c100000009057417c1000000077d99c301000000046de519810000000357e00101000000030fa25a0100000001eeabbe01000000032e29e74100000002ae80a10100000002a747438100000002253588c100000002421afec100000001b196890100000000908d9d8100000000d8b8f50100000000907b4e01000000000000000,0x10000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,5],⟨[0,1],[]⟩⟩,[(13599,.height 7),(32735,.vote 1 2),(17959,.vote 5 6),(15198,.vote 6 7),(8025,.both 1 2),(4459,.nested 5 6),(8025,.nested 6 7)],0x10000000aa99103310000000a1af7ea810000000edeb751510000000ae6759ae10000000c07e9d32100000008ba4553e10000000cc3752d6100000009180b01010000000957d45981000000077977698100000003bcbd89810000000427214141000000031d596621000000013ef264010000000943748f5100000005eaac0ae100000007c7ab9d6100000004bbbaa30100000004fb83fb8100000003bca03d81000000013ed8c18100000001de6617c1000000013eeeba81000000000000000,0x18000800100000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,7],⟨[0,1],[]⟩⟩,[(7556,.height 7),(42332,.vote 1 2),(14790,.vote 3 4),(11149,.vote 5 6),(17634,.vote 6 7),(2336,.nested 5 6),(4204,.nested 6 7)],0x1000000085cbb580100000007848d8c0100000007848d8c01000000070695030100000007848d8c0100000005d431f40100000005d431f401000000051a15e901000000053b80990100000004348bb4010000000226a1ea01000000025206500100000001c09bc00100000000bfcd900100000003a777fb01000000027ac67101000000029c31210100000001f523040100000000a706ca0100000000faa0280100000000a7157001000000000000000,0x20400001000000c4100002000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,9],⟨[0,1],[]⟩⟩,[(3368,.height 5),(6276,.height 7),(16487,.vote 1 2),(54789,.vote 2 3),(11752,.vote 5 6),(4191,.vote 6 7),(3138,.both 6 7)],0x100000009e17b44a100000008cd9080a100000007bbd8d48100000006a5baf8a10000000836fb4df100000006b2ed87e100000006b2ed87e10000000598697c410000000598697c4100000004847eb84100000002424411c1000000029561b47100000001e1d79e1100000000c0c15b4100000005242ed6e100000003afe81ae100000003afe81ae100000002f5c4bce100000002423aa68100000000c0c15b4100000000c0b7f001000000000000000,0x31830821000000080000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,11],⟨[0,1],[]⟩⟩,[(6075,.height 7),(24633,.vote 1 2),(43134,.vote 2 3),(11669,.vote 5 6),(9567,.vote 6 7),(1590,.nested 5 6),(3332,.both 6 7)],0x100000006ae5bd10100000006008d30010000000550d9544100000004a4efee010000000608e0ee4100000004ad43ac41000000049f403dc100000003f8735401000000040f321501000000035604138100000001c7a1338100000001e433d5210000000163de54e100000000aaf818810000000201634a4100000001a20efe4100000001551bca010000000071b102810000000071b9c501000000000000000,0x90818002000010000001820180000000,7⟩,
  ⟨⟨[0,0,1,1,7,31,23,13],⟨[0,1],[]⟩⟩,[(5814,.height 7),(20341,.vote 1 2),(43424,.vote 2 3),(13488,.vote 5 6),(13442,.vote 6 7),(1128,.nested 5 6),(2364,.both 6 7)],0x10000000696c465c100000005f06d63c1000000054a66590100000004a3bf5fc100000005ec64acc1000000049fb6a8c100000004a9a7e24100000003fe584381000000040e7b1f81000000036012af8100000001ef5f5c8100000001ee1de12100000001680ac9e100000000cf5a5581000000016c3e8c4100000001289c184100000000f203af010000000050aab1810000000050ae4c01000000000000000,0x26080c2002010000040000018403000004000,7⟩,
  ⟨⟨[0,0,1,1,7,31,23,15],⟨[0,1],[]⟩⟩,[(5084,.height 7),(19886,.vote 1 2),(41221,.vote 2 3),(15093,.vote 5 6),(17190,.vote 6 7),(493,.nested 5 6),(1033,.both 6 7)],0x10000000601850371000000057010af7100000004de05e7d1000000044d280771000000056e4d5491000000044b64ac91000000044b64ac9100000003bc1c70e100000003c329dc61000000032e2ed2a100000001fb885de100000001b60713110000000132ab35a100000000ec2502a100000000819ae7b10000000069bfcac100000000233e58a10000000023431981000000000000000,0x4c100308008008000020010000030400c20020080000,7⟩,
  ⟨⟨[0,0,1,1,7,31,23,23],⟨[0,1],[2]⟩⟩,[(16806,.vote 1 2),(7160,.vote 3 4),(25542,.vote 5 6),(16374,.vote 6 7),(5832,.nested 5 6),(10498,.nested 6 7),(17788,.late 2 8)],0x10000001239897101000000103c9e3d010000000efd9f47610000000eb99742410000001034542c010000000d4bea96810000000c3a7dc4010000000b4eff62810000000c3899a18100000009c6e14e0100000004e370a701000000056e7508010000000412d7c60100000001a1231c0100000006849ebf8100000004e377fa0100000001a12a6f010000000271b4aa0100000001a1231c01000000000000000,0xc00c0888080000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,23],⟨[0,1,2],[]⟩⟩,[(3430,.height 7),(24673,.vote 1 2),(26114,.vote 2 3),(26769,.vote 3 4),(6784,.vote 5 6),(11958,.vote 6 7),(97,.nested 5 6),(175,.nested 6 7)],0x1000000042c59508100000003ca373e810000000368152c8100000003ca373e810000000305f31a810000000305f31a8100000002a3d1088100000002a7b520810000000243a10281000000017b78c68100000000cb98f8c100000000c820e90100000000ba40aa01000000001bd2cd810000000014df04810000000006f77281000000000a682f410000000006f01f81000000000000000,0xca28000000061844c2050020002,8⟩,
  ⟨⟨[0,0,1,1,7,31,23,31],⟨[0,1],[2]⟩⟩,[(46607,.vote 1 2),(18578,.vote 5 6),(10465,.vote 6 7),(3873,.nested 5 6),(8117,.both 6 7),(12361,.late 2 8)],0x10000000bd59d06310000000a73f65b3100000009964a38610000000919c5e7a10000000b08af54e10000000903634141000000084561fee100000007a1bc964100000007fb472fe1000000067decd821000000033ef1a86100000003a75cb13100000002b47ff5810000000114fb3821000000033efb2fc10000000114fb3821000000011504bf81000000000000000,0x600200002001000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,31],⟨[0,1,2],[3]⟩⟩,[(51779,.vote 1 2),(16818,.vote 5 6),(9430,.vote 6 7),(3495,.nested 5 6),(7324,.both 6 7),(11154,.late 3 8)],0x1000000096eac5f4100000008a6a57461000000083649bf4100000009f4dfa4810000000822169d410000000776a2f88100000006e2f847410000000733c4cf4100000005dba6f00100000002edd04681000000034c1721010000000270ec6b8100000000f9f4f98100000002edc8038100000000f9e6538100000000f9fb5c81000000000000000,0x3000001000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,31],⟨[0,1,2,3],[]⟩⟩,[(3593,.height 6),(1996,.height 7),(77917,.vote 1 2),(2601,.vote 2 3),(8090,.vote 5 6),(4207,.vote 6 7),(1597,.nested 5 6)],0x1000000048561100100000003e7615ea100000005217963c100000003e1ab45c100000003e1ab45c10000000341c436c100000003589c9a4100000002ad4959810000000156a2d801000000018fc464a1000000011d8c47e100000000723648010000000156a681810000000072364801000000007239f181000000000000000,0xc3061880,9⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,2],⟨[0,1],[]⟩⟩,[(12491,.height 8),(28587,.vote 5 6),(14591,.vote 6 7),(32263,.vote 7 8),(4511,.wait 6 7 6),(7557,.nested 7 8)],0x10000001052c79f410000000eb75b86810000000e393c89c10000000d1df3f2710000000e2c3149c10000000d17e664610000000cabcbd4e10000000b7c7a4ba10000000b94b083e100000009ed294f01000000069e1ae5410000000583c593010000000469690741000000034f0c7b8100000002c1d2e3d1000000011a53640100000009b4d3474100000008a690e081000000079a52fe71000000079445706100000006860309a1000000069e3941e10000000583dbbf01000000034f20b9410000000234cb670100000001a7988d41000000011a65b381000000011a555241000000000000000,0x30000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,3],⟨[0,1],[]⟩⟩,[(10994,.height 8),(34262,.vote 5 6),(17822,.vote 6 7),(26301,.vote 7 8),(3971,.wait 6 7 6),(6651,.nested 7 8)],0x10000000dfeca54c10000000cf3d237010000000c84d213c10000000b8b7c18b10000000c7956fa810000000b862808e10000000b270358610000000a1c0b3aa10000000a315b79e100000008bc968c0100000005d30cb04100000004da837f0100000003e20329c100000002e982d481000000026d4e321100000000f8822a01000000079d06500100000006b0f146b100000006ab9d36e100000005bdc17da100000005d311bce100000004da8de40100000002e986324100000001f0fd01010000000174bdc0c100000000f87e808100000000f8893141000000000000000,0xc10000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,5],⟨[0,1],[]⟩⟩,[(13356,.height 8),(38292,.vote 1 2),(4254,.vote 5 6),(23116,.vote 7 8),(8080,.both 1 2),(4824,.wait 6 7 6),(8080,.nested 7 8)],0x10000000b0a848b010000000a848fac010000000f4baba7b10000000b5adb20410000000c74e276010000000934af1a010000000d44f3b201000000099cb7b80100000009b48fbf8100000007f1c0ad0100000005e582c68100000005e579c80100000004b794a0010000000389af780100000002f2c5e281000000012de5280100000009fd2473b100000006a3468041000000088d5f1201000000057c15ac010000000593edb381000000046811350100000002f2c5e281000000025bca500100000001c4d7bc01000000012de52801000000012dec5a01000000000000000,0x6000000000000040000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,7],⟨[0,1],[]⟩⟩,[(8275,.height 8),(47031,.vote 1 2),(13091,.vote 5 6),(6238,.vote 6 7),(17371,.vote 7 8),(2989,.wait 6 7 6),(5006,.nested 7 8)],0x10000000a58f5fd41000000096c361441000000096c36144100000008b08a18510000000a3e6aa8210000000864ead6210000000864ead621000000079bf92fa100000007ac0424610000000693707e8100000004624932c100000003a736100100000002ec2bfb81000000023121e70100000001d3a918f100000000bb0dbe01000000050945625100000004523b58a10000000462464d6100000003a739868100000002311ff8c100000001760cd601000000011889a08100000000bb066b0100000000bb1322c1000000000000000,0xc00000000800000000c0000000080000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,9],⟨[0,1],[]⟩⟩,[(8877,.height 8),(8735,.vote 1 2),(60745,.vote 2 3),(8211,.vote 5 6),(4856,.vote 7 8),(3206,.wait 6 7 6),(5370,.nested 7 8)],0x10000000a54ad95a10000000956b47ea10000000870cd3c6100000007610edb810000000975ddfb8100000007bcc77ca100000007bcc77ca1000000069865a221000000065cc939a1000000057c9e56e100000003eb4e1ee1000000039e7c2d010000000322a54b810000000259fce30100000001f5a919a100000000c8ac1201000000061a2fdb81000000049a183881000000049a18388100000003da0c670100000003229b24c100000001f59ff1e1000000012cf71e8100000000c8a4bf0100000000c8a80281000000000000000,0xc080400018000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,11],⟨[0,1],[]⟩⟩,[(6252,.height 8),(9809,.vote 1 2),(49771,.vote 2 3),(16601,.vote 5 6),(6138,.vote 6 7),(5262,.vote 7 8),(85,.successor 5),(2313,.both 6 7),(3769,.nested 7 8)],0x10000000864945f9100000007b1b55b910000000708b3e8e1000000065226367100000007c3eecdf100000006931cbf31000000065d3241b100000005c5487c710000000599184f9100000004febff10100000003547ffce1000000028ba41bd1000000023855d09100000001aa3ff42100000001633246c1000000008e14120100000003ccb865310000000345ee2b7100000002c66fa90100000001aa43c6e100000000d523a391000000008e17d021000000008e1426a1000000000000000,0x4010180000000180000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,13],⟨[0,1],[]⟩⟩,[(5673,.height 8),(23473,.vote 1 2),(32951,.vote 2 3),(18221,.vote 5 6),(7865,.vote 6 7),(6221,.vote 7 8),(77,.successor 5),(2099,.both 6 7),(3420,.nested 7 8)],0x1000000079d99d0f100000006fb4b85f1000000066a182de100000005bc4b1bc1000000070aedd21100000005c6513c1100000005f73da611000000053c792611000000051460a4f1000000048852918100000003058dbaa1000000024f4454710000000203adbe710000000182c4d6e100000001425063110000000080eaee010000000372a7001100000002f857f7110000000284a6d9810000000182ccf0a100000000c1626b710000000080eefae10000000080eefae1000000000000000,0x202000000000001000000000c4000010000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,15],⟨[0,1],[]⟩⟩,[(4594,.height 8),(19594,.vote 1 2),(41029,.vote 2 3),(17031,.vote 5 6),(6922,.vote 6 7),(6299,.vote 7 8),(62,.successor 5),(1700,.both 6 7),(2770,.nested 7 8)],0x1000000062accbac100000005a75d44c1000000052b2de30100000004a5099da100000005b406f7c100000004ad280bc100000004ad280bc1000000043d889b41000000041d0ee2c100000003aba26301000000027270e58100000001dec31c4100000001a18cf1c10000000139317d810000000104fe452100000000685ec0010000000267de3b41000000020a276301000000013954a581000000009ca011c1000000006873fd8100000000686caa81000000000000000,0x1804100001880400004000000000840000000000608808000c4000000000400000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,23],⟨[0,1],[]⟩⟩,[(3284,.height 8),(22278,.vote 1 2),(22489,.vote 2 3),(25196,.vote 3 4),(8766,.vote 5 6),(6650,.vote 6 7),(9452,.vote 7 8),(709,.both 6 7),(1177,.nested 7 8)],0x100000004ebfed131000000048e0a1531000000043015593100000003d2209d31000000043015593100000003742be13100000003742be1310000000316372531000000032a08ccd100000002c22b3d0100000001f2701d6100000001c269fe11000000017052fa51000000011fb9a3a100000000cd24b0a10000000078904201000000010b7fa3d100000000dfea35010000000088bf57610000000058b938110000000042ea5551000000002e991fa1000000002b8d1821000000000000000,0x1d880600300000000000000700060000c00100010000e5080750406023a8203003013000001c00200080000001c000c0006002000200002,8⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,31],⟨[0,1],[2]⟩⟩,[(26245,.vote 1 2),(6345,.vote 5 6),(24965,.vote 7 8),(7797,.wait 6 7 6),(13060,.nested 7 8),(21588,.late 2 9)],0x100000015f6f5b3b1000000138d5277b1000000120fb5ea8100000011216640d100000014b0749c410000001129042fc10000000fdd2e24410000000ebf60f3c10000000ec6f933110000000cc813ec210000000987e7f0f100000008cd0e3a01000000079fe7800100000005b7eda00100000004c3f740f100000001e7f9e0010000000710264c2100000004c3f740f100000002dbf6d00100000001e7f9e00100000001e7ff20c1000000000000000,0xc00000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,31],⟨[0,1,2],[3]⟩⟩,[(37906,.vote 1 2),(5446,.vote 5 6),(20970,.vote 7 8),(6554,.wait 6 7 6),(10978,.nested 7 8),(18146,.late 3 9)],0x100000010731f3df10000000f325ad5310000000e6a50e34100000011673176c10000000e6fcc7d810000000d58deeac10000000c68a337810000000c70a196610000000ac195efc10000000802df2aa10000000765cc03010000000668aafc8100000004ce7f530100000004017202e1000000019a28000100000005f31defc100000004017b2aa1000000026746fc81000000019a2f5301000000019a333581000000000000000,0x180000000,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,31],⟨[0,1,2,3],[]⟩⟩,[(5140,.height 8),(81872,.vote 1 2),(2006,.vote 5 6),(5913,.vote 7 8),(70,.successor 5),(1902,.both 6 7),(3099,.nested 7 8)],0x100000004bb1bfd910000000428730cb1000000054d3d8a41000000042720924100000004272092410000000394121641000000039a6253e1000000031d2ea3e1000000024807ea010000000217ad85e100000001d334d621000000015e6465410000000124063ef10000000074c9760100000001bed241e1000000012410430100000000af3d2f210000000074d179410000000074d522c1000000000000000,0x601040000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,2],⟨[0,1],[]⟩⟩,[(20553,.height 9),(12760,.vote 7 8),(36367,.vote 8 9),(6398,.both 6 7),(10237,.nested 7 8),(13685,.nested 8 9)],0x1000000199bfae33100000016ee123c71000000160cf0dfd10000001431f4e701000000161a82dea100000014614f2d41000000139d8b35c100000011b3668681000000116dfcc7f10000000f12f21c210000000d0ca61a810000000ccd28a8a10000000ad64c5be100000009361ccd4100000007ad0edd51000000049b0ab78100000006e885388100000003d682e1d100000003d67e4df10000000188fd78010000001045b89ac10000000e5c4eb0010000000c72e4c5410000000cb45bd5410000000acaf1ea810000000a85882bf100000008eefc3c2100000007ad2ef68100000006a932c8a10000000576d537e1000000049b24654100000003d695315100000001890fc78100000003d68783c1000000018904d6410000000189012cc1000000000000000,0x10000000000000000000000000,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,3],⟨[0,1],[]⟩⟩,[(18885,.height 9),(12602,.vote 7 8),(40654,.vote 8 9),(5879,.both 6 7),(9406,.nested 7 8),(12574,.nested 8 9)],0x100000016d40d50a10000001511af20210000001442d4a861000000128e63d961000000144f4d46e100000012b9e6eda100000012060790a10000001043a960210000001003e0d4610000000dd9c8aa510000000bfd8e83310000000bc32fd13100000009f52558b10000000876be9e61000000070da28cf1000000043b623101000000065901fea10000000386c484710000000386cdac3100000001691e4a010000000d31cd22e10000000b701eba610000000bac4f7ba100000009eaa1132100000009aad8876100000008354f8251000000070da48031000000061eb6a93100000005053b55b1000000043b63c0610000000386d6d3f10000000169259d010000000386c677b1000000016918866100000001691fd961000000000000000,0x300000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,5],⟨[0,1],[]⟩⟩,[(16669,.height 9),(18670,.vote 1 2),(10616,.vote 7 8),(29454,.vote 8 9),(5189,.both 6 7),(8303,.nested 7 8),(11099,.nested 8 9)],0x100000013bf0f7c3100000011e22815310000001298beb2910000001060eefa6100000013a25f80610000000fe890b26100000010875672e10000000e5b0c2ba10000000e22c07dd10000000c39ab49710000000a9551cf310000000a61d2a5d100000008c9fdbd9100000007787579a10000000639abe2c100000003bc326081000000059a5cc521000000031ce064c1000000031cd2a921000000013eb7cc010000000ba5965fe10000000a18a7fea10000000a4dbf76e100000008c0d115a100000008888567d1000000073ecc19710000000639ce85310000000566f375d1000000046e7a739100000003bc4e15a1000000031ce064c1000000013ec2c881000000031ce78ff1000000013ec884a1000000013ebd8821000000000000000,0xc000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,63,7],⟨[0,1],[]⟩⟩,[(12194,.height 9),(29966,.vote 1 2),(17258,.vote 7 8),(22592,.vote 8 9),(3796,.both 6 7),(6074,.nested 7 8),(8119,.nested 8 9)],0x10000000e71f76a010000000d1517e4010000000d1517e4010000000bfb48f0d10000000e5cfb85010000000ba33c79010000000ba33c79010000000a806f48410000000a57406fd100000008f178ed4100000007bdf9794100000007984b4d41000000066df42e0100000005770a6281000000048dd9724100000002bb817c81000000041952f9010000000246f838e10000000246ef112100000000e92c62010000000762a844410000000667278f41000000063df8b6d1000000054cc76541000000048dde224100000003f399c541000000033dd8d70100000002bb853c810000000246ea7d4100000000e928b8810000000246f8550100000000e933cb8100000000e92c7881000000000000000,0x1a40000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,9],⟨[0,1],[]⟩⟩,[(10606,.height 9),(56057,.vote 2 3),(4505,.vote 7 8),(9427,.vote 8 9),(3760,.nested 2 3),(3302,.both 6 7),(5283,.nested 7 8),(7062,.nested 8 9)],0x10000000a8d4b9f510000000978bfb951000000086bd0115100000007a7f277510000000d366442c10000000b9134c6410000000a84451e410000000922518bc100000006eb066e3100000007c74f8a2100000006b26500010000000555681871000000058e1908f100000004b7590f9100000003f6083af100000002606583010000000390a66b0100000001fb01575100000001fb05eb3100000000caca100100000008db0ceac1000000079b427641000000068e52ce410000000591c443c1000000049c274a2100000003f619920100000002d1ce53a1000000026073624100000001fb0f12f100000000cad1630100000001fb0e1a8100000000cad09c4100000000cad445c1000000000000000,0x4000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,11],⟨[0,1],[]⟩⟩,[(6745,.height 9),(15290,.vote 1 2),(58462,.vote 2 3),(4684,.vote 7 8),(4868,.vote 8 9),(2100,.both 6 7),(3360,.nested 7 8),(4491,.nested 8 9)],0x100000007bc7a328100000006fb80578100000006fb805781000000063a867c8100000008302a0ac100000006b02a3581000000066febad0100000005cf1116410000000570022fe100000004f262754100000004484d138100000003f32e6d41000000038e68b2810000000305d745810000000284e1b8c10000000182e912810000000244727b810000000142765aa10000000142765aa10000000080f99401000000042b4a5181000000038aadfc4100000002ee7c25410000000284e38d8100000001caff2c810000000182ea8981000000014271c6c10000000080f5ea8100000001427cc3410000000080feb4810000000080feb481000000000000000,0x8040000008000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,13],⟨[0,1],[]⟩⟩,[(9343,.height 9),(53460,.vote 1 2),(8302,.vote 7 8),(15113,.vote 8 9),(2908,.both 6 7),(4653,.nested 7 8),(6220,.nested 8 9)],0x10000000ab77bfa4100000009ac2dcd4100000009ac2dcd4100000008a0dfa0410000000b015b9a8100000008eabf40810000000943b99281000000080bee3c81000000078848064100000006da405d4100000005eea3d6a10000000578d7a28100000004ed3972810000000430064d01000000037d55eee100000002180a90010000000323f3d9c100000001bead254100000001bea8916100000000b2b3120100000005c63a388100000004e7c86b81000000040f741541000000037d3117a1000000027bc6b3810000000217ed170100000001be9641e100000000b2a46c0100000001be9609a100000000b2a43f0100000000b2a09581000000000000000,0x880000000000000000000000000000000220000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,63,15],⟨[0,1],[]⟩⟩,[(6760,.height 9),(38627,.vote 1 2),(26057,.vote 2 3),(8371,.vote 7 8),(10212,.vote 8 9),(2105,.both 6 7),(3367,.nested 7 8),(4501,.nested 8 9)],0x100000007c0de5ae100000006ff76a2e100000006ff76a2e1000000063e0eeae100000007f66b24e100000006739bb4e100000006739bb4e100000005d26590a100000005731f1f1100000004f5397431000000044ac483f100000003f56a939100000003906dea51000000030790722100000002865fd1210000000183cc1f810000000245b0c1a100000001431d4ce10000000143343041000000008142d201000000038cb8dfa100000002f02e2c3100000002865aa4f100000001cc040b510000000183c7fc21000000014338c4210000000081467b8100000001432a703100000000813b052100000000814d54a1000000000000000,0x22000000000000002000000000000000018800000000008000000000040000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,23],⟨[0,1],[]⟩⟩,[(5788,.height 9),(42764,.vote 1 2),(20691,.vote 3 4),(1970,.vote 6 7),(9323,.vote 7 8),(12098,.vote 8 9),(1554,.both 6 7),(2487,.nested 7 8),(3324,.nested 8 9)],0x100000007b8baf1c10000000713225dc10000000713225dc1000000066d89c9c10000000713225dc100000005c7f135c100000005c7f135c1000000052258a1c10000000532f27e410000000497cb0b61000000041f50e9c100000003d22029e1000000034136fee100000002c55c39c1000000024f1a5e9100000001796d180100000002164ea8f100000001279cec3100000001278f3091000000008cfdc0010000000292728d2100000002480842210000000231d8c9c1000000019e2929e10000000153bedee1000000011e62f9c100000000ee9ffe91000000005f719801000000011e7460c1000000005f7fc9c1000000005f74cd41000000000000000,0x5c8000000002f20020004000080000000000052000000000000000000000000000000db5000002a4000009b20008001000600000152000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,63,31],⟨[0,1],[]⟩⟩,[(4049,.height 9),(20632,.vote 1 2),(46817,.vote 2 3),(1341,.vote 6 7),(8513,.vote 7 8),(15750,.vote 8 9),(612,.both 6 7),(979,.nested 7 8),(1308,.nested 8 9)],0x100000005480dd5c100000004d43612c100000004bd39c8010000000445fa8f11000000053902f3810000000451536d810000000451536d8100000003dd7baa8100000003cae99a8100000003744861c1000000031a4cb5e100000003038d918100000002aa933f8100000002472cf30100000001cfff6381000000015f381c010000000150fd272100000000e7ff900100000000e806e301000000009cd75e0100000000e5c2930100000000e15c14810000000085a176810000000070a6d901000000005de96b2100000000258960010000000070bff4810000000025941901000000002597c281000000000000000,0x23c0030000000450000000000000c6c42080000004700000000022800031600000000000116000000000000000000000000000000000008b0020000000000000000000002800000000000000000000000063e0818000000470000000000000000c6c420400220008a000000011400006380000000000458000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,63],⟨[0,1],[2]⟩⟩,[(22311,.vote 7 8),(15780,.vote 8 9),(7786,.both 6 7),(12458,.nested 7 8),(16653,.nested 8 9),(25012,.late 2 10)],0x10000001c2ffa45b1000000196460e9b100000017aa3daca1000000168416b73100000017b412982100000016c90ed781000000154897280100000013fd757b81000000139522b31100000011423b8fa10000000fe16c73210000000e2ed31ee10000000c41fc20e10000000b35bc684100000009576c5d31000000059adfe18100000008684b404100000004abbf879100000004abb65fd100000001de4e4a0100000009575a7021000000059ad18a4100000004aba8a43100000001de434d8100000004abb22e6100000001de4aef4100000001de439c41000000000000000,0x400000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,63],⟨[0,1,2],[3]⟩⟩,[(11916,.vote 1 2),(24169,.vote 7 8),(12957,.vote 8 9),(6409,.both 6 7),(10254,.nested 7 8),(13707,.nested 8 9),(20588,.late 3 10)],0x100000014e6aa0251000000137abac65100000012889aeb11000000158233df0100000012c16080a10000001184e984210000001074597ca1000000101e79df310000000e34cca0f10000000d1263d6110000000baca5d5910000000a16fbbc91000000093a2db2a100000007b0836b61000000049d21628100000006eb99506100000003d83b680100000003d8448fc10000000189bbe60100000007b0523111000000049cfa00a100000003d82dac610000000189a9968100000003d82a38d10000000189a6d3a10000000189ae26a1000000000000000,0x1a0000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,63],⟨[0,1,2,3],[]⟩⟩,[(4594,.height 9),(80534,.vote 1 2),(5254,.vote 7 8),(2842,.vote 8 9),(1430,.both 6 7),(2288,.nested 7 8),(3059,.nested 8 9)],0x100000004a9f033110000000422b3e02100000005363dac81000000042f5ec081000000042f5ec08100000003abef4a810000000398c611c1000000032b81a46100000002eab4cca1000000029ae2d0a100000002405cfca1000000020f179ec100000001b73a69d100000001078b0a81000000018b44b24100000000db974d3100000000db974d310000000057d55a0100000001b74a11a100000001079790c100000000dba508d10000000057e0568100000000db9939610000000057d6e3c10000000057d6e3c1000000000000000,0x680020000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,87],⟨[0,1],[2]⟩⟩,[(45647,.vote 1 2),(14146,.vote 5 6),(6079,.vote 7 8),(408,.successor 6),(5298,.nested 7 8),(11104,.both 8 9),(17318,.late 2 10)],0x1000000129cf720c100000010ad7e4ec10000000f76ed12710000000ebff788c1000000118edfb0810000000eba2164c10000000dafee0c810000000ccaa892c10000000ce20122c10000000ae6dc08c10000000928f57a410000000a72f9746100000008d0f95a010000000766a2d4c100000004ef106a0100000003b34e280100000004ef183c8100000003b354acc100000002385ffc01000000017aec100100000006aeeb1b8100000005713afb810000000470c96701000000017aec1001000000017af14701000000000000000,0x2400000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,87],⟨[0,1,2],[3]⟩⟩,[(52844,.vote 1 2),(12374,.vote 5 6),(5259,.vote 7 8),(353,.successor 6),(4583,.nested 7 8),(9606,.both 8 9),(14981,.late 3 10)],0x10000000e6d51f2910000000d60a9a6310000000cc264bc110000000f304923b10000000cbd5802910000000bd710e5b10000000b10bbe3910000000b24eec991000000096e39379100000007ec7e91b1000000090a0b717100000007a07238810000000666ffdb3100000004449ec6210000000333796fe100000004449861410000000333741bd100000001eba3ace10000000147c2d9c100000005c81e33e100000004b549c1e100000003d7703c010000000147d17fc10000000147cd3c81000000000000000,0x900000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,63,87],⟨[0,1,2,3],[]⟩⟩,[(2971,.height 8),(1651,.height 9),(88417,.vote 1 2),(4126,.vote 5 6),(1515,.vote 7 8),(1320,.nested 7 8)],0x100000004500a470100000003cbcdbd0100000004d446d10100000003cbcdbd0100000003cbcdbd010000000347913301000000034791330100000002c354a9010000000248891d0100000002af29160100000002402e710100000001d8488a81000000013ae73c0100000000ec2d6d01000000013ad1430100000000ec1b1d81000000008db4db01000000005e78920100000001bbea94010000000166ea5301000000011b5b1001000000005e789201000000005e69ec01000000000000000,0x2404a0006508194040080,9⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,95],⟨[0,1],[2]⟩⟩,[(56658,.vote 1 2),(13877,.vote 5 6),(6009,.vote 7 8),(5213,.nested 7 8),(11728,.late 2 9),(6516,.late 2 10)],0x1000000131107c321000000110710b7210000000fbfe44e010000000efd19ab2100000011f8988da10000000efd19ab210000000de4aa75a10000000cf3229f210000000cf3229f210000000ae92b932100000009047dd0e10000000aec31320100000008e23a260100000007481e0ce100000004dabe170100000003a40cbc8100000004dad98e4100000003a4239fe1000000022f45d4010000000174d938010000000588b32bc1000000045e7205810000000174ca92010000000174dce181000000000000000,0x120000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,95],⟨[0,1,2],[3]⟩⟩,[(53382,.vote 1 2),(12405,.vote 5 6),(5193,.vote 7 8),(347,.successor 6),(4505,.nested 7 8),(9442,.both 8 9),(14726,.late 3 10)],0x10000000e2f82d0b10000000d276d32610000000c8bd9f4310000000eef286b710000000c86e333b10000000ba48787710000000ae192c1b10000000af56dc3b100000009462fd0b100000007cb05ae110000000906b18be1000000077f298481000000064b0e9f11000000043206c261000000032584e72100000004320c89c1000000032589b7f100000001e34feea1000000014235294100000004a0b2cba100000003c6a3560100000001423529410000000142390381000000000000000,0x2400000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,95],⟨[0,1,2,3],[]⟩⟩,[(2986,.height 8),(1659,.height 9),(88402,.vote 1 2),(46,.vote 2 3),(4050,.vote 5 6),(1530,.vote 7 8),(1327,.nested 7 8)],0x10000000455d658e100000003d0f159e100000004dabb57e100000003d0f159e100000003d0f159e1000000034c0c5ae1000000034c0c5ae100000002c7275be1000000024bc02c2100000002c7efdc0100000002430add0100000001daa03621000000013c6ddc0100000000ed526501000000013c685dc100000000ed4dd121000000008e64a301000000005eedc2010000000168b5eb41000000011cc59c81000000005eedc201000000005eea1881000000000000000,0x482500032840ca000080,9⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,127],⟨[0,1],[2]⟩⟩,[(61322,.vote 1 2),(10433,.vote 7 8),(5814,.vote 8 9),(4985,.nested 7 8),(11215,.late 2 9),(6231,.late 2 10)],0x100000012a96dd9c100000010b64b87c10000000f7d6ea8c10000000ec32935c1000000119d42d1810000000ec32935c10000000db6fe2d810000000cd006e3c10000000cd006e3c10000000adce491c1000000090d6a0e810000000c1dc1aec10000000a2a9f5cc1000000085b24d98100000004dfd5cd01000000042d90980100000004a47d8a41000000037b5e9ce10000000216cf9f0100000001648a6a01000000042d859b8100000001647bc40100000001648e1381000000000000000,0x480000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,127],⟨[0,1,2],[3]⟩⟩,[(66417,.vote 1 2),(9070,.vote 7 8),(5074,.vote 8 9),(4320,.nested 7 8),(9720,.late 3 9),(5400,.late 3 10)],0x10000000e7be2c0010000000d6cbc51010000000ccb4c90010000000f440eda010000000ccb4c90010000000be2e27a010000000b1ab660010000000b1ab66001000000096a20300100000007d87028010000000a8037980100000008cfa16801000000073df160010000000439777801000000039ef8b0010000000405f7e001000000030479e80100000001cf7c58010000000134fd9001000000039ef8b0010000000134fd90010000000134fd9001000000000000000,0x480000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,127],⟨[0,1,2,3],[]⟩⟩,[(2967,.height 8),(1648,.height 9),(89455,.vote 1 2),(2897,.vote 7 8),(1713,.vote 8 9),(1319,.nested 7 8)],0x1000000046bb2f74100000003e7a9b24100000004efbc3c4100000003e7a9b24100000003e7a9b2410000000363a06d410000000363a06d4100000002df9728410000000264fd0c8100000003347a1d4100000002b070d8410000000235d6bc81000000014a0c3001000000011ae5e001000000013a653ac100000000ebcd4ba1000000008d72f001000000005e4ca001000000011af0dc81000000005e4ca001000000005e579c81000000000000000,0x912802504045020020,9⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,191],⟨[0,1],[2]⟩⟩,[(67835,.vote 1 2),(5277,.vote 6 7),(6304,.both 6 7),(2920,.successor 7),(5560,.late 2 9),(10895,.late 2 10),(1207,.slope 8 9)],0x10000000ff46b59010000000e1da354010000000d20b3f0610000000c46db4f010000000fabd7d5610000000cfb372f010000000bfe47cb610000000b246f2a010000000a7d54ec01000000095ae8c7010000000851c3178100000006b5419e010000000592d5790100000004d135ae0100000006783b98810000000371c46c01000000054b535c010000000244dd540100000003c81f8d01000000018344a00100000003c80d3d81000000018335fa0100000001833b0401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,191],⟨[0,1,2],[3]⟩⟩,[(72096,.vote 1 2),(4494,.vote 6 7),(5497,.both 6 7),(2546,.successor 7),(4882,.late 3 9),(9466,.late 3 10),(1019,.slope 8 9)],0x10000000c507ca3110000000b73f06a910000000ab5fcbf110000000dabb589910000000b5341fa110000000a76b5c19100000009b8c2161100000009270c0e610000000829d165610000000740fb5cd100000005daeddfc100000004ddb336c10000000434df371100000005a6942271000000030342a081000000049db180e100000001fa6e6da1000000034c259d410000000151a86e01000000034c259d410000000151a86e010000000151a8dca1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,191],⟨[0,1,2,3],[]⟩⟩,[(1777,.height 8),(2544,.height 9),(91320,.vote 1 2),(942,.vote 2 3),(770,.vote 6 7),(224,.vote 7 8),(1656,.both 6 7),(767,.successor 7)],0x100000003ca5f8e81000000034ebf9b810000000475606981000000037e208381000000037e208381000000030280908100000002d69b2201000000028a5c170100000002427b16c100000001d8644901000000018c253e01000000015953598100000001c99ff68100000000fe33af010000000163e42001000000009881400100000000fe40cb410000000065ae460100000000fe40cb410000000065ae46010000000065b8c301000000000000000,0x41004100200280,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,63,255],⟨[0,1],[2]⟩⟩,[(65030,.vote 1 2),(19693,.vote 6 7),(4843,.vote 8 9),(2,.late 2 9),(10431,.late 2 10)],0x10000000cd334fa010000000ba8b767010000000af04ac4110000000a7e3a09910000000c32d605a10000000a7e39570100000009dddadfa10000000953bbc4010000000953bcfc8100000008293e310100000006febe2d010000000725f7ae0100000005fb7a1b0100000004d0fc880100000004d0fc880100000003ba10b90100000005d42aa101000000037f4cc701000000037f4cc7010000000254ddda0100000000001d4c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,255],⟨[0,1,2],[3]⟩⟩,[(84807,.vote 1 2),(3799,.vote 7 8),(4068,.late 3 9),(7325,.late 3 10)],0x10000000b15f589910000000a4c14101100000009d0ba02010000000bab251d7100000009ce5b96d1000000091f3b7771000000088866c3d1000000088c82ca01000000074271f0d100000005f5160ee100000007468df701000000060099240100000004baa45101000000045d951301000000032ee40f810000000346479c010000000274b5b5010000000274b5b50100000001a323ce0100000000e8c5d801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,255],⟨[0,1,2,3],[]⟩⟩,[(1956,.height 8),(1956,.height 9),(90076,.vote 1 2),(3251,.vote 2 3),(2761,.vote 7 8)],0x100000003eab96341000000037b28d1010000000459d528510000000379fc78510000000379fc7851000000030a102051000000030c287581000000029a23c85100000002268cdb61000000029f8a1001000000022f9db80100000001bfb16001000000017513d0010000000117cedc0100000000dfd8b00100000000a7e2840100000000a7e28401000000006fec5801000000006fec5801000000000000000,0x680,9⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,319],⟨[0,1],[]⟩⟩,[(21895,.height 9),(44314,.vote 7 8),(10560,.both 6 7),(16895,.nested 7 8),(6336,.successor 8)],0x100000016ed9e9541000000147b32d041000000147b32d0410000001208c70b4100000015a95290410000001336e6cb410000001336e6cb4100000010c47b06410000000fac900a410000000e684405410000000e6855eda10000000a9b4ef841000000095702f3410000000957099d8100000009134760010000000445cc35010000000cd1502fc100000007839a33210000000783b11681000000037a4b0a0100000006558fb0a1000000028896b8810000000288a90801000000000000000,0x1e000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,383],⟨[0,1],[]⟩⟩,[(19573,.height 9),(5500,.vote 1 2),(13450,.vote 6 7),(44701,.vote 7 8),(11184,.nested 7 8),(5592,.successor 8)],0x1000000189235f20100000016623903010000001662390301000000142099a3910000001777678201000000145b61c501000000145b61c501000000122b64d60100000011c4869b810000000ffb67e7010000000f8922f9010000000e5feefd010000000c2ff20e010000000aeff0ab01000000063fff9c0100000004afffb5010000000beb62c90100000007cfed338100000004afffb501000000031fffce01000000031ff12801000000000000000,0x1a600000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,447],⟨[0,1],[]⟩⟩,[(13612,.height 9),(8772,.vote 1 2),(14336,.vote 6 7),(55733,.vote 7 8),(329,.successor 5),(6724,.both 6 7),(165,.successor 8),(329,.slope 3 4)],0x10000000f52b41e810000000dcd42da810000000dcd42da810000000c47d19681000000100616f8810000000d119b4d810000000d119b4d810000000b9593b4810000000b08fe0fc10000000a3a832cc1000000096c22f68100000007cf00bb41000000070085d841000000063213d98100000008043878c100000004950c4b010000000657b22481000000031db1ad8100000005c6175ea10000000301718a01000000019d078e81000000000000000,0x610c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,511],⟨[0,1],[]⟩⟩,[(12500,.height 9),(33438,.vote 1 2),(7027,.vote 6 7),(47035,.vote 7 8)],0x10000001012d8a2810000000ead37e6810000000ead37e6810000000d3ef96cd10000001026f35d010000000d5bb1e5010000000d5bb1e5010000000bf61129010000000bc3ce56c10000000a90706d01000000098f55558100000009c76524010000000861c4680100000006fc23ac01000000059682f0010000000430e2340100000006c413dd810000000430e234010000000430e2340100000002cb417801000000000000000,0x64000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,87],⟨[0,1],[]⟩⟩,[(396,.height 7),(7740,.height 8),(48731,.vote 1 2),(37978,.vote 5 6),(3222,.vote 6 7),(1933,.slope 7 8)],0x1000000079fb43b0100000006b6ee630100000006b6ee630100000005ce288b01000000079fb43b0100000005ce288b0100000005ce288b0100000004e562b30100000004e562b30100000003fc9cdb01000000022b112b0100000001c78f89010000000184ed6e0100000001424b530100000001f26b3701000000014c477a01000000010a886c0100000000c7e651010000000085443601000000000000000,0x1da380000000000000003a8800000000000000001ee8e00200c003000030000000000,8⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,95],⟨[0,1],[]⟩⟩,[(328,.height 7),(7664,.height 8),(49335,.vote 1 2),(38624,.vote 5 6),(2531,.vote 6 7),(1519,.slope 7 8)],0x1000000079a44a10100000006b59d790100000006b59d790100000005d0f65101000000079a44a10100000005d0f6510100000005d0f6510100000004ec4f290100000004ec4f29010000000407a80101000000023e59b1010000000273318601000000018e8a5e010000000159b28901000000020f6df901000000015f9ea601000000009e877f010000000069afaa01000000000000000,0x3b4e0000000000000000751000000000000000003dd1c0040180060000320000000000,8⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,127],⟨[0,1],[2]⟩⟩,[(62310,.vote 5 6),(3966,.late 2 8),(23805,.late 2 9),(9919,.slope 7 8)],0x1000000197e64d6010000001663dbf5010000001471d606b10000001349531401000000144e4351110000001349531401000000119e7290e1000000102eca3301000000102eca33010000000d1441520100000006df2f900100000009f9b8710100000006df2f900100000003c4a6af0100000004a7d84e01000000031a903401000000031a818e01000000000000000,0x800000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,127],⟨[0,1,2],[3]⟩⟩,[(63920,.vote 5 6),(1983,.late 3 8),(23392,.late 3 9),(10705,.slope 7 8)],0x1000000138a86f90100000011c378d79100000010b48aec0100000011a2f7d53100000010b48aec010000000f2e7ecf610000000dde8edf010000000dde8edf010000000b0892d201000000055c9ab801000000083296c501000000055c9ab80100000002869eab010000000440ef170100000002d5f4ba0100000002d6036001000000000000000,0x1000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,127],⟨[0,1,2,3],[]⟩⟩,[(211,.height 7),(5501,.height 8),(75773,.vote 1 2),(15869,.vote 5 6),(2645,.slope 7 8)],0x100000004446ca50100000003a100b50100000004e7d8950100000003a100b50100000003a100b50100000002fd94c50100000002fd94c501000000025a28d501000000011350f50100000001b6bce501000000011350f501000000006fe5050100000000f521e80100000000a36bf00100000000a36bf001000000000000000,0x10000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,191],⟨[0,1],[2]⟩⟩,[(25138,.vote 1 2),(19431,.vote 5 6),(23903,.vote 6 7),(10191,.wait 6 7 6),(21337,.late 2 9)],0x1000000184f0cf8c100000015ec981dc1000000146df40bf1000000138eb2267100000016fdf4d9010000001381057b6100000012390b2301000000111e90a0610000001155434ca10000000ed7751b8100000009dbd8b941000000075e03d301000000061f20150100000004e03c570100000009136e435100000004c4e9b601000000027dd4e641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,191],⟨[0,1,2],[3]⟩⟩,[(36683,.vote 1 2),(16631,.vote 5 6),(20189,.vote 6 7),(8564,.wait 6 7 6),(17932,.late 3 9)],0x1000000126cf59501000000112b618861000000106fc049410000001352b2d00100000010644280810000000f509f08010000000e63389c810000000e912fbf810000000c792a4a0100000008491f5f0100000006311f0401000000052519bc01000000041914740100000007a0992bc1000000040213c8010000000218005b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,191],⟨[0,1,2,3],[]⟩⟩,[(4720,.height 8),(81282,.vote 1 2),(4037,.vote 5 6),(3755,.vote 6 7),(531,.wait 3 4 3),(894,.successor 5),(2681,.wait 6 7 6),(1787,.successor 7),(313,.slope 3 4)],0x100000004db8d9681000000045f2f258100000004f90fafd1000000041b4657d1000000041b4657d100000003ac61abd1000000042e033ac10000000376685eb1000000024b4096c100000001a3878741000000014fa0690100000000fbaf270100000001a3881b3100000000a7d3de0100000000a7cc37c1000000000000000,0x4824040,8⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,255],⟨[0,1],[2]⟩⟩,[(67474,.vote 5 6),(3444,.successor 1),(3444,.nested 5 6),(25639,.late 2 9)],0x100000019d4cbfa010000001759caf1010000001759d3a81100000014f35108810000001730c6067100000014b5bba70100000014b5c31f61000000123aba9e010000001331102401000000103ae458010000000a7fd10e010000000fc53082010000000c6c7c1a0100000008989cef0100000007d38bb70100000005bb134a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,255],⟨[0,1,2],[3]⟩⟩,[(70823,.vote 5 6),(3089,.successor 1),(3089,.nested 5 6),(22999,.late 3 9)],0x100000014f256ca0100000014f251b21100000012cb1f08a100000014cd7e73b10000001293e2b6c10000001293de5921000000105a4184c1000000113732cc410000000e8f18f681000000096b158c810000000e257274410000000b24f81b8100000007b6051f0100000007054419010000000524036a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,255],⟨[0,1,2,3],[]⟩⟩,[(5523,.height 8),(73772,.vote 1 2),(20705,.vote 5 6)],0x1000000058e20f10100000004f01d4801000000062c249a0100000004f01d480100000004f01d48010000000452199f010000000452199f0100000003b415f60100000002780ea4010000000316124d0100000002780ea40100000001da0afb0100000001da0afb01000000013c075201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,87],⟨[0,1],[]⟩⟩,[(33924,.height 7),(36998,.vote 5 6),(19385,.nested 5 6),(9693,.successor 6)],0x10000002109e3ba010000001d3f50ee010000001d3f50ee0100000019ba123da10000001cb4a8b6c100000018ea15eac100000018ea15eac1000000151f831ec1000000185f746a4100000012f4e8f881000000081fd21501000000120db902c10000000d8a4a4ce1000000056a824a01000000081fc8ed41000000056a85f381000000000000000,0x80000,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,95],⟨[0,1],[]⟩⟩,[(33304,.height 7),(38150,.vote 5 6),(19031,.nested 5 6),(9515,.successor 6)],0x1000000206f3de2010000001cb6681a010000001cb6681a010000001941a11c610000001c2e4a8541000000187574bd41000000187574bd4100000014bc9ef54100000017ed5071c1000000129c21eb8100000007f9c4df01000000129c3c78610000000d4b069f21000000055137ae010000000551340481000000000000000,0x80000,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,127],⟨[0,1],[]⟩⟩,[(24726,.height 7),(75274,.vote 5 6)],0x100000018debfb201000000161b551001000000161b5510010000001357ea6e01000000161b5510010000001357ea6e010000001357ea6e0100000010947fcc0100000010947fcc010000000dd1152a01000000084a3fe6010000000b0daa8801000000084a3fe6010000000586d54401000000000000000,0xc0000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,11],⟨[0],[1]⟩⟩,[(28860,.vote 5 6),(20599,.vote 6 7),(8629,.wait 5 6 6),(16246,.both 6 7),(992,.late 1 6),(24673,.late 1 8)],0x1000000163a7b1de100000014aff9d681000000135c330ae1000000135c330ae1000000107deaf7e100000015afa61bd100000012e7f3a20100000013164414c10000001020d3c8610000000d9fa2e4e10000000ce710104100000007e312bee1000000067388a001000000090d42f5c1000000072b112ba100000005604d06b1000000022685cdc10000000a4ddc6b010000000899ff784100000006737ea70100000002267d04810000000339c6ed010000000226849e01000000000000000,0x23000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,23,13,13],⟨[0],[1]⟩⟩,[(30069,.vote 5 6),(14715,.vote 6 7),(12448,.both 1 2),(9504,.nested 6 7),(11880,.late 1 6),(21384,.late 1 8)],0x10000001d307eca01000000169c0ed8010000001661fed4010000001bf28e5401000000153e3b80010000001bba9de60100000014ca20c4010000001ae2a4f40100000013ea57c80100000011868ab0010000000feeaca0010000000a1729100100000007f75650010000000e504cf28100000008d9ee200100000006a372980100000002a7c7700100000010438734010000000a9f1dc00100000007f756500100000002a7c77001000000084c30e40100000003fbab280100000002a7c77001000000000000000,0x360480000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,15],⟨[0],[1]⟩⟩,[(9670,.vote 1 2),(26448,.vote 5 6),(17938,.vote 6 7),(10281,.both 1 2),(8755,.both 6 7),(9398,.late 1 6),(17510,.late 1 8)],0x1000000185dffe9a1000000122c4e20910000001203d57861000000169c66a461000000112308d5c100000016d77f5241000000107d54e101000000153ab835e10000000fc15a67410000000e2130c1c10000000c9ab02a61000000081d8099c1000000064d5bb0a10000000b6d0abb810000000700918a5100000005406e0e910000000219c93ae100000008671a1931000000064d5479c10000000219c93ae10000000326a306010000000219c20401000000000000000,0x1180012000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,23],⟨[0],[1]⟩⟩,[(4769,.vote 1 2),(12964,.vote 3 4),(30128,.vote 5 6),(15877,.vote 6 7),(8012,.both 1 2),(458,.wait 3 4 3),(6822,.both 6 7),(7324,.late 1 6),(13645,.late 1 8)],0x100000013924d77e10000000fcbcf70810000000fad81886100000014f1dfe27100000010c2892141000000117cfcba610000000ca3f23961000000105589c3210000000c1038bdc10000000b7586bf0100000009d2802ec1000000068c5065c100000004e943254100000008f7b97d510000000583eec6d10000000417bc86b100000001a31b43c100000005baa751e100000004e92e638100000002748c3c6100000001a30c9dc100000001a3152801000000000000000,0xc80009000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,31],⟨[0],[1]⟩⟩,[(39441,.vote 1 2),(21356,.vote 5 6),(10278,.vote 6 7),(7101,.both 6 7),(7623,.late 1 6),(14202,.late 1 8)],0x100000015378764410000001177a1a9e10000001056b13e410000001056b13e410000000de6462b4100000013ebde3f110000000f0b0819110000000f28e576310000000ca98bb4a10000000b75db18410000000a3920a1a1000000069504f241000000051c8fc161000000077e0e1bd100000005d8cc4fd1000000044279326100000001b42feb21000000051c90e04100000001b42feb2100000001b4310a01000000000000000,0x9004c0090000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,55],⟨[0],[1]⟩⟩,[(25468,.vote 1 2),(25664,.vote 3 4),(28999,.vote 5 6),(8121,.vote 6 7),(5874,.late 1 7),(5874,.late 1 8)],0x10000000d212138010000000c6c8c26810000000bd1044c010000000bd1044c010000000a80e760010000000bd1044c010000000930ca74010000000930ca740100000007e0ad880100000007e0ad88010000000690909c01000000054073b00100000003f056c4010000000348484e0100000002a039d80100000001f82b620100000001501cec0100000001f82b620100000001501cec01000000000000000,0x2000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,13,63],⟨[0],[1]⟩⟩,[(20962,.vote 1 2),(25375,.vote 3 4),(30679,.vote 5 6),(12255,.vote 6 7),(2895,.both 6 7),(7834,.late 1 8)],0x1000000092c81b98100000008b41679c1000000084c5fcb810000000855817e4100000007725454b1000000084c5fcb81000000068c1bef81000000069848dde100000005b21078b10000000593a024c100000004cbd8138100000003d35c48c100000002ff67492100000002c89e0c31000000023b4fbb3100000001ae016a310000000126c9906100000000b1d42861000000000000000,0x1001001400000000040400000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,13,77],⟨[0],[1]⟩⟩,[(22499,.vote 5 6),(68,.successor 3),(1853,.both 5 6),(35972,.late 1 6),(39609,.late 1 8)],0x10000003b6542cf2100000036d7970d4100000032f0ecfc2100000032f0ecfc210000002a7c97292100000037216656110000002eaf01d7d10000002eb6cce4f1000000264275a361000000220c26dcb10000001dd203e861000000111bb029910000000ce18a5821000000223b6eee910000001cccdd14c100000015ac40b36100000008da71f60100000010ec9fd2910000000cb2713f91000000087c283321000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,79],⟨[0],[1]⟩⟩,[(21676,.vote 5 6),(74,.successor 3),(2014,.both 5 6),(36141,.late 1 6),(40095,.late 1 8)],0x10000003bee7752c1000000375662364100000033673830c100000033673830c10000002adff90ec100000037a0428a110000002f1b214ae10000002f2399afa1000000269c5a5741000000225cf61f210000001e195731410000001145ff76610000000d02601bc100000025d865c6810000001d19a5a88100000015e776c8f100000008f6411a010000000ccf1ae561000000088fb786c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,95],⟨[0],[1]⟩⟩,[(20597,.vote 5 6),(79,.successor 3),(2163,.both 5 6),(36377,.late 1 6),(40783,.late 1 8)],0x10000003cb613afe1000000380f8156e10000003414405ae10000003414405ae10000002b726d05e10000003857afd0610000002fb81b81310000002fc1345211000000271f59cea100000022d52619510000001e820bb3a10000001188669e710000000d353ddbe100000027eb5821210000001f0de520210000001634fe8791000000091d9f3a0100000008a65f98e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,13,127],⟨[0],[1]⟩⟩,[(23403,.vote 5 6),(8110,.successor 0),(8110,.gap 5 6),(60378,.late 1 8)],0x100000037beb25701000000374ab552410000003173485e0100000033435732010000002c68eb1d81000000342b5e9c010000002d6bf0ee010000002d6bf0ee0100000026ac83400100000023c0057b010000001eea0fc1810000001845a07a01000000126e3a3601000000255d420e010000001db5ccf601000000160e57de010000000d7edb5c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,1],⟨[0],[]⟩⟩,[(20906,.height 7),(14962,.vote 5 6),(42934,.vote 6 7),(291,.successor 3),(291,.successor 4),(7929,.both 5 6),(12686,.nested 6 7)],0x1000000150800e7a10000001441e0b0a1000000124ed0ae21000000124ed0ae210000000f9df3cda100000012ffc77f1100000010573df79100000010573df7910000000dc7b434610000000cdc75f4710000000b0630a1e10000000759635cd100000005831297a1000000061fded1c10000000497efb34100000001d65a28010000000bd83e1fa10000000a0a3afa210000000a0a3afa2100000008448b2da10000000abb31cb1100000008fdd5579100000008fdd55791000000075978a861000000066e3a687100000005832229e100000002c181f8d100000001d65e47a100000002c18cf55100000001d6659aa1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,2],⟨[0],[1]⟩⟩,[(18949,.vote 5 6),(31994,.vote 6 7),(176,.successor 3),(176,.successor 4),(4788,.both 5 6),(12913,.nested 6 7),(6564,.late 1 6),(24441,.late 1 8)],0x10000001cac1a7ca10000001bac58e4a100000019ba8ca2c10000001901d3d14100000015e720d30100000019fa35f7a10000001712ba3dc1000000165a016c4100000013537214410000001209a249810000000f75f424810000000a4ea79d8100000007bafaac010000000896c9d30100000006711677a10000000293a330010000000eca28f4a10000000e222e4ac10000000b989413010000000cc42d7dc10000000a4eb6ec410000000904e7218100000007bb0a948100000003dd8fa5810000000293b44c0100000003dd742e410000000293a1fc81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,3],⟨[0],[1]⟩⟩,[(20548,.vote 5 6),(29178,.vote 6 7),(11172,.nested 6 7),(13965,.late 1 6),(25137,.late 1 8)],0x1000000231db1158100000020ec98b1c10000001f36d64c010000001e970536010000001a883627010000001ffe9ba7810000001c17c0de010000001b77efc801000000176920b90100000015d996020100000012ba8094010000000c7c55b801000000095d404a010000000a679cc40100000007cdb59301000000031f156e01000000112af5dd010000000e0be06f010000000f9b6b26010000000c7c55b8010000000aeccb0101000000095d404a0100000004aea02501000000031f156e0100000004aea02501000000031f156e01000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,5],⟨[0],[1]⟩⟩,[(20869,.vote 5 6),(30076,.vote 6 7),(10901,.nested 6 7),(13627,.late 1 6),(24528,.late 1 8)],0x10000002243f333a10000001fd278e0a10000001dd95778c10000001e7548204100000019e3b03b810000001f383a6fe10000001acd9eb5010000001b698f5c8100000016d7f777c100000015521856c100000012465f93010000000c2ee88d4100000009232fc9810000000a2724dc01000000079d5ba501000000030bbe420100000010c06ff7410000000db4b733810000000f3a9654810000000c2edd90c10000000aa8fe6fc1000000092324cd0100000004918ce841000000030bb3458100000004919d6301000000030bbe4201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,7],⟨[0],[1]⟩⟩,[(20240,.vote 5 6),(23985,.vote 6 7),(229,.successor 3),(229,.successor 4),(6224,.both 5 6),(15008,.nested 6 7),(6313,.late 1 6),(27773,.late 1 8)],0x10000001f7a3da1010000001d6130bac10000001ba47b10010000001ba47b100100000018409e36010000001c7877120100000018afceff0100000018afceff01000000156623340100000013f8f20101000000111e7aec010000000b69a94b01000000088f3a10010000000982d0a301000000072214c20100000002da6b4e010000000cd6f0fe010000000b69aba30100000009fc7a7001000000088f39020100000004479d080100000002da6374010000000447b3010100000002da721a01000000000000000,0x800,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,9],⟨[0],[1]⟩⟩,[(17266,.vote 5 6),(22556,.vote 6 7),(10087,.wait 5 6 6),(17435,.nested 6 7),(2567,.late 1 6),(30089,.late 1 8)],0x10000001c601b29610000001a6a23e36100000018b9cf796100000018b9cf7961000000151383c9610000001d61486e41000000193e484e01000000193e484e0100000015365a10e1000000116d38196100000010f8480d810000000a20a0b961000000087c2406c1000000096d8f180100000007122b520100000002d411540100000010a6fa74410000000dee02fe010000000dee02fe010000000b501d6ae1000000087c14118100000002d4015ec1000000043e19fe0100000002d4115401000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,11],⟨[0],[1]⟩⟩,[(20708,.vote 5 6),(20819,.vote 6 7),(11579,.wait 5 6 6),(17657,.nested 6 7),(29236,.late 1 8)],0x10000001975ad966100000017b44836e100000016313aba6100000016313aba6100000012ecc7de610000001993c0d8e1000000170cbe6301000000161028858100000013691380e10000000fa85502610000000f8742cd81000000091f6f4a6100000007c3a166c100000008a084dc01000000067863a50100000002968e42010000000cb2855b010000000a5a2199e100000007c3980781000000029684e2c100000003e1d5630100000002968e4201000000000000000,0x9000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,13],⟨[0],[1]⟩⟩,[(22516,.vote 5 6),(20325,.vote 6 7),(11319,.wait 5 6 6),(17261,.nested 6 7),(28580,.late 1 8)],0x100000018e370a9e1000000172c20b06100000015b1c27de100000015b1c27de100000012801451e10000001900d69a6100000015916d83810000001688592f0100000012f99576610000000f4e6625e10000000f2e112b8100000008eb09cde100000007970895c1000000086eed8c0100000006533229010000000287adaa010000000c69a287010000000a1eb5a3610000000797082d810000000287ad41c100000003cb847f010000000287adaa01000000000000000,0x9000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,15],⟨[0],[1]⟩⟩,[(29673,.vote 5 6),(16267,.vote 6 7),(10705,.wait 5 6 6),(16325,.nested 6 7),(27030,.late 1 8)],0x10000001789e5baa100000015ea69186100000014849018a100000014849018a1000000117f3a76a1000000176b5124810000001465fb82810000001465fb828100000011f2244e210000000e79e4d4a10000000e5b503e81000000086f3990a1000000072da81f4100000007f9d1140100000005fb5ccf0100000002648b860100000009923bf921000000072dadac8100000002649113410000000396d1490100000002648b8601000000000000000,0x4c000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,23],⟨[0],[1]⟩⟩,[(30188,.vote 3 4),(31538,.vote 5 6),(12200,.vote 6 7),(423,.wait 3 4 3),(6297,.both 6 7),(6760,.late 1 6),(12594,.late 1 8)],0x100000013a60b8e11000000128783f83100000011886cc51100000011886cc5110000000f780bd9610000000f50547bd10000000d32b5b2d10000000d32b5b2d10000000b2254c7210000000a93989f010000000910d02321000000060b318821000000048866d1e1000000051721a47100000003c70378c10000000182ccf0a10000000549cb54d100000004886951410000000244312e910000000182ccf0a10000000182cf7001000000000000000,0x180080000000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,31],⟨[0],[1]⟩⟩,[(30282,.vote 1 2),(10132,.vote 3 4),(22768,.vote 5 6),(8681,.vote 6 7),(4969,.both 5 6),(9257,.both 6 7),(13911,.late 1 8)],0x10000000ecf634f610000000de225aa810000000d29fb0f210000000d29fb0f210000000bd14f2e010000000d41641a610000000a2565b0610000000a2565b06100000008b550c401000000079301e8310000000727518f0100000004621d91910000000393aa028100000003f07ac67100000002fb141a1100000001313c78a100000003939c2521000000013131114100000001313a02a1000000000000000,0x7c0000d3000480000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,55],⟨[0],[1]⟩⟩,[(16734,.vote 1 2),(20512,.vote 2 3),(31002,.vote 3 4),(18849,.vote 5 6),(6376,.vote 6 7),(3264,.late 1 7),(3264,.late 1 8)],0x100000008c136000100000007a2197001000000074bad00010000000690e8800100000005d62400010000000690e88001000000051b5f8001000000051b5f800100000004609b000100000004609b000100000003a5d6800100000002eb12000100000002304d80010000000175890001000000011826c00100000000bac48001000000011826c00100000000bac48001000000000000000,0x8840000000000200000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,1],⟨[0],[]⟩⟩,[(47824,.height 8),(6232,.wait 6 7 6),(45944,.nested 7 8)],0x100000030eb717f310000002e57b353410000002a480fdd410000002a480fdd4100000023a30216010000002a549af50100000023b3bb8b0100000023b3bb8b010000001d239596010000001cf9c5f1810000001671fcb701000000165089cd010000000fc063d8010000001825de980100000012374bb6010000000c48b8d401000000025d321a01000000006b9310010000002e9bc8a731000000282e308d41000000282e308d4100000021beec4e01000000283abba50100000021cfa5c30100000021cfa5c3010000001b754956010000001b4b79b18100000014f979ff0100000014d80715010000000e7daaa80100000016e3256801000000112a5c0e010000000b7192b40100000001860bfa01000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,2],⟨[0],[1]⟩⟩,[(8268,.wait 6 7 6),(45099,.nested 7 8),(46633,.late 1 9)],0x10000002cb05a5d010000002d676b340100000029bb79c32100000026e5af9b91000000233d2cae4100000026a5af156100000023535ce4c100000020ce376c410000001cf0cc14010000001cb9538bc10000001661dad64100000016357a69410000000fd2e99881000000168898410100000010fc63ddc10000000b702f7a8100000002b5071d010000000057c6b4010000002b84a656010000002804983f2100000021b22e844100000021c85ebac10000001b91b144010000001b5a38bbc1000000152ea36041000000150242f3410000000ecb957c8100000015814425010000001020f31bc10000000ac0a21281000000020579b501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,3],⟨[0],[1]⟩⟩,[(7552,.wait 6 7 6),(44979,.nested 7 8),(47469,.late 1 9)],0x10000002d902802710000002bb4d3ac610000002a821aa38100000027ae3ede7100000023ed393641000000276d0459e100000024017d8641000000217e0f81c10000001d85f17d010000001d5346b50100000016e1dcd3c100000016b95433c1000000103dc82a81000000176d7a010100000011b5ba27c10000000bfdfa4e8100000002f59ed801000000008e7a9c0100000027b9b59781000000216c117841000000218055c8410000001b4c070d010000001b195c450100000014ef2fb1c100000014c6a711c10000000e9258568100000015c20a2d01000000105187a1c10000000ae105168100000001d8a9a001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,5],⟨[0],[1]⟩⟩,[(7510,.wait 6 7 6),(45016,.nested 7 8),(47474,.late 1 9)],0x10000002d8bb535810000002a1e0e471100000027a98d49d10000002a7e017e5100000023e8bee90100000027682c31410000002178f0da4100000023fce65e410000001d80d51b810000001d4e72766100000016dc74ee4100000016b42603c1000000103814c101000000177215340100000011b8b95e010000000bff5d880100000002ef546681000000008ca5dc0100000027bec43251000000216fd48b010000002183fc00410000001b4e3dab810000001b1bdb066100000014f0306c4100000014c7e181c10000000e92232d0100000015cc23a00100000010591ab8010000000ae611d00100000001d608ae81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,7],⟨[0],[1]⟩⟩,[(7478,.wait 6 7 6),(45096,.nested 7 8),(47427,.late 1 9)],0x10000002cb26ca5410000002a06c7fcb10000002792e649d10000002792e649d100000023d42cc00100000026b0097641000000216323bd41000000216323bd410000001d6cdcbb810000001d3ab10c6100000016c9584b4100000016a13558c10000001025d3db01000000176b63560100000011b1e2e1010000000bf8626c0100000002decafa810000000085618201000000217bf5f7010000001b5756b3810000001b252b046100000014f683044100000014ce6011c10000000e95af550100000015db3ed00100000010646f1c010000000aed9f680100000001d407f681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,9],⟨[0],[1]⟩⟩,[(31860,.vote 7 8),(1339,.wait 6 7 6),(18020,.nested 7 8),(9576,.late 1 7),(34133,.late 1 9),(5072,.slope 6 7)],0x10000002932fc2571000000265c1b8b41000000241972be21000000241972be210000001f084bb7e1000000258423a2910000002020b9c0910000002020b9c0910000001ac0e7c7310000001a13a661e100000015dd825ce100000014f545fd7100000010973b3a11000000120214aa010000000e680f11010000000ace0978010000000900f453910000000399fe4601000000154f2b679100000011b8c0a89100000011b8c0a8910000000e25edd2310000000b0f878ae100000007963f8b11000000073419d8010000000567136201000000039a0cec010000000399f86341000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,11],⟨[0],[1]⟩⟩,[(30581,.vote 7 8),(4047,.wait 6 7 6),(19432,.nested 7 8),(6265,.late 1 7),(34899,.late 1 9),(4776,.slope 6 7)],0x100000026f5556d4100000024806b0261000000225f739ee10000002234af9a910000001d8f336bb10000002294abba110000001ecb712b110000001db5770f1100000019b19a4f3100000018d6e0c50100000015017f596100000013f771a2b10000000ff394e2d1000000114924ea010000000dd41d88010000000a5f16260100000008a49d99d1000000037507620100000010f753a3110000000d980078310000000aa2693361000000074f026dd100000006ea0ec401000000052f8b130100000003750762010000000375104c41000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,13],⟨[0],[1]⟩⟩,[(30235,.vote 7 8),(4713,.wait 6 7 6),(19789,.nested 7 8),(5450,.late 1 7),(35103,.late 1 9),(4709,.slope 6 7)],0x1000000267ab288c100000023e32b14f100000021ca4a785100000021f5d79f010000001d35147e71000000222e4470a10000001d5f4406c10000001e7a5982410000001971399c61000000188b19d33100000014cd39f86100000013ba9ef0f10000000fcc948691000000111d662f010000000db11e2e410000000a44d62d81000000088eb0e231000000036c462c0100000010c940d2410000000d764402610000000a88677461000000073de5189100000006d893ab0100000005226ec041000000036c49d581000000036c4755c1000000000000000,0x1000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,63,15],⟨[0],[1]⟩⟩,[(29468,.vote 7 8),(6501,.wait 6 7 6),(20706,.nested 7 8),(3239,.late 1 7),(35571,.late 1 9),(4515,.slope 6 7)],0x100000024f613e3510000002298f132d1000000209723e491000000209723e4910000001c3094ba7100000020bb94ebd10000001c6537fdd10000001c6537fdd100000018b46724b100000017b01b96910000001433de27a1000000130ae189510000000f5a10b031000000109d1510010000000d4a750d8100000009f7d50b01000000084e70c87100000003529506010000000d135d8fb10000000a3c1f15a1000000070b9c213100000006a555fe0100000004fc007e810000000352aaff0100000003529200c1000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,23],⟨[0],[1]⟩⟩,[(20254,.vote 7 8),(14306,.wait 6 7 6),(24378,.nested 7 8),(519,.late 1 7),(40544,.late 1 9)],0x100000027ccf54fc10000002555c40021000000233622eac1000000233622eac10000001e9f5085c1000000230c694ea10000001e7596e9a10000001e7596e9a10000001a0528e8610000001c2fbcf17100000016e2a0a7c1000000173006586100000012113ae3a100000010b474f3010000000e74258c810000000ad71b3f010000000908a121e1000000039d06a4010000000f8a25b3710000000c0b8cbbc10000000c58f26c610000000908aa49a1000000056b94f281000000039d0df701000000039d13dd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,31],⟨[0],[1]⟩⟩,[(21557,.vote 5 6),(6960,.vote 6 7),(21927,.vote 7 8),(9103,.wait 6 7 6),(15248,.nested 7 8),(25205,.late 1 9)],0x10000001c269baf710000001a82a747f10000001934f77fd10000001934f77fd100000016266b16b100000019bf2dd29100000016ee0ee39100000016ee0ee39100000014355dd2b100000012b595ea3100000011483ed1610000000e9707e9310000000c4b66c4510000000a46989e0100000008e6f9f80100000006ad3b7a01000000059059b1510000000239be7e010000000a9b03576100000006ad39724100000003569dbd010000000239be7e010000000239bc7641000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,55],⟨[0],[1]⟩⟩,[(39461,.vote 1 2),(29276,.vote 3 4),(3100,.vote 5 6),(4564,.vote 7 8),(3055,.both 6 7),(7192,.nested 7 8),(11912,.late 1 9),(1440,.slope 6 7)],0x10000000cc8c0e6310000000b9a2cf9610000000afc794c610000000afc794c6100000009a7ab34610000000b73f2ce3100000008ca569e3100000008ca569e31000000077bf51f61000000078453f3010000000620ba6e31000000065abd069100000004df572ef10000000498c1173100000003c48d5c31000000032a372c6100000002a32b2f71000000010e14a00100000003307f2691000000023c239ef1000000010e0dec61000000010e0dec61000000000000000,0x800000000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,63],⟨[0],[1]⟩⟩,[(18601,.vote 1 2),(21114,.vote 3 4),(29824,.vote 5 6),(13011,.vote 6 7),(7986,.vote 7 8),(1597,.both 6 7),(2555,.nested 7 8),(5314,.late 1 9)],0x1000000072ed6738100000006dd278cc10000000696cd8d810000000696cd8d810000000602205e110000000696cd8d810000000566bbc1810000000566bbc18100000004d20e921100000004aefda9010000000436a9f581000000037eebdd0100000002ffe0bc61000000025ce194d100000001f28975d1000000019dd365a1000000013ff60661000000009ddf0a010000000126439e6100000000621551a1000000006218fb21000000000000000,0x61000000140400004000a8000000000000000000000000000008840000080000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,79],⟨[0],[1]⟩⟩,[(41897,.vote 5 6),(29052,.late 1 8),(29052,.late 1 9)],0x1000000373222740100000033b4ffcf0100000030b3c40c0100000030b3c40c010000002a3565a40100000030b3c40c010000002a3565a4010000002a3565a40100000023b7073c0100000023b7073c010000001d38a8d4010000001c2399180100000015a53ab00100000019f979a00100000015a53ab001000000103bec040100000009bd8d9c01000000067e5e68010000000cfcbcd00100000009bd8d9c01000000067e5e6801000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,95],⟨[0],[1]⟩⟩,[(42431,.vote 5 6),(28785,.late 1 8),(28785,.late 1 9)],0x100000036b045d301000000333b58804100000030412e8d0100000030412e8d0100000029d217470100000030412e8d0100000029d217470100000029d2174701000000236300010100000023630001010000001cf3e8bb010000001be164da0100000015724d94010000001be164da0100000015724d94010000001015ba2f0100000009a6a2e901000000066f17460100000009a6a2e901000000066f174601000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,127],⟨[0],[1]⟩⟩,[(48771,.vote 5 6),(20657,.late 1 8),(27267,.late 1 9),(3305,.slope 7 8)],0x10000002d867dce010000002aa5d60e81000000282b5ff201000000282b5ff20100000022d0421601000000282b5ff20100000022d042160100000022d04216010000001d75243a010000001d75243a01000000181a065e010000001697e92701000000113ccb4b01000000172da2028100000011d28426810000000c77664a810000000808acca01000000055b1ddc01000000055b1ddc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,191],⟨[0],[1]⟩⟩,[(15302,.vote 5 6),(25255,.vote 6 7),(19214,.wait 6 7 6),(40230,.late 1 9)],0x100000029b3f8e04100000027499578010000002534fb8e410000002534fb8e4100000020b5fe3c410000002534fb8e4100000020b5fe3c4100000020b5fe3c410000001c6a9128810000001c70cc810100000018ad3e79a100000016e21116410000001296a402810000000de41472010000000b8aceaa01000000093188e201000000111cacc1a100000008fdfaa40100000004b28f9081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,63,255],⟨[0],[1]⟩⟩,[(38380,.vote 5 6),(6524,.successor 0),(6524,.gap 5 6),(48572,.late 1 9)],0x100000031e8a45001000000318b4fdb810000002cd84ff6010000002e4d9e5e0100000028dff66a010000002eaaf1f801000000293d4a0401000000293d4a040100000023cfa21001000000221f7558010000001e61fa1c010000001896fe8e0100000013e3fdce010000001d543d6001000000172bee38010000001048f7dc010000000ed3a974010000000adb4fe801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,79],⟨[0],[1]⟩⟩,[(21669,.vote 5 6),(4055,.gap 5 6),(33083,.late 1 6),(41193,.late 1 8)],0x10000003a8f6369010000003619aaff81000000324255bd01000000324255bd0100000029f54811010000003668dc93010000002e1bcee7010000002e1bcee70100000025cec13b0100000021a83a65010000001d81b38f01000000110e1f0d010000000ce79837010000001d078e070100000015e2ab728100000009351516010000000c73948201000000084d0dac01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,15,95],⟨[0],[1]⟩⟩,[(20662,.vote 5 6),(4301,.both 5 6),(33059,.late 1 6),(41661,.late 1 8),(316,.slope 3 4)],0x10000003aef5aa6210000003672cf1221000000329599062100000032959906210000002a3bd7662100000036cb8700d10000002e7acfd4d10000002e7acfd4d1000000263324046100000022215fd9b10000001deb774c610000001149b0fa910000000d13c69e210000001ee450f1d1000000162aa21e61000000094fdc8e01000000086bd85721000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,23,15,127],⟨[0],[1]⟩⟩,[(26635,.vote 5 6),(7767,.successor 0),(7767,.gap 5 6),(57830,.late 1 8)],0x10000003564947e8100000034f56947c10000002f5d288701000000311996f1010000002aa30f5f0100000031f7ce26010000002b814694010000002b81469401000000250abf020100000022b6899d010000001e512b2181000000173f78a90100000011a7284c010000001c74c3e70100000015200520010000000ced0f2401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,23],⟨[0],[1]⟩⟩,[(21250,.vote 1 2),(27296,.vote 2 3),(22707,.vote 3 4),(9273,.vote 5 6),(4865,.wait 3 4 3),(4257,.nested 5 6),(10352,.late 1 7)],0x10000000b1cb91001000000092e42166100000008b243d04100000006e4ca8d810000000647ce908100000005b44d47c1000000047a554dc1000000047a554dc100000003dd5950c100000006611d279100000003ea00738100000003308f5fb1000000015cc23a0100000002f937969100000001307bff8100000001307d45c1000000000000000,0x220000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,1],⟨[0],[]⟩⟩,[(23040,.height 7),(15885,.vote 5 6),(38090,.vote 6 7),(579,.wait 3 4 3),(8618,.both 5 6),(13789,.nested 6 7)],0x1000000173ceceea10000001674908be1000000144590bd41000000144590bd41000000114e348be100000014e317c6c100000011fdda160100000011fdda16010000000f189c65410000000e798867a10000000c682e15c100000008456feaa1000000063413f1c1000000052b657bd1000000021158b2010000000ce63174a10000000af7819c410000000af7819c410000000908d1c3e10000000b9508a5c100000009b8774e0100000009b8774e0100000007dbe5f641000000073cd1f8a1000000063423ffc1000000031a122da10000000211628dc100000002115ee441000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,23,31,2],⟨[0],[1]⟩⟩,[(32616,.vote 6 7),(848,.wait 3 4 3),(12617,.both 5 6),(20187,.nested 6 7),(33732,.late 1 8)],0x10000001e78b9f6c10000001e0bf176f10000001bbf4166310000001a753965a1000000176634d3510000001a2478733100000017503c1791000000162f751711000000131306fb51000000132c8507f10000000f232507b10000000c1c23621100000009151a1121000000079194cdc100000003070d1601000000106c3693f10000000fa30d0e310000000ccd8706510000000cb78e4a9100000009fddfb9510000000a175dc5f100000007918450b1000000048a82ab110000000306ffe5210000000307038ea1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,3],⟨[0],[1]⟩⟩,[(32240,.vote 6 7),(448,.wait 3 4 3),(6665,.both 5 6),(17812,.nested 6 7),(8934,.late 1 6),(33901,.late 1 8)],0x10000002562f440410000002332e7edd1000000217c6bc7f1000000205937ca410000001c2301449100000020481c8af10000001c4a8300710000001b4bb58271000000170e68987100000016c6af2fb100000011fb2761110000000e62903f510000000ac9e8fca100000008fd8a88c100000003989eb6010000001319f0eff10000000f8cd5c7910000000fb45783710000000c448c76710000000bfcd30db100000008fd9a9a1100000005650378510000000398ab90a100000003989ceaa1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,5],⟨[0],[1]⟩⟩,[(31280,.vote 6 7),(559,.wait 3 4 3),(8324,.both 5 6),(18711,.nested 6 7),(6740,.late 1 6),(34386,.late 1 8)],0x10000002429f594c1000000216f89aac10000001f50931b21000000208279a7210000001b56a171410000001f2ea1a7010000001a6315a3610000001b6ebf5de1000000166048eba10000001630c507a10000001184d2d4e10000000e03d5d5410000000a82e1af0100000008c2628ca10000000380ee4201000000127ec09f210000000f135f8a410000000f2b7d76e10000000bdd7e25a10000000badfa41a100000008c27f2fe100000005418230410000000381052b010000000380fa2e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,7],⟨[0],[1]⟩⟩,[(26259,.vote 6 7),(928,.wait 3 4 3),(13807,.both 5 6),(22092,.nested 6 7),(36914,.late 1 8)],0x100000020f7fcb4910000001eda5509210000001cf41f1fe10000001cf41f1fe1000000199b3f93910000001c4cbce81100000018472b921100000018472b921100000014df9de51100000014fb85a6d10000001090a738710000000d4091db3100000009f0695a6100000008484a747100000003501f24010000000e02d295910000000aef4079110000000b0b283ad10000000848595e7100000004f844013100000003502b126100000003501c6c61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,9],⟨[0],[1]⟩⟩,[(16364,.vote 5 6),(24194,.vote 6 7),(11272,.both 5 6),(18035,.nested 6 7),(30135,.late 1 8)],0x10000001a8ea4274100000018bf6d29a1000000173078d241000000173078d24100000013d24d7d410000001ba859f4c100000017c92f8d8100000017c92f8d8100000013ea052641000000108bd636c1000000103a42dc0100000009a0176fc1000000081d1dd38100000006c2f43e4100000002b45e18010000000f7cb288c10000000cf7b72d810000000cf7b72d810000000a72bbd241000000081d28940100000002b461a38100000002b4654d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,11],⟨[0],[1]⟩⟩,[(19894,.vote 1 2),(14037,.vote 5 6),(22196,.vote 6 7),(8319,.both 5 6),(13311,.nested 6 7),(22242,.late 1 8)],0x100000016165808a100000012441b2fe1000000111da57ca1000000111da57ca10000000ea14c36a10000001687078441000000118e54f84100000010cfeaa1c10000000eb2c687010000000c36714ed10000000bfa34d221000000071ac2067100000005fd1e76e100000004fd8cda7100000001ff093201000000099230304100000007b626580100000005fd193c2100000001ff0c12e100000001ff011661000000000000000,0x10000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,13],⟨[0],[1]⟩⟩,[(17344,.vote 1 2),(13875,.vote 5 6),(20022,.vote 6 7),(9246,.both 5 6),(14794,.nested 6 7),(24719,.late 1 8)],0x1000000188bf84141000000144cca2da1000000130589874100000013058987410000001042522a4100000018359d498100000012af2e8f810000001382cfce810000001055c7d2010000000d928c33a10000000d4fa2a24100000007e53aace100000006a7cd0fc1000000058bd2fe710000000237e9be010000000aa328d681000000089215b90100000006a7e568410000000237f993c10000000237f240c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,15],⟨[0],[1]⟩⟩,[(30775,.vote 1 2),(11903,.vote 5 6),(17407,.vote 6 7),(7569,.both 5 6),(12110,.nested 6 7),(20235,.late 1 8)],0x1000000141810ee21000000109e1974010000000f9235cc210000000f9235cc210000000d4f483b2100000013d15fd5410000000f4b84b3410000000f4b84b3410000000d5f3534c10000000b1c4548f10000000ae57ecee1000000067694e9510000000572bd0ca1000000048a50460100000001d0ea8e0100000007040043c10000000572bf24e100000001d0e7f0a100000001d0ef43a1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,23],⟨[0],[1]⟩⟩,[(24510,.vote 3 4),(20534,.vote 5 6),(8743,.vote 6 7),(11361,.wait 3 4 3),(7745,.nested 6 7),(9681,.late 1 6),(17426,.late 1 8)],0x10000001712d76b010000001698b9180100000015505845010000001550584501000000138dd91f0100000010c6c9f1410000000f044acb410000000f044acb410000000d41cba541000000132901ac710000000cfbbc77010000000b6ee2c401000000067dde3b810000000568e0cf010000000229f386010000000b962d5771000000067de1e501000000060601f5010000000229f72f810000000229f38601000000000000000,0x20400000,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,31],⟨[0],[1]⟩⟩,[(33147,.vote 1 2),(18821,.vote 3 4),(12361,.vote 5 6),(8834,.vote 6 7),(5089,.both 5 6),(8142,.nested 6 7),(13605,.late 1 8)],0x10000000e9e1811c10000000dccf798e10000000d18da12c10000000d18da12c10000000b939c13c10000000d18da12c10000000a0e5e14c10000000a0e5e14c100000008892015c100000007785aadf1000000075385a8e1000000045877905100000003a9c286a1000000030d7dcb810000000138986a0100000003a9bc6ae1000000013891b2a100000001389905a1000000000000000,0x100080000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,23,31,55],⟨[0],[1]⟩⟩,[(24340,.vote 1 2),(29111,.vote 2 3),(34077,.vote 3 4),(5138,.vote 6 7),(12,.late 1 7),(7322,.late 1 8)],0x10000000950edfe01000000080e5e73c100000007ad465a0100000006db72880100000006099eb60100000006db7288010000000537cae4010000000537cae4010000000465f71201000000042f82a4010000000394234001000000035daed20100000002e9114e01000000027473ca0100000001a2f7dc01000000000107ac010000000000afc801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,63],⟨[0],[1]⟩⟩,[(21360,.vote 1 2),(29836,.vote 2 3),(36514,.vote 3 4),(5550,.vote 6 7),(1,.late 1 7),(6737,.late 1 8)],0x100000008a70ac801000000077eb1c54100000007257d9c010000000664b7060100000005a3f070010000000664b7060100000004e329da0100000004e329da01000000042263440100000004354d100100000003619cae010000000390e52c0100000002d01e960100000002423dc90100000001817e860100000000000ea601000000000000000,0x10000000,6⟩,
  ⟨⟨[0,0,1,1,7,23,31,95],⟨[0],[1]⟩⟩,[(23409,.vote 5 6),(1068,.wait 3 4 3),(15899,.both 5 6),(13913,.late 1 6),(45711,.late 1 8)],0x1000000311e7700610000002d843b9c610000002a71be0de10000002a71be0de100000023c5051b610000002d227340c10000002697264cc10000002697264cc1000000200bd958c10000001d584955d100000019e1f87aa10000000f7edd16f10000000c088666e1000000156d68b4d10000000a379aba0100000006ecb909e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,31,127],⟨[0],[1]⟩⟩,[(9155,.height 0),(56764,.vote 5 6),(34081,.late 1 8)],0x10000002247964b0100000022479201a10000001e788598010000001e788598010000001aa974e5010000001e788598010000001aa974e5010000001aa974e50100000016da64320100000016da643201000000130b537f010000000f3c42cc010000000b6d3219010000000b6d321901000000079e216601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,23,55],⟨[0],[1]⟩⟩,[(15393,.vote 1 2),(30977,.vote 2 3),(29271,.vote 3 4),(7873,.wait 3 4 3),(16485,.late 1 7)],0x10000001128ab5f410000000e143fa7c10000000d4f2231810000000a6bfd2fc100000009759903c1000000087f3c5a0100000006927402010000000692740201000000059c0fd60100000009a479a7a10000000586eb3d0100000007030a68b100000003af477e0100000001ecc0d5c1000000000000000,0x800000,6⟩,
  ⟨⟨[0,0,1,1,7,23,63],⟨[0],[1]⟩⟩,[(30729,.vote 1 2),(20948,.vote 2 3),(33347,.vote 3 4),(2114,.successor 0),(1057,.successor 2),(11805,.late 1 7)],0x10000000c3f826e010000000b0bfe8e2100000009d881060100000008a500520100000007717f9e010000000996edea0100000006b6f5b601000000063dfeea01000000050a7e36010000000546f99c0100000003f53b350100000003f53b350100000002a37cce01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,1],⟨[0],[]⟩⟩,[(23753,.height 6),(65690,.vote 5 6),(10557,.nested 5 6)],0x100000014a59c7481000000140e97910100000011b285d7c100000011b285d7c10000000ebf6f3b0100000011b285d7c10000000ebf6f3b010000000ebf6f3b010000000bcc589e410000000bcc589e4100000008d942018100000002f314c80100000008d9495481000000075fbd1bc1000000075fbd1bc100000005e630e301000000075fbd1bc100000005e630e30100000005e630e301000000046ca4aa41000000046ca4aa4100000002f3187181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,2],⟨[0],[1]⟩⟩,[(51882,.vote 5 6),(6232,.nested 0 1),(12888,.nested 5 6),(28998,.late 1 7)],0x1000000162b1e33410000001934c2cbc1000000159aedf8010000001323ce960100000012011ba40100000012f6ba0f0100000012011ba4010000000fe42550010000000e674950010000000e674950010000000acd76fc010000000399d254010000000acd797bc100000009008dd2010000000733a4a8010000000733a4a8010000000566bb7e010000000566bb7e010000000399d25401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,3],⟨[0],[1]⟩⟩,[(42585,.vote 5 6),(17666,.nested 5 6),(39749,.late 1 7)],0x10000002121d555b10000001f2d66ad210000001d9d865c810000001c76b1110100000018adf094010000001c61a1d4c100000018adf0940100000017b139c10100000013be5acb8100000013be5acb810000000ecec5030100000004ef9972010000000c56ed4d8100000009df243e0100000009df243e0100000007675b2e8100000007675b2e8100000004ef921f01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,5],⟨[0],[1]⟩⟩,[(45284,.vote 5 6),(16836,.nested 5 6),(37880,.late 1 7)],0x10000001f92fe85610000001d15892b010000001b200bc8010000001c3906ef010000001784d9e4010000001b0bf9d7810000001694029e010000001784d9e40100000012d0acd90100000012d0acd9010000000e1c7fce0100000004b425b8010000000bc282eb01000000096868bc01000000096868bc01000000070e4e8d01000000070e4e8d0100000004b4345e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,7],⟨[0],[1]⟩⟩,[(54298,.vote 5 6),(14062,.nested 5 6),(31640,.late 1 7)],0x10000001a20a2a641000000184b0cc70100000016a82bc00100000016a82bc00100000013a50c860100000016651e390100000012dbe3f10100000012dbe3f1010000000fb73df3810000000fb73df3810000000bc96f610100000003edd23c0100000007db95d20100000005e4b05d8100000005e4b05d8100000003edcae901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,9],⟨[0],[1]⟩⟩,[(7918,.vote 2 3),(31759,.vote 5 6),(14194,.nested 2 3),(14194,.nested 5 6),(31936,.late 1 7)],0x100000018c9156e410000001710f2650100000015cfac2a8100000011d87043810000000edf0aa9410000001cc058a84100000017cb51710100000013d4158a010000000fdcdd4c810000000be5a165810000000be5a50f0100000003f73494010000000edf20a2410000000be5b3b50100000007ee77ce0100000005f2d9da8100000003f73be701000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,11],⟨[0],[1]⟩⟩,[(33665,.vote 2 3),(13564,.vote 5 6),(12417,.nested 2 3),(12417,.nested 5 6),(27938,.late 1 7)],0x100000015aec46621000000142dbad5c10000001314acaf410000000f7ef1b8410000000d0274bda10000001848e19b4100000014d0c1608100000010a6fee7810000000de07f16410000000a685d06c10000000a685edb8100000003781e66010000000a68662e8100000005343317410000000378220f81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,13],⟨[0],[1]⟩⟩,[(22470,.vote 1 2),(13550,.vote 2 3),(23003,.vote 5 6),(3814,.gap 1 3),(5828,.nested 2 3),(9642,.nested 5 6),(21694,.late 1 7)],0x100000012ecdedd810000000e488f5f410000000dc028e3810000000cf98c29810000000a1a19a04100000015e38383010000000e8f154d010000000e5266a2010000000ac686dc810000000814e091810000000814e43b0100000002b19ef801000000063d89ba01000000040a79708100000002b1a64b01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,31,15],⟨[0],[1]⟩⟩,[(50772,.vote 2 3),(11517,.vote 5 6),(8873,.nested 2 3),(8873,.nested 5 6),(19965,.late 1 7)],0x10000000f7ebbb4210000000e6b93bba10000000da2ba19410000000b12e77941000000094c0d84a1000000113af15ae10000000e6113f5010000000be66e798100000009eab1654100000007700be9c10000000770066b81000000027ab0780100000003b7f83941000000027aa57b81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,1],⟨[0],[]⟩⟩,[(23968,.height 7),(15952,.vote 5 6),(38076,.vote 6 7),(7859,.nested 5 6),(14145,.nested 6 7)],0x1000000194dde80d10000001888352781000000163fa68c41000000163fa68c4100000013361dc7e1000000162ce9cb81000000131a02a6c1000000131a02a6c100000010071b820100000010778806810000000d2c6a9f8100000006962fd1810000000751aad041000000057d3ebca10000000232139a010000000e537c7ed10000000c5e4e57410000000c5e4e57410000000a6dcf5fe10000000c4b9196810000000a51b43ec10000000a51b43ec10000000857d6e70100000008c8436b8100000006962fd1810000000232089d81000000034b2de1c100000002321e9681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,2],⟨[0],[1]⟩⟩,[(5863,.vote 5 6),(27160,.vote 5 7),(11449,.nested 5 6),(20608,.nested 6 7),(34920,.late 1 8)],0x100000020fa4c3b110000002085f3f4810000001e24401b810000001cd3561b8100000019aecd0c410000001ca73395a1000000199d3b6da100000018766eada10000001522c355a10000001591ef1cc100000010fa2efc6100000007ff46c8810000000ccbb145410000000998c653810000000332f070010000001220b9fc8100000011587e5b810000000e7c8384410000000e6af1e5a10000000b89f205a10000000bf91dccc100000008fad5e4610000000332e1ca0100000004cc582d410000000332e57381000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,3],⟨[0],[1]⟩⟩,[(20897,.vote 5 6),(20122,.nested 5 6),(28727,.nested 6 7),(30253,.late 1 8)],0x10000001bb53c9b410000001aa3fd45a100000019e0f1b7c1000000180182bb8100000015c9ea2ac100000017af4a74210000001581f3ed0100000013e70282810000001152efa0c10000001272c897c10000000db3d7d0010000000435f640810000000949270681000000064ddfdb010000000057518401000000185802e5c1000000146ca41ac10000001424addd0100000010215252c100000011412b49c10000000cade344010000000387533881000000086edb3c81000000059f3cd301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,5],⟨[0],[1]⟩⟩,[(22170,.vote 5 6),(19370,.nested 5 6),(28492,.nested 6 7),(29968,.late 1 8)],0x10000001b8cd61f81000000196e547a0100000017e196200100000019bd19150100000015af01bd410000001791708c0100000013d22727810000001569bbf98100000011448d60810000001259a46f810000000da9ea4f01000000044a760e0100000008f151ac8100000006125d7b01000000005475180100000018410a2901000000145d2d5d410000001417e79981000000101cf38c8100000011320a9b810000000cac8b070100000003a18bde01000000081e2cf0810000000569734b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,7],⟨[0],[1]⟩⟩,[(8663,.vote 5 6),(21606,.vote 5 7),(8371,.nested 5 6),(19681,.nested 6 7),(5766,.late 1 6),(35911,.late 1 8)],0x10000002654c5b3c100000023ed3fca4100000021c57dc32100000021c57dc3210000001dd710d481000000215481e6410000001cac1e6f410000001cac1e6f4100000018907ff50100000018e963158100000013973743810000000911bcede10000000e82bb11c10000000ae20cc28100000003a0b024010000001124a856810000000dae6f89010000000e0752a9810000000a857ee98100000003a0b3cd81000000057102b7c100000003a0ac7a81000000000000000,0x80,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,9],⟨[0],[1]⟩⟩,[(22060,.vote 5 6),(29827,.vote 6 7),(4194,.nested 2 3),(10782,.both 6 7),(11574,.late 1 6),(21563,.late 1 8)],0x10000001e5b645ab10000001c2156d2210000001a88a3aa01000000192aaa288100000015ab0ba6610000001c46129641000000183059112100000017045ea2210000001339a3b8c10000001249a82cc10000000f859515c100000007c2c6b64100000007f0900d110000000677a2f67100000002963d5ac100000010a1fe7de10000000dd763a6210000000cab6937210000000a2bccfb2100000007c2dd058100000002964c00c10000000296450401000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,11],⟨[0],[1]⟩⟩,[(19507,.vote 5 6),(25662,.vote 6 7),(8720,.nested 5 6),(18277,.both 6 7),(27834,.late 1 8)],0x10000001ac410f85100000019209f098100000017b021274100000017a35177910000001491604b9100000017a1bebb1100000014bf0f03b1000000147230e591000000117c49a6a100000011f9073ea10000000e9e5224a1000000074f2bb461000000083a20fd110000000617488121000000026fb93c210000000b002a133100000008f5415431000000074f267041000000026fb93c21000000026fb3f801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,13],⟨[0],[1]⟩⟩,[(19739,.vote 5 6),(26089,.vote 6 7),(8615,.nested 5 6),(18058,.both 6 7),(27500,.late 1 8)],0x10000001a71d9533100000018c6c777a1000000175ab5902100000017675df381000000145232a301000000175927f7710000001433635e61000000147f55b2a1000000114694848100000011c1d197010000000e716b09c10000000738b946c10000000820c79611000000060484cbf1000000026838e0410000000ade7231a100000008d9cd73a10000000738c0690100000002684786410000000268315c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,15],⟨[0],[1]⟩⟩,[(20438,.vote 5 6),(27777,.vote 6 7),(8236,.nested 5 6),(17261,.both 6 7),(26287,.late 1 8)],0x1000000193e21eb5100000017aef9bf710000001652f6e5110000001652f6e511000000136cb49591000000163f540a11000000134f404d11000000134f404d11000000108378ada100000010f949cfa10000000dce4d81a100000006e7246f6100000007c52b7ad100000005c0b05d61000000024d1107210000000875bd14b100000006e71a6c41000000024d026121000000024d15aa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,23],⟨[0],[1]⟩⟩,[(20447,.vote 5 6),(21845,.vote 6 7),(9865,.nested 5 6),(17757,.nested 6 7),(30087,.late 1 8)],0x10000001d68645f210000001baa610be10000001a1c0f62810000001a1c0f628100000016e0312e4100000019da344101000000167d687c01000000167d687c0100000013209cb70100000014abbf800100000010896256810000000844a80381000000092fe459c100000006e3e8f96100000002c1873c010000000b06662e010000000844cca28100000002c1998b81000000042266514100000002c1998b81000000000000000,0x200,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,31],⟨[0],[1]⟩⟩,[(8790,.vote 1 2),(31587,.vote 5 6),(17957,.vote 6 7),(6627,.nested 5 6),(13889,.both 6 7),(21151,.late 1 8)],0x100000015b2d822c100000012fae228d100000011e2de087100000011e2de08710000000f928006c100000013428ec4c10000000f6c3264c10000000f6c3264c10000000d0f0fd7c10000000da8465fe10000000b1bbd6ca1000000058dd80ee100000006407ef51100000004a0ef59a100000001d9f2afa1000000058de55dc100000001d9f2afa100000001d9fffe81000000000000000,0x180000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,1],⟨[0],[]⟩⟩,[(47807,.height 8),(6232,.wait 6 7 6),(45962,.nested 7 8)],0x100000030e26d04c10000002e5253ef810000002a434df2010000002a434df20100000023a593a9010000002a3dbacb01000000239d36ee81000000239d36ee810000001cfcb312010000001d1e25fc01000000166ce8aa810000000fbbab590100000018226fb0010000001234385b810000000c46010701000000025930b6010000000069925e010000002e9dc7ffc10000002833721c010000002833721c0100000021ca810201000000282ddef50100000021c224478100000021c22447810000001b56699a010000001b77dc840100000014fb6861810000000e7ef43f0100000016e5b89601000000112c4a70810000000b72dc4b0100000001860bfa01000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,2],⟨[0],[1]⟩⟩,[(8454,.wait 6 7 6),(45007,.nested 7 8),(46539,.late 1 9)],0x10000002c8bd3cdb10000002d5fdba96100000029b5d1424100000026c6ae9c0100000023443129e100000026897790610000002338d92a4100000020b5049bc10000001cc37112010000001cf0d110810000001664b8f9010000000fd8a0e1810000001665ce010100000010e244dac10000000b5ebbb48100000002c070b2810000000057a968010000002b7db7ed6100000027ff823a4100000021b9b6d5e100000021ae5ed6410000001b64cb72010000001b922b70810000001531e80d010000000ed1a4a981000000155ed1c90100000010071d56c10000000aaf68e48100000002111de281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,3],⟨[0],[1]⟩⟩,[(7798,.wait 6 7 6),(44857,.nested 7 8),(47345,.late 1 9)],0x10000002d693521210000002babeee4210000002a79fab941000000278d58f18100000023f212da610000002750e5e6a100000023e79c31c10000002165ecf4410000001d5c3770010000001d8612128100000016e5bfff8100000010456dec81000000173f874f0100000011933ccf410000000be6f24f810000000304c9c681000000008e5d500100000027b228294100000021716ef2610000002166f849c10000001b22c230010000001b4c9cd28100000014f37967810000000e9a55fc8100000015946f5f01000000102f5387410000000aca37af8100000001e80f2681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,5],⟨[0],[1]⟩⟩,[(7775,.wait 6 7 6),(44884,.nested 7 8),(47341,.late 1 9)],0x10000002d6413b66100000029fafb140100000027883cd8e10000002a7551fbe100000023ed535691000000274bc6d5010000002160d2768100000023e2e494810000001d576bae810000001d8126b6c100000016e0d04ca1000000104079e2810000001740b39a010000001193ac81010000000be6a5680100000002ffcd0e41000000008c97360100000027b65dede10000002174aae391000000216a3c21810000001b250ed6810000001b4ec9dec100000014f4bf0fa10000000e9ab44081000000159aedf8010000001034327a010000000acd76fc0100000001e69ea241000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,7],⟨[0],[1]⟩⟩,[(7830,.wait 6 7 6),(44921,.nested 7 8),(47250,.late 1 9)],0x10000002c7f41e5f100000029e04374c1000000276eb9a381000000276eb9a38100000023d6cb436100000026918555410000002149afff410000002149afff410000001d432778010000001d6d2e128100000016cf08a0810000001030e32e810000001729ba410100000011809cbe410000000bd77f3b8100000002f4984a810000000085443601000000217f1850610000001b2e16a0010000001b581d3a8100000014fc99e3810000000ea1168c810000001599ed9f0100000010337237410000000accf6cf8100000001ea0fde81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,9],⟨[0],[1]⟩⟩,[(8645,.wait 6 7 6),(43290,.nested 7 8),(48065,.late 1 9)],0x10000002e03d916410000002a88244071000000280bd044d1000000280bd044d10000002215b662a10000002ba4fb9a31000000251032abb1000000251032abb10000001e7b69bd310000001c3e8b74f100000017fdd406110000001151d7e031000000151bc1d10100000011e99378810000000c4c20690100000003f9df947100000001113a4a0100000026947f54810000002088538b010000002088538b010000001a7c27c18100000014872f2f610000000e63d02e810000000f3e81bf810000000a29abd501000000021d122cc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,11],⟨[0],[1]⟩⟩,[(8709,.wait 6 7 6),(43368,.nested 7 8),(47923,.late 1 9)],0x10000002d43ec82010000002a653b4b3100000027eac89251000000278362d85100000021f87ea4e1000000287e16c43100000024f44a00310000002287e7a4310000001e630249310000001c255e4bf100000017e919c191000000114072db3100000014f8b5a60100000011ccfaea010000000c34ddd20100000003ef250e710000000104a3a201000000209a9f79810000001a8ba99381000000149412dce10000000e6dbdc7810000000f4161d5010000000a2b968e010000000221139cc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,13],⟨[0],[1]⟩⟩,[(8722,.wait 6 7 6),(43376,.nested 7 8),(47902,.late 1 9)],0x10000002d3ee93f5100000029f920cde1000000277ef5412100000027e65fdd2100000021f4a9e8c10000002879b267e1000000228415c3e100000024f0956be10000001e5fd8dde10000001c2229716100000017e6846da1000000113e5fc1e100000014f3460c0100000011c892fc010000000c3160440100000003ee166a610000000102fad401000000209cefd7010000001a8db0b3010000001495d9acc10000000e6f326b010000000f411fea010000000a2b6a9c010000000221e3e781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,15],⟨[0],[1]⟩⟩,[(8758,.wait 6 7 6),(43419,.nested 7 8),(47823,.late 1 9)],0x10000002cdcae4aa100000029e5a82cc1000000276c885e61000000276c885e6100000021e476a2e100000027cc379b610000002273fd7e610000002273fd7e610000001e5251f1a10000001c143683a100000017db0a1da10000001134c0972100000014dfbf448100000011b8a539c10000000c246e0e8100000003e82d8a2100000000fbffb8010000001a9649ae01000000149d01b6010000000e74b80b810000000f42a5edc10000000a2c6e9e81000000022424b681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,23],⟨[0],[1]⟩⟩,[(9204,.wait 6 7 6),(43295,.nested 7 8),(47502,.late 1 9)],0x10000002c169d62f100000029584f76c100000026e36f940100000026e36f940100000021cc1f00210000002673faa7c10000002124ef9dc10000002124ef9dc10000001bd5e493c10000001e72a21d4100000017d5384e810000001137ce7fc100000016e643bf010000001168e14dc10000000beb7edc8100000003fcfae24100000000f0b9fa010000001ad442020100000014af3530410000000e8a285e81000000141415d1010000000f0f105cc10000000a0a0ae88100000002400ebb01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,31],⟨[0],[1]⟩⟩,[(20431,.vote 7 8),(8625,.wait 6 7 6),(24229,.nested 7 8),(825,.late 1 7),(40189,.late 1 9),(5702,.slope 6 7)],0x100000026ed5adc010000002469c375a1000000224ac871e1000000224ac871e10000001d9cf01c310000002283c65fc10000001dee5addc10000001dee5addc10000001958ef5bc100000018e19a02f10000001587f5f361000000103e5f9c11000000107b8217810000000e44e3c5410000000ab3ac338100000008eb2b6cb100000003913d10010000000ad43ec361000000075346f4110000000559cb1d41000000039132138100000003914c13c1000000000000000,0x800,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,1],⟨[0],[]⟩⟩,[(31829,.height 9),(7764,.vote 7 8),(6297,.gap 6 8),(23769,.nested 7 8),(30341,.nested 8 9)],0x1000000244907a3610000002296ff93e10000001fe1610ca10000001fe1610ca10000001b79ba75e10000001fe1610ca10000001b79ba75e10000001b79ba75e1000000171213df21000000171213df2100000012aa6d48610000000eecc9086100000011e40867410000000e308a6b810000000b270ec68100000004c9772d61000000026c0e21810000000a74286f81000000074e61238100000002129af601000000005524e001000000224a2a63610000001e0d163ca10000001e0d163ca100000019d00215e10000001e0d163ca100000019d00215e100000019d00215e10000001592edef210000001592edef210000001155d9c8610000000dc2c7f861000000108f74e7410000000d06895b810000000a27a0268100000003f49afd6100000001c1c461810000000974b9cf8100000006a41763810000000168513601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,2],⟨[0],[1]⟩⟩,[(6021,.gap 6 8),(26738,.nested 7 8),(33042,.nested 8 9),(34199,.late 1 10)],0x10000002406758df100000024a03ce62100000021ef254d410000001fc7b2a5c10000001d305ea2c10000001fa04f07810000001d305ea2c10000001b57b337c1000000187197f841000000187197f84100000013b2d14dc10000000fb34960c100000013769254810000000f640ec9010000000c10c9fb0100000004b73e90c1000000026d4569010000000af01c9d0100000007fcdbe30100000001dceeba010000000042343e010000002313037221000000208305f8410000001be5596cc10000001be5596cc10000001747ace1410000001747ace14100000012aa0055c10000000ecb9287c1000000126dc15c810000000e7c57f0010000000b4a2d41010000000411bbf5c100000001e8dced010000000a297fe30100000007787367010000000158863e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,3],⟨[0],[1]⟩⟩,[(5480,.gap 6 8),(27981,.nested 7 8),(32365,.nested 8 9),(34175,.late 1 10)],0x100000023be8be6d1000000227bc99941000000219ed722a10000001f82b0efe10000001ce597dfe10000001f5c1bec410000001ce597dfe10000001b169bb461000000182c589d21000000182c589d210000001373195a610000000f81fcd561000000139965bc410000000f7cef31810000000c289b6481000000047f38d461000000025f68d3810000000b7b334d8100000008a07ec1810000000208b4c801000000006791ac010000001f6535f0a10000001adfbf83e10000001adfbf83e1000000165a491721000000165a49172100000011d4d2aa610000000e177efb6100000011fb1f0c410000000e127157810000000af1e66081000000037c4ca6610000000190457b810000000a447e498100000007d15b69810000000139917001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,5],⟨[0],[1]⟩⟩,[(5456,.gap 6 8),(28006,.nested 7 8),(32371,.nested 8 9),(34167,.late 1 10)],0x100000023ba0bb5e10000002142bbbd410000001f7e664de1000000219aa623210000001ce1967be10000001f57cf75810000001b128457610000001ce1967be1000000182886d4a1000000182886d4a1000000136f772d610000000f7eb80aa1000000139a5944010000000f7d628cc10000000c28bc5a01000000047bf7b321000000025e2de2810000000b77d6b50100000008a0ae5d010000000205bb10010000000066c498010000001f656cdf210000001adfbf83e10000001adfbf83e1000000165a1228a1000000165a1228a100000011d464cd610000000e1707f6a100000011ff46e4010000000e15b278c10000000af46e9201000000037b0c37210000000190a4b2810000000a4388ed0100000007d3252d01000000013831e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,7],⟨[0],[1]⟩⟩,[(5477,.gap 6 8),(28012,.nested 7 8),(32394,.nested 8 9),(34117,.late 1 10)],0x10000002317202d01000000213151a5610000001f6da5ab410000001f6da5ab410000001cd27c36410000001ed32e36410000001b0315d7410000001b0315d741000000181ab0a7c1000000181ab0a7c10000001362e519410000000f73750bc1000000138aab98010000000f6f92c8810000000c1cd57a01000000047326ecc10000000255ecd9010000000b6e23cc010000000898c18e0100000001fe94020100000000629742010000001ae587ec41000000165f07fec1000000165f07fec100000011d88811410000000e1a63a4c100000012004e90010000000e168161810000000af50fb401000000037cacc7c10000000190be55010000000a465e060100000007d3930a010000000139657e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,63,9],⟨[0],[1]⟩⟩,[(6454,.gap 6 8),(27934,.nested 7 8),(31934,.nested 8 9),(33678,.late 1 10)],0x1000000229296bb81000000201ab561010000001e5cd93e410000001e5cd93e410000001a271bc101000000210a13f1c10000001c622201410000001c6222014100000017ba3010c100000015f15e43c100000013123e20410000000f3218de4100000010c024e4810000000e99ab43010000000b722c830100000004529ba0410000000203fc49010000000bdbf9790100000008959491010000000238e2c4010000000063cae0010000001ee53821c10000001a6f2ba1410000001a6f2ba14100000015f91f20c1000000118312a0410000000dd4d2ce410000000d3c6533010000000a46cbe3010000000359207041000000013c6689010000000ab098d90100000007cdfed10100000001714d0401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,11],⟨[0],[1]⟩⟩,[(6492,.gap 6 8),(27918,.nested 7 8),(31970,.nested 8 9),(33620,.late 1 10)],0x1000000220c57aac100000020078eff410000001e4a776ec10000001dfe3e7e410000001a1641ca010000001ebcccd7810000001c51ecd5c10000001a889732c100000017ab61c84100000015e20c25410000001304d6bac10000000f25fb0fc100000010ac1df0810000000e88a55a010000000b638683010000000449862fc100000001fa8b4b010000000bcf0aed010000000889adb10100000002304d8001000000005e69ec010000001a79db39c10000001602852241000000118b2f0ac10000000ddb8855c10000000d3e32a0010000000a4848bf01000000035d7d61c1000000013db773010000000ab3cd290100000007ccd9d901000000017379a801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,13],⟨[0],[1]⟩⟩,[(6434,.gap 6 8),(27506,.nested 7 8),(31927,.nested 8 9),(34134,.late 1 10)],0x100000022d8b74ee1000000207fe952e10000001ebc03bb210000001f08226ce10000001ac55f80410000001f7a5077810000001b378d8ae10000001d0045b561000000184b54be2100000016829c93a1000000139663c6e10000000fa62fcd2100000011383f0c210000000f041a45610000000bcbfa51a100000004b2d3e3a10000000248c674210000000c07e07c8100000008abf41b01000000026a0d6f81000000007e491a010000001a88d8336100000016130bc921000000119d3f5ee10000000dec2ff2210000000d536f06c10000000a5a73a00100000003771d22a1000000015588dc810000000a8fb1ff0100000007af61e7010000000170280c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,15],⟨[0],[1]⟩⟩,[(6456,.gap 6 8),(27511,.nested 7 8),(31947,.nested 8 9),(34085,.late 1 10)],0x1000000228dcd4c91000000206ed41a010000001eab9493e10000001eab9493e10000001ab65121810000001ef7bf7aa10000001b28917ba10000001b28917ba1000000183de430e10000001674e2c861000000138a357da10000000f9b4cefa1000000112b5d51610000000ef9652ea10000000bc331c8a100000004aa633ea10000000243b267a10000000c0195288100000008a46a2c810000000266170801000000007a565c0100000016175f92e100000011a0dc0da10000000def1eada10000000d539ccd810000000a5a94958100000003788b58a100000001556b90810000000a9292148100000007afbd748100000001716a5001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,23],⟨[0],[1]⟩⟩,[(6754,.gap 6 8),(27310,.nested 7 8),(31950,.nested 8 9),(33986,.late 1 10)],0x10000002206635061000000200f0598810000001e4d1599410000001e4d1599410000001aa6d311010000001e00e8ddc10000001a348ff7c10000001a348ff7c100000016683711c100000018314376c10000001380645e410000000f92db604100000012b79ea9c10000000ec7fb57410000000b9bae1f4100000004aa70fa410000000235bb45410000000c03ccc901000000088a5d7901000000026b77fc0100000000748038010000001625027ac100000011ae637e410000000dfb1a9c4100000010e8f88d810000000d339557010000000a41883b010000000387306e4100000001501599010000000aa64c210100000007a15d09010000000182778c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,31],⟨[0],[1]⟩⟩,[(6538,.gap 6 8),(27483,.nested 7 8),(31999,.nested 8 9),(33980,.late 1 10)],0x100000021be21ffe10000001fb3d0b5610000001df1f50be10000001df1f50be10000001a25c817e10000001df1f50be10000001a25c817e10000001a25c817e100000016599b23e100000016599b23e100000013724e1b210000000f85d41c21000000110b915d410000000edf5212810000000bade5d181000000049a949d210000000238c1ce810000000bee036481000000089071de810000000258d0980100000000715a8e0100000011ace3e3210000000df9172b210000000d529521810000000a59d62781000000037f323a2100000001560cb2810000000a99f3ba8100000007adbcc28100000001761b7c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,63],⟨[0],[1]⟩⟩,[(22216,.vote 7 8),(15826,.vote 8 9),(10775,.nested 8 9),(13469,.late 1 7),(13469,.late 1 8),(24244,.late 1 10)],0x10000003514035a7100000031f1456cc10000002f4bad6e010000002f4bad6e0100000029759f24010000002f910a634100000029d8b6394100000029d8b639410000002420620f410000002372f9aa210000001e680de5410000001996ef2f410000001a311269c100000015fa1826c100000012102f81010000000f0d7e7221000000090817c0810000000d8c291f010000000786c183010000000786c183010000000302b3ce010000000f0d79de4100000009081417010000000786bcef210000000302b024810000000786c183010000000302b3ce010000000302b3ce01000000000000000,0x200,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,63,87],⟨[0],[1]⟩⟩,[(33112,.vote 5 6),(15530,.vote 7 8),(809,.nested 7 8),(15905,.late 1 8),(17726,.late 1 9),(16917,.late 1 10)],0x1000000339f938fa100000030969638210000002df962f3a10000002df962f3a100000028533257a10000002df962f3a100000028533257a100000028533257a100000022ad01bba100000022ad01bba10000001d06d11fa1000000176669d6610000001cc0a25b7100000017e513ae0100000012e7f05a610000000c9aa964010000000973ff0b010000000c9a98e9410000000973f14f6100000005abff6d0100000003c7ff9e0100000012d68c24c10000000f145b57c10000000b57f3dd8100000003c7ff9e0100000003c7f4a181000000000000000,0x120000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,95],⟨[0],[1]⟩⟩,[(33147,.vote 5 6),(15072,.vote 7 8),(3672,.nested 7 8),(11753,.late 1 8),(20014,.late 1 9),(16343,.late 1 10)],0x100000031660597810000002e8281ec410000002c05956d810000002c05956d8100000026a52543810000002c05956d8100000026a525438100000026a52543810000002144b519810000002144b519810000001be444ef81000000169e1867810000001c45a0080100000016e52fde010000001243a073010000000c2d1813010000000921d039810000000c2d2e0c010000000921e28901000000057abb1f0100000003a7276a010000000e67f1c5010000000af558f20100000003a718c40100000003a7276a01000000000000000,0x9000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,127],⟨[0],[1]⟩⟩,[(6252,.vote 1 2),(25228,.vote 7 8),(13944,.vote 8 9),(12128,.nested 7 8),(27288,.late 1 9),(15160,.late 1 10)],0x10000002e744cb6010000002adb82d20100000028a98bc00100000028a98bc00100000023eb19500100000029b5da460100000023eb19500100000023eb1950010000001f2ca6e0010000001f2ca6e0010000001a6e34700100000016068108010000001d7aebb80100000018bc7948010000001454c5e0010000000bdc1e18010000000a2a62f0010000000b4b8a60010000000878a7c801000000051531780100000003637650010000000a2a62f00100000003637650010000000363765001000000000000000,0x4800,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,191],⟨[0],[1]⟩⟩,[(10987,.vote 1 2),(23871,.vote 6 7),(15787,.both 6 7),(16947,.late 1 9),(32408,.late 1 10)],0x1000000336f6aa0410000002e9128a9d10000002c03c0a9f10000002c03c0a9f10000002661cdc0a10000002e210256d100000026c570bc5100000026c570bc51000000214161eb5100000020b43750d10000001bde85b8410000001707278c81000000168573834100000012c51023410000000f25df6131000000163ac69fd10000000dca250a810000000f5bd939a10000000798a831e10000000dca2b5951000000073e66900100000009784ffbd100000003c9b7120100000003c9bc1de1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,255],⟨[0],[1]⟩⟩,[(67953,.vote 1 2),(11631,.vote 7 8),(8972,.late 1 9),(11443,.late 1 10)],0x100000018cc8d7e01000000154e45fe4100000014400049e100000014400049e100000011f9825401000000168479910100000011f451b70100000011f451b7010000000fac3dca010000000fb1d956010000000d6429dd010000000b0bde05610000000d69c569010000000b21b17c0100000008d99d8f0100000007b27dcd0100000005b431d081000000051d8c240100000003d6291b0100000003d6291b01000000028ec61201000000020161c801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,319],⟨[0],[1]⟩⟩,[(4436,.nested 7 8),(2218,.successor 8),(32224,.late 1 7),(26680,.late 1 8),(34442,.late 1 10)],0x10000005975d2360100000053d98bbac10000004f05bf2f810000004f05bf2f8100000044528649d10000004fa5bf6401000000453718de01000000453718de010000003ac8725801000000393871d4c10000003059cbd201000000279d5e2f81000000254c9198010000001e77dab201000000180253790100000018023d80010000000acdcee00100000020698299010000001201c06f810000001201ae20010000000733df40010000001201c06f810000000733ede6010000000733df4001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,383],⟨[0],[1]⟩⟩,[(50000,.late 1 8),(50000,.late 1 10)],0x1000000649534e0010000005e9413040100000059682f000100000059682f00010000004e3b29200100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d60010000002cb41780010000003b9aca0001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,447],⟨[0],[1]⟩⟩,[(783,.height 9),(50000,.late 1 7),(49217,.late 1 10)],0x100000059682f00010000005373164aa10000004e3b2920010000004e3b292001000000430e23400100000053d1ac100100000048a4a6300100000048a4a630010000003d77a0500100000037e11d6001000000324a9a70010000002cb4178001000000218711a0010000001bf08eb001000000165a0bc0010000002540be400100000010c388d0010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,63,511],⟨[0],[1]⟩⟩,[(1330,.height 6),(10524,.nested 0 1),(88146,.late 1 10)],0x1000000603f8f7b41000000613ea826f10000005998e9d5b100000056e214bb310000004f95bb74a100000056af7ef3010000004fa04d59010000004d461d310100000045a05f8d01000000458d58f2010000003ba071c10100000031b38a90010000003b1b438401000000314162ee01000000276782580100000027c6a35f010000001d8da1c20100000027c6a35f010000001d8da1c2010000001dd9bc2e0100000013b3c12c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,87],⟨[0],[1]⟩⟩,[(44870,.vote 5 6),(27565,.late 1 8),(27565,.late 1 9)],0x1000000345ee58701000000310f79bf410000002e359d59010000002e359d5901000000280c552b010000002e359d5901000000280c552b01000000280c552b0100000021e30cfd0100000021e30cfd010000001bb9c4cf0100000014899b440100000018a520b80100000014899b44010000000f67347301000000093dec45010000000629482e010000000c52905c01000000093dec45010000000629482e01000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,95],⟨[0],[1]⟩⟩,[(45456,.vote 5 6),(27272,.late 1 8),(27272,.late 1 9)],0x100000033d06398010000003089f9c2010000002db7df68010000002db7df6801000000279f5b38010000002db7df6801000000279f5b3801000000279f5b38010000002186d708010000002186d708010000001b6e52d8010000001451b8a0010000001a6a3cd0010000001451b8a0010000000f3d4a78010000000924c6480100000006188430010000000924c648010000000618843001000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,127],⟨[0],[1]⟩⟩,[(52010,.vote 5 6),(16882,.late 1 8),(26366,.late 1 9),(4742,.slope 7 8)],0x10000002915596801000000267c91fe01000000244003980100000024400398010000001f6aadc80100000024400398010000001f6aadc8010000001f6aadc8010000001a9557f8010000001a9557f80100000015c00228010000000f3a55a201000000146cd58b010000000f977fbb010000000ac229eb01000000074000b80100000004d555d00100000004d555d001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,31,23,63,191],⟨[0],[1]⟩⟩,[(6478,.vote 5 6),(22092,.vote 6 7),(23088,.wait 6 7 6),(48342,.late 1 9)],0x10000002e1e842c010000002b376f91c100000028b770ca0100000028b770ca0100000023505d68010000002b4bfe5a0100000025e4eaf80100000025e4eaf801000000207dd796010000001e273fc0010000001b54b9ee010000001656313e0100000010b12aaa010000000ddea4d8010000000b0c1f0601000000148ff8ae010000000ace26c40100000005a5069401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,63,255],⟨[0],[1]⟩⟩,[(42309,.vote 5 6),(6108,.successor 0),(6108,.nested 5 6),(45475,.late 1 9)],0x10000002f5dd2d0c10000002ef43d23e10000002a8df219010000002beb72c10100000026ddadeb810000002bdce2ba0100000026c7d5e10100000026c7d5e10100000021b2c90801000000220a2932010000001cc96c4401000000129f5292010000001bf891780100000016091436010000000f3f268b010000000de1a5e3010000000a2a19b201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,87],⟨[0],[1]⟩⟩,[(22895,.nested 5 6),(11447,.successor 6),(12796,.late 1 6),(52862,.late 1 8)],0x10000003b0e68be81000000374e4953c100000033e90bd98100000033e90bd9810000002ce46f652100000032f3688c810000002b9ceafe810000002b9ceafe8100000024466d7081000000281cf65ec10000001edb3236c10000000de29ee9010000001edb42154100000017247205210000000941c90a010000000de2a810c10000000941c56081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,95],⟨[0],[1]⟩⟩,[(22016,.nested 5 6),(11008,.successor 6),(14224,.late 1 6),(52752,.late 1 8)],0x10000003c14025db1000000384c062fa100000034d555cba100000034d555cba10000002dc4cdf40100000033b63860010000002c3a0580010000002c3a05800100000024bdd2a001000000290de340010000001f1a0940010000000dfeea900100000020a8235001000000175386f00100000009549c600100000009549c6001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,23,127],⟨[0],[1]⟩⟩,[(27407,.vote 5 6),(7686,.successor 0),(7686,.nested 5 6),(57222,.late 1 8)],0x10000003610dfdae1000000358c08c9c10000003002c86e0100000031ba9452010000002b5e9b74c100000031a84128810000002b431eb6810000002b431eb68100000024ddfc4481000000254bef3d810000001eafd34f0100000011779b72010000001ccd28138100000015552633010000000cca44e401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,23,13,11,0,0,0,0,0] [0,0,1,1,7,31,31,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.all validated4)) (Vetted.join (Vetted.all validated5) (Vetted.join (Vetted.all validated6) (Vetted.all validated7)))) (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.all validated11) (Vetted.join (Vetted.all validated12) (Vetted.all validated13))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))) (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19)))) (Vetted.join (Vetted.join (Vetted.all validated20) (Vetted.join (Vetted.all validated21) (Vetted.all validated22))) (Vetted.join (Vetted.all validated23) (Vetted.join (Vetted.all validated24) (Vetted.all validated25)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.all validated27)) (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30)))) (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.join (Vetted.all validated32) (Vetted.all validated33))) (Vetted.join (Vetted.all validated34) (Vetted.join (Vetted.all validated35) (Vetted.all validated36))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))) (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42)))) (Vetted.join (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45))) (Vetted.join (Vetted.all validated46) (Vetted.join (Vetted.all validated47) (Vetted.all validated48)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H1_R1.H3 := by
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
