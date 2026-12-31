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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,31,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,31,63],true⟩ [⟨[],[0]⟩]]],.leaf ⟨[0,0,1,1,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,2,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,2,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,10],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,5,31],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,2,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,10],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,2,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,0],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,3,1,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,17],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,1,31],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,3,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,3,5,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,7],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,31,31,0,0,0,0,0,0] [0,0,1,3,5,5,7,111,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,31,31],⟨[],[0]⟩⟩,[(10248,.height 6),(10248,.height 7),(62423,.vote 2 3),(6832,.vote 6 7),(10248,.nested 3 4)],0x100000013c1a8be0100000012532980010000000f2cde5e010000000d2bc5d4010000000a4ec758010000000896fb740100000015c2c148010000000e50f86c010000000b73f9f001000000092994c00100000006df2f900100000006df2f9001000000024a653001000000024a653001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63],⟨[],[0]⟩⟩,[(18570,.height 7),(67819,.vote 2 3),(13610,.vote 3 4)],0x10000001433034c01000000121fb88e01000000100c6dd0010000000df92312010000000c73c074010000000a6075b6010000000e870b32010000000a6075b6010000000a6075b601000000084d2af801000000084d2af8010000000639e03a010000000426957c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,9],⟨[],[0]⟩⟩,[(4302,.height 2),(38720,.height 5),(5351,.vote 3 4),(17209,.gap 2 4),(17209,.nested 3 4),(17209,.successor 4)],0x10000001a71c9cbc10000001a71cc8ae100000010d40cb7c100000010d40e8c810000001006e5cc0100000007364dcf0100000015a2eeeb410000000c0530ece10000000c052c590100000004cede8a010000000c0530ece100000004cee2338100000004cede8a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,11],⟨[],[0]⟩⟩,[(45664,.height 5),(15195,.vote 3 4),(26094,.nested 3 4),(13047,.successor 4)],0x10000002014022b810000001d2977ab010000001c6ed42081000000198449a0010000000e94b82c010000000aef8a2101000000184d3df0810000001239ef5ec10000000aef8a2101000000074a5c1601000000074a636901000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,13],⟨[],[0]⟩⟩,[(36654,.height 5),(6286,.vote 2 3),(6062,.vote 3 4),(7968,.successor 1),(22311,.gap 2 4),(6375,.nested 3 4),(14343,.successor 4)],0x100000017e712d9610000001568d0af210000000dedc845610000000b6f7b1ea1000000109f7c4c01000000077af7ef01000000141b2511410000000942f1ab810000000c779d390100000004fca54a0100000004fca54a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,15],⟨[],[0]⟩⟩,[(34823,.height 5),(65177,.vote 3 4)],0x10000001b3e0ee3010000001759c39e010000001759c39e0100000013757859010000000f912d14010000000bace1cf010000000f912d14010000000bace1cf010000000bace1cf0100000007c8968a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,0],⟨[],[0]⟩⟩,[(26555,.height 5),(29429,.vote 1 2),(16960,.vote 4 5),(573,.nested 1 2),(644,.successor 2),(9740,.both 3 4),(16099,.nested 4 5)],0x100000013dd58f9810000000ecd1bc4810000000ecd3259c10000000baf73b4e100000009591b4d810000000702deea0100000007ca5612c100000005d7bc246100000002564c10010000000a8428b98100000007ca37948100000007ca4e29c100000005d7b58ce100000003815d2581000000025646ca01000000038174f34100000002564a7381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,0],⟨[0],[]⟩⟩,[(14806,.height 4),(48951,.vote 0 1),(21437,.vote 3 4),(9111,.nested 3 4),(5695,.slope 2 3)],0x100000005ba4f5dc100000004e119498100000003d18a3e8100000005175ff0c100000003d18a3e81000000043e3c2c01000000032ead21010000000145deda0100000004745e344100000001e8b2cfc10000000145cc8a8100000000a2dd1d8100000001e8b2cfc10000000145cc8a8100000001e8ce47010000000145deda01000000000000000,0x21082,6⟩,
  ⟨⟨[0,0,1,2,1],⟨[],[0]⟩⟩,[(11198,.height 5),(52002,.vote 1 2),(28458,.vote 4 5),(197,.successor 2),(5364,.both 4 5),(2780,.slope 3 4)],0x100000007768d72a100000004ea8680a1000000046dd94ce100000003993d49a10000000469a94a810000000367e96781000000036f7d46610000000284520ea1000000016462308100000000eeb3d141000000004f9bb28100000000eeb3d141000000009f250681000000009f12a801000000000000000,0x62060800,7⟩,
  ⟨⟨[0,0,1,2,2],⟨[],[0]⟩⟩,[(5454,.height 3),(22236,.height 5),(44021,.vote 1 2),(4278,.vote 4 5),(7229,.nested 1 2),(12005,.nested 4 5),(4776,.slope 3 4)],0x10000000f505b25210000000a9400fa410000000e96b92c21000000097b4ba261000000066f1daea1000000066f18306100000009fa89cac100000005b77c198100000002496c2a010000000832ffc0010000000430e5dd810000000249612d8100000005731b378100000002495d8401000000000000000,0xc0,5⟩,
  ⟨⟨[0,0,1,2,3],⟨[],[0]⟩⟩,[(1113,.height 4),(17186,.height 5),(58908,.vote 1 2),(4772,.vote 4 5),(11365,.both 4 5),(6656,.slope 3 4)],0x10000000a6983a24100000006526fe0410000000593f827310000000476b23d61000000059400ad410000000476b10a6100000005053e271100000003b82bff21000000017ce0cc2100000000be817221000000017cef7221000000017cdc0001000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,2,5,0],⟨[],[0]⟩⟩,[(37315,.height 6),(25370,.vote 5 6),(514,.successor 2),(13996,.both 4 5),(22805,.nested 5 6)],0x10000001e2c36c641000000198540ad0100000018dfb1b1e100000014b1b2c30100000014c54612010000001080fdd0a10000001054cdeec10000000d1687460100000009f5af15010000000acf96fd01000000081bb8ff61000000033e44d4010000001054d898c10000000e3ef2ebc10000000d16971bc10000000af6e447010000000b27e7e281000000086551bea10000000699ff72c100000004fadb34010000000379256d0100000004dd6c69c1000000033e4f2b81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,2,5,0],⟨[0],[]⟩⟩,[(13982,.height 5),(36506,.vote 0 1),(11699,.vote 3 4),(23318,.vote 4 5),(157,.nested 0 1),(276,.successor 1),(197,.successor 2),(5357,.both 3 4),(8508,.nested 4 5)],0x10000000a66b5e62100000009c9eb45b10000000890c05fb1000000092d6d6561000000075779c761000000061e30231100000004e4fa409100000003abb7792100000004143e8ec1000000030f1d68610000000139398c0100000007f463c3a10000000581cfb62100000004e50515b1000000044876f5b100000004e523fb6100000003abcd23610000000272837f1100000001d5ea6291000000013944612100000001d5f908910000000139446121000000000000000,0x300000,5⟩,
  ⟨⟨[0,0,1,2,5,1],⟨[],[0]⟩⟩,[(22000,.height 6),(11583,.vote 1 2),(18521,.vote 4 5),(25589,.vote 5 6),(307,.successor 2),(307,.successor 3),(8344,.both 4 5),(13350,.nested 5 6)],0x10000001437102c01000000106f43d3010000000dd6a84d810000000d88c41e010000000e803633810000000b99bbbd0100000008da48188100000007bbd9ae0100000005ccdbca010000000671ef250100000004d569a94100000001eef4fc0100000008b36fe30100000006c46aac0100000007bbdcc18100000005ccdcc90100000002e675380100000001eef1d20100000002e680348100000001eef92501000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,2,5,2],⟨[],[0]⟩⟩,[(8812,.height 4),(8812,.height 5),(8812,.height 6),(48297,.vote 1 2),(13001,.vote 4 5),(3455,.vote 5 6),(8812,.nested 1 2)],0x10000001360a451010000000cf9e7b70100000011a7718a010000000bfdcab3010000000bfdcab3010000000b01adaf010000000bc369a181000000075673ca010000000580d6d78100000004ec91140100000004ec91140100000001f83a08010000000b72d14e8100000006e4cb1c0100000005e8ae18010000000666bc9a0100000002f4570c0100000001f83a080100000001f83a0801000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,2,5,3],⟨[],[0]⟩⟩,[(6599,.height 4),(6599,.height 5),(6599,.height 6),(52352,.vote 1 2),(14479,.vote 4 5),(6773,.vote 5 6),(6599,.nested 1 2)],0x10000000fdb2d2b810000000b0ffbcb010000000e792db2210000000a532f4601000000099662c10100000008d9963c010000000937fc7e8100000005e6642801000000046ccb1e0100000003affe990100000003affe99010000000179990a01000000052997a301000000046ccb1e010000000236658f010000000179990a010000000179990a01000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,2,5,5],⟨[],[0]⟩⟩,[(11483,.height 6),(45971,.vote 1 2),(20764,.vote 4 5),(10326,.vote 5 6),(289,.wait 2 3 2),(4295,.both 4 5),(6872,.nested 5 6)],0x10000000a08f6c4e1000000077659ab2100000006f269c911000000062d08001100000007bac738e1000000062f01b821000000045fd2ebb1000000039a7122b10000000317832f61000000036f793ba10000000293960cb10000000107d7f201000000041f5369e1000000031779e2210000000107d34b61000000018bc32d710000000107d34b61000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,2,5,7],⟨[],[0]⟩⟩,[(5250,.height 4),(5250,.height 5),(5250,.height 6),(49817,.vote 1 2),(22919,.vote 4 5),(6264,.vote 5 6),(5250,.nested 1 2)],0x10000000c9d61310100000008cd0e3a010000000b83bf69c10000000836da140100000007a0a5ee01000000070a71c80100000007558bdb0100000004b1a13001000000038538e40100000002ef04be0100000002ef04be01000000012c684c01000000038538e401000000012c684c01000000012c684c01000000000000000,0x841800,5⟩,
  ⟨⟨[0,0,1,2,5,10],⟨[],[0]⟩⟩,[(1818,.height 5),(21790,.height 6),(66406,.vote 1 2),(9986,.slope 5 6)],0x10000000e3537ee0100000008ee5b9e01000000079ca48a01000000064aed7601000000079ca48a0100000004f936620100000004f936620100000003a77f4e010000000255c83a010000000546dc500100000003f5253c0100000002a36e28010000000546dc500100000003f5253c0100000002a36e2801000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,2,5,11],⟨[],[0]⟩⟩,[(1713,.height 5),(20336,.height 6),(68639,.vote 1 2),(9312,.slope 5 6)],0x10000000d47271b0100000008597fb50100000008597fb50100000005e2ac0201000000071e12320100000004a73e7f0100000005e2ac0201000000036bd84f0100000002306acc0100000004ed98c00100000003b23290010000000276cc600100000003b24889010000000276db0601000000000000000,0xc0000,5⟩,
  ⟨⟨[0,0,1,2,5,15],⟨[],[0]⟩⟩,[(2114,.height 5),(18521,.height 6),(69828,.vote 1 2),(1333,.vote 4 5),(8203,.slope 5 6)],0x10000000ddd7fe0010000000940c15e010000000940c15e0100000006f2621d0100000006f2621d0100000004a402dc0100000006f2621d0100000004a402dc010000000255a39b01000000049ccd2801000000037599de01000000024e669401000000024e57ee01000000000000000,0x300000,5⟩,
  ⟨⟨[0,0,1,2,5,21],⟨[],[0]⟩⟩,[(33556,.height 6),(28858,.vote 1 2),(20504,.vote 4 5),(605,.successor 2),(16475,.both 4 5)],0x10000001cb38f47e10000001510da01e100000013283708d1000000113f860dd100000013b2bcfaa10000000fbec409a10000000b857464f1000000099cc369f100000007d6b76be1000000110b6deef10000000e25d58f51000000078016f80100000005ba03a6f100000003d160ade1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,2,5,23],⟨[],[0]⟩⟩,[(35438,.height 6),(6369,.vote 1 2),(22756,.vote 4 5),(17399,.nested 1 2),(639,.successor 3),(17399,.both 4 5)],0x10000001b77411ee1000000129294c0610000001b9a088c810000001292937b11000000107c4b3521000000107c43e2210000001107599a310000000a390efdb10000000822b3496100000010fe2d8e010000000f1eaa60b100000007ebc75401000000042cc0f961000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,5,31],⟨[],[0]⟩⟩,[(23062,.height 6),(26184,.vote 1 2),(50754,.vote 4 5)],0x10000001732483201000000120aa9ee01000000120aa9ee010000000f76dacc010000000f76dacc010000000ce30baa010000000ce30baa010000000a4f3c880100000007bb6d66010000000a4f3c880100000007bb6d660100000005279e4401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,7],⟨[],[0]⟩⟩,[(12,.height 4),(11828,.height 5),(66042,.vote 1 2),(22118,.vote 4 5)],0x10000000a94ee540100000007ef70d40100000007ef18f001000000069cb21401000000069d09f801000000054a4b380100000005499b700100000003f734940100000002a4cdb8010000000000afc801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,2,10],⟨[],[0]⟩⟩,[(26101,.height 5),(47907,.vote 1 2),(25890,.nested 1 2),(102,.both 3 4)],0x10000000d272a95c100000005e58c06a10000001597a4c98100000008ca85e12100000005d90b62e100000008badbfac10000001064c3487100000005e20ac98100000005d582de010000000744c42de1000000000643f5c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,2,11],⟨[],[0]⟩⟩,[(18604,.height 5),(81304,.vote 1 2),(92,.both 3 4)],0x10000000c82d6c341000000085a4f3b41000000085b6e9e8100000006460b774100000008495b1ac10000000637eab181000000064a8904410000000433d4f30100000004288788010000000005a6b581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,15],⟨[],[0]⟩⟩,[(34823,.height 5),(65177,.vote 1 2)],0x10000001b3e0ee301000000137578590100000013757859010000000f912d14010000000f912d14010000000bace1cf010000000f912d14010000000bace1cf0100000007c8968a01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,3,0],⟨[],[0]⟩⟩,[(27579,.height 5),(6348,.vote 1 2),(38868,.vote 4 5),(375,.successor 2),(10204,.both 3 4),(16626,.nested 4 5)],0x100000013f541d4810000000f8176abc10000000f9419d9010000000c3dc8ed0100000009cafc494100000007583c3e81000000061ee90a610000000272bc56010000000ad9910a81000000082941a9c1000000083be4d701000000061ef2160100000003ac2572410000000272c392810000000272cae581000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,3,0],⟨[0],[]⟩⟩,[(10031,.height 4),(43899,.vote 0 1),(40845,.vote 3 4),(3215,.nested 3 4),(2009,.slope 2 3)],0x100000004ee7da1c100000004ee7da1c100000003b8818d81000000047b88ebc1000000037f073281000000026bed2c01000000018603c001000000019273f44100000000ac7f8bc100000000ac7f8bc1000000003985578100000000ac7f8bc10000000072ffb2810000000072f4b601000000000000000,0x703c2f02,8⟩,
  ⟨⟨[0,0,1,3,1,0],⟨[],[0]⟩⟩,[(1227,.height 3),(32078,.height 6),(6045,.vote 4 5),(14670,.vote 4 6),(8923,.both 3 4),(15784,.nested 4 5),(21272,.nested 5 6)],0x10000001b68ad3451000000179d404bd10000001713cee441000000135937ff2100000010bf131e410000000d46068a510000000ade7210d10000000609cf8a010000000f6529cf110000000c4297443100000009bc258df100000007648ebbe10000000609cc9e51000000026a53040100000011bf6124510000000f291dbdd10000000e9fac56410000000c1a3ef32100000009801a1241000000073c3700510000000609cc9e51000000026a530401000000082630c3110000000638c7ba3100000003b25603f1000000028fe8b3e1000000026a50ade1000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,3,1,0],⟨[0],[]⟩⟩,[(15162,.height 5),(17950,.vote 2 3),(24746,.vote 3 4),(19516,.vote 4 5),(172,.successor 1),(4686,.both 2 3),(7635,.nested 3 4),(10132,.nested 4 5)],0x10000000cedeaf6610000000ce94089410000000b3e3b9541000000086ea1e52100000006beec5941000000059f1fe971000000035f74ec01000000062f00d451000000059f262c9100000003bf62ddc100000002cf8f3b9100000002cf93cf71000000011fd1a401000000090d89dbc100000007debb946100000007da11274100000006bef50541000000047f442721000000035f776d4100000002cf93cf71000000011fd1a40100000003ef5dd661000000035f80194100000001afb80d21000000011fd42541000000011fd7cec1000000000000000,0x666000,6⟩,
  ⟨⟨[0,0,1,3,1,1],⟨[],[0]⟩⟩,[(26089,.height 6),(24010,.vote 4 5),(10972,.vote 5 6),(296,.successor 2),(8063,.both 3 4),(13137,.nested 4 5),(17434,.nested 5 6)],0x100000015c0dce9c100000013fd98d99100000012570be2310000001071ac97d10000000e825925f10000000b9b8241e100000009ac4bd53100000005cdc201010000000aa3c5732100000008b4a33f610000000672c1700100000004d61960d100000004d6271c7100000001ef3e3a010000000c409ff19100000009ac52ccd100000007bcff5af100000005cdc793e100000004d630443100000001ef458d010000000672cf4a9100000004d624ec5100000002e6d17a7100000001ef3c79e100000001ef477661000000000000000,0x680,4⟩,
  ⟨⟨[0,0,1,3,1,2],⟨[],[0]⟩⟩,[(20654,.height 6),(10669,.vote 3 4),(21954,.vote 4 5),(10635,.vote 5 6),(4991,.nested 1 2),(6109,.both 3 4),(9774,.nested 4 5),(15214,.both 5 6)],0x1000000109f4202c10000000dece65fb10000001193d8aff10000000e3f8c6111000000098728d0d100000008cb8c55e100000007544f0e310000000465cb6c41000000069890b541000000075434c7a100000003aa16f52100000003aa1c619100000003aa258951000000017743cec10000000b64290b2100000008cb7ea3a10000000465c0e9a100000003aa258951000000017743cec10000000465b337610000000177394c210000000177409f21000000000000000,0xc00,5⟩,
  ⟨⟨[0,0,1,3,1,3],⟨[],[0]⟩⟩,[(19864,.height 6),(18226,.vote 3 4),(21317,.vote 4 5),(10684,.vote 5 6),(5875,.both 3 4),(9401,.nested 4 5),(14632,.both 5 6)],0x10000001153d538610000000f89e238110000000fb7d734010000000e1903bca10000000a3c8718b10000000875698b61000000070c758fd1000000043ab04d01000000087d842461000000070c9e3ac1000000049904b001000000038654f83100000003863e14d10000000168ea510100000008755a78a1000000043aaa986100000003862bc5510000000168dbab01000000043ac777a10000000168f342610000000168e0f2e1000000000000000,0x71200,5⟩,
  ⟨⟨[0,0,1,3,1,5],⟨[],[0]⟩⟩,[(14725,.height 6),(11948,.vote 3 4),(41294,.vote 4 5),(20301,.vote 5 6),(3789,.nested 4 5),(7943,.both 5 6)],0x10000000e77bb0b510000000cd7c722510000000d0c26d6f10000000b92ab8a6100000009ff6d7281000000081da28c6100000004e9f9bc11000000045a0cc0210000000583d67f3100000004fc552a71000000044b00452100000003619b58910000000256ce82b100000001a5799d61000000043c43cbb1000000032d35b441000000010f198561000000019683fe41000000010f02a981000000000000000,0x3a6000000000,6⟩,
  ⟨⟨[0,0,1,3,1,7],⟨[],[0]⟩⟩,[(12385,.height 6),(32831,.vote 1 2),(3063,.vote 3 4),(30965,.vote 4 5),(9296,.vote 5 6),(3701,.nested 4 5),(7758,.both 5 6)],0x10000000c21ed6481000000095d407e810000000907ae4c4100000007d020f26100000008133a8c0100000006966b5d4100000003aefb9b21000000035b8b8a4100000004d844e5e100000003dfd9d2c100000003b70d713100000002bea0fad1000000019d73d8610000000129630cc1000000031a4237010000000108c570c10000000108b75581000000000000000,0x34c00000,5⟩,
  ⟨⟨[0,0,1,3,1,11],⟨[],[0]⟩⟩,[(15180,.height 6),(13766,.vote 3 4),(40750,.vote 4 5),(17301,.vote 5 6),(972,.successor 2),(5287,.both 3 4),(1555,.successor 4),(5189,.wait 5 6 5)],0x10000000e5be309a10000000ca6d14fb10000000ca7d9fea10000000b6201dc6100000008d881a3910000000793b820e100000007e2b07921000000050a30fcc10000000562100f1100000004bfa2e22100000002d884efb100000002361db36100000003f157033100000001e2b63801000000032be8ed210000000144c48cc10000000144c29761000000000000000,0x494200000,5⟩,
  ⟨⟨[0,0,1,3,1,15],⟨[],[0]⟩⟩,[(10628,.height 6),(11441,.vote 1 2),(18068,.vote 3 4),(40249,.vote 4 5),(14538,.vote 5 6),(5076,.wait 5 6 5)],0x10000000b0ffa210100000009ed879a8100000009d2490f8100000008afd68901000000077225778100000006347466010000000457ea530100000003b912430100000003b9106001000000031a385001000000027b60400100000001dc88300100000001dc883001000000013db02001000000013db20301000000000000000,0x1840000000,5⟩,
  ⟨⟨[0,0,1,3,1,17],⟨[],[0]⟩⟩,[(37698,.height 6),(15744,.gap 3 5),(34116,.nested 4 5),(12443,.successor 5)],0x10000001abb05f70100000019c3bebe010000001529971381000000134b0e31810000001146ff99010000000c7ae02f01000000067796910100000002e2a15b01000000247fede6010000001bc4c8a20100000019f14ae60100000012f89622010000000b747a1c8100000005a51a4a0100000016c0f4f70100000010504e85810000000e4c3fed0100000009882a9e010000000384e10001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,1,19],⟨[],[0]⟩⟩,[(26516,.height 3),(39069,.height 6),(865,.nested 3 5),(22078,.nested 4 5),(11472,.successor 5)],0x10000002f33486f410000002a26d9e2c1000000275567076100000021ed5177a10000001b243cc781000000148fd1d781000000148fcc59410000000940ba0b01000000243d5f7a110000001bc212a9c10000001596f212410000000f6bd17ac10000000f6bcce6e1000000062b1cee010000000f6bd60ea1000000062b244101000000062b209781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,1,21],⟨[],[0]⟩⟩,[(12593,.height 4),(52877,.height 6),(23020,.nested 4 5),(11510,.successor 5)],0x100000032a77530810000002e3b478b010000002a5f5e450100000024fc364e0100000028114ab3010000001ed2370501000000127e13d4010000000dde8edf0100000028114ab3010000001ed23705010000001ed23be701000000171dab18810000000dde8edf01000000093f09ea010000000ddea4d801000000093f189001000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,3,1,23],⟨[],[0]⟩⟩,[(13127,.height 4),(52836,.height 6),(22691,.nested 4 5),(11346,.successor 5)],0x100000032e374fde10000002e5e9b1f410000002a90c906c100000025187aa20100000028ce1bbc410000001ee9b879c1000000128c39a7810000000de92c280100000028ce073a410000001ee9a762c100000020755813e1000000172f3ee9a10000000de91d8201000000094613ac0100000009461ea881000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,1,27],⟨[],[0]⟩⟩,[(3188,.height 3),(53601,.height 6),(28808,.nested 3 5),(14404,.successor 5)],0x10000002b5b914201000000276cf9450100000026fa21db01000000230b89de0100000015e72d03010000001185bd9c010000001d3451fd010000000d244e3501000000230b89de010000001d3451fd010000001185bd9c010000000d244e350100000015e73f528100000008c2dece0100000008c2ed7401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,1,31],⟨[],[0]⟩⟩,[(30173,.height 6),(16279,.gap 3 5),(33609,.nested 4 5),(19939,.successor 5)],0x100000016f4ba814100000017f7a47cc100000011c27dac21000000118e1588e10000000f5ab1ef410000000aa255b98100000004e1ec780100000001319d4e010000001c6460f4c100000014dc6e92e100000012a90af9410000000cd24b55810000000711e214010000000249981c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,2],⟨[],[0]⟩⟩,[(211,.height 3),(20485,.height 5),(53353,.vote 1 2),(870,.vote 4 5),(4808,.nested 1 2),(12541,.nested 4 5),(7733,.slope 3 4)],0x10000000a7c2df6a100000005972a7aa100000008af933ac100000004b3dd64610000000495b3d5a10000000495ae5761000000047065f80100000001c68f3001000000041fda764100000001016ba88100000001c684338100000001c68f3001000000000000000,0x800,5⟩,
  ⟨⟨[0,0,1,3,3],⟨[],[0]⟩⟩,[(12694,.height 5),(64790,.vote 1 2),(16237,.vote 4 5),(3864,.nested 4 5),(2415,.slope 3 4)],0x100000008e7b11301000000061155cf01000000061155cf0100000004c1cb5f01000000058725d501000000047cb36201000000030da1a80100000001f941b401000000004517fd01000000008a2ffa01000000008a2ffa01000000000000000,0x70820,5⟩,
  ⟨⟨[0,0,1,3,5,0],⟨[],[0]⟩⟩,[(37977,.height 6),(23516,.vote 5 6),(529,.successor 2),(529,.successor 3),(14403,.both 4 5),(23045,.nested 5 6)],0x10000001ef93df5310000001a24fcc4f100000019ca354ba1000000152367605100000015235fc7a100000010b02fa5110000000d59b3e9b10000000a034c28610000000b20139f41000000085815889100000003566a7801000000119f9415310000000e768f1d610000000e1bc0a7a10000000b2027f8510000000b2026bfd100000008582579110000000501a9bdb100000003567738610000000501a43f710000000356738ee1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,0],⟨[0],[]⟩⟩,[(8156,.height 5),(49055,.vote 0 1),(14700,.vote 3 4),(19820,.vote 4 5),(114,.successor 1),(114,.successor 2),(3093,.both 3 4),(4949,.nested 4 5)],0x10000000617ce55a100000006043c91a100000005048553f10000000560377f21000000044cf35b6100000002de06c85100000002267e8ba10000000263a94ec100000001cab7ae2100000000b7818a0100000004a248ff210000000339c82da100000003263669a100000002823ff0f100000002ddf21c2100000002266ebd61000000011342ef5100000000b77b77a100000001133d711100000000b777ce21000000000000000,0x1e0080020000,7⟩,
  ⟨⟨[0,0,1,3,5,1],⟨[],[0]⟩⟩,[(28011,.height 6),(18173,.vote 4 5),(25416,.vote 5 6),(390,.successor 2),(390,.successor 3),(10623,.both 4 5),(16997,.nested 5 6)],0x100000017470f164100000014ecc0b7e100000013b6a92c61000000113b7c7d510000001276a37ae10000000ec559762100000009d8dcdf710000000762ae43e10000000834add54100000006278ce3f1000000027639e4010000000b13d927e1000000089db1df5100000009d8d8dce10000000762abca2100000003b14c257100000002763a7be100000003b146a731000000027636d261000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,2],⟨[],[0]⟩⟩,[(6013,.height 4),(6013,.height 5),(6013,.height 6),(55361,.vote 1 2),(16126,.vote 4 5),(4461,.vote 5 6),(6013,.nested 1 2)],0x10000000ded81c681000000098f4a59010000000ca3c6c3c100000008e341d20100000008bc6edb01000000081066540100000005604438010000000408332a01000000035c2aa301000000035c2aa3010000000158110e0100000007ba62108100000004b43bb1010000000408332a0100000002041995010000000158110e010000000158110e01000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,3,5,3],⟨[],[0]⟩⟩,[(10363,.height 6),(59346,.vote 1 2),(13904,.vote 4 5),(5380,.vote 5 6),(390,.successor 3),(3581,.both 4 5),(7036,.both 5 6)],0x100000009722d6f61000000072133ad61000000070ae2c9610000000603e1cdb1000000064540ede10000000527ec7ee1000000036ff041110000000293f5d3a100000002d53a22f10000000225e9e24100000000dbf6bb810000000302023d710000000294084c61000000014a076c5100000000dc085ca100000000dbf79321000000000000000,0x220a0000,5⟩,
  ⟨⟨[0,0,1,3,5,5,0],⟨[],[0]⟩⟩,[(33217,.height 7),(27756,.gap 4 6),(7153,.nested 5 6),(31874,.nested 6 7)],0x10000001856e1e56100000013bc8e48e100000013bc8e48e10000000f223aac6100000012e16f02410000000e0f7fdce100000005ed93736100000004a08463a10000000d1d063181000000094f58b80100000001b3fdc5010000000f45b1f5410000000b00e8d8610000000299510b810000000a0e6f2d0100000006cde7bc01000000004cd8da0100000016d6a5a3610000001262be73e10000001262be73e10000000deed7446100000011ae0b9a410000000d0288e1e1000000050708e56100000003e06642a10000000c100f36810000000868ce2a01000000011a4c11010000000e4d5f66c10000000a3374b70100000001ff9f5781000000094e510c010000000634360801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,0],⟨[0],[]⟩⟩,[(19972,.height 6),(13898,.vote 3 4),(11942,.vote 4 5),(24309,.vote 5 6),(418,.wait 1 2 1),(6217,.both 3 4),(9948,.nested 4 5),(13297,.nested 5 6)],0x10000001242dd02210000001228b39ea10000000fa7391c3100000011e6ecfba10000000eeb196e610000000a6ff8e61100000008f379e9a10000000972c074c100000007758852a10000000479bd53810000000972e4b0610000000775a6845100000003badce04100000004f90ff28100000003baca90c1000000017df252010000000ca33fe6c10000000acd2168210000000ab2f804a100000008f076ab310000000b302a8aa100000008f3502661000000053728c7110000000479a2f3a100000004f8e97ec100000003baaa85a1000000017dd8af8100000005f7b424610000000479c617e1000000017df194a1000000023cd830d1000000017de2eea1000000000000000,0x4400000,4⟩,
  ⟨⟨[0,0,1,3,5,5,1],⟨[],[0]⟩⟩,[(829,.height 4),(33482,.height 7),(16766,.vote 5 7),(658,.wait 2 3 2),(9793,.both 4 5),(16332,.nested 5 6),(22139,.nested 6 7)],0x10000001d7775db110000001a3e6640910000001974cbc8510000001664eb6f610000001664df32610000001303925ca10000000f421ed2110000000cad1501a10000000df17a1a310000000b68855e3100000006568a2da1000000100e62d6a10000000cad15a811000000079b15e3a100000008735fb18100000006568ad40100000002890d3a010000001086644e610000000d853d24610000000df163dd310000000b686aaea100000007a6f72411000000065673f0a10000000873443a41000000065673f0a10000000288faea8100000008734501f100000006567497110000000288fb6fa100000003cd7833510000000288fb6fa1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,3,5,5,2],⟨[],[0]⟩⟩,[(7638,.height 4),(20005,.height 7),(18838,.vote 4 5),(14456,.vote 5 6),(19390,.vote 6 7),(148,.both 4 5),(6348,.nested 5 6),(13177,.both 6 7)],0x10000001904acca9100000015dff29ff100000016175dc69100000012e5187e8100000014b1d32be1000000116d8c41e10000000c7f4f3d610000000a74e96fa10000000ac82b46c100000008b6b277f1000000053a6ab1e10000000b1c0285d100000008b6d24621000000045b65c36100000005e16a5651000000045b5373e100000001be1eaea10000000d60c45d710000000b0d8e6cb10000000a751187610000000665e3da31000000053a8d63c1000000045b65c36100000001be2d54a1000000053a89898100000001be32ba8100000001be241481000000000000000,0x2400,4⟩,
  ⟨⟨[0,0,1,3,5,5,3],⟨[],[0]⟩⟩,[(4713,.height 4),(21360,.height 7),(17823,.vote 4 5),(14388,.vote 5 6),(16002,.vote 6 7),(2758,.both 4 5),(8184,.nested 5 6),(14772,.both 6 7)],0x100000017eb2d9a810000001501393f810000001501393f81000000123c21d1a1000000144b8d07c100000011270f52c10000000c1e7f41610000000a4aa034410000000a86eb26810000000893791e91000000052548fd810000000adc8e387100000008939cadb10000000449ce9ad100000005b71a8f310000000449bc4b5100000001b71854810000000a843455610000000a4aae00c1000000061daa19a100000005255736c10000000449bc4b5100000001b7185481000000052565034100000001b7268dc100000001b717e7c1000000000000000,0x500,4⟩,
  ⟨⟨[0,0,1,3,5,5,5],⟨[],[0]⟩⟩,[(6349,.height 4),(26466,.height 7),(5247,.vote 4 5),(9843,.vote 5 6),(8650,.vote 6 7),(13033,.wait 2 3 2),(3417,.both 4 5),(10546,.nested 5 6),(16450,.nested 6 7)],0x10000001894319a7100000015924cb981000000126297fdc10000001033cfc5110000001b84f4fc41000000135230d4e10000000bb9816e710000000cd81939c100000011d4d0b0a10000000b31b7f40100000006b763930100000011d4e23f010000000af45f2ae10000000598d8c4810000000b1d6974210000000598e1ec41000000023d1ec0010000001301264c910000000c12fa43d100000006b77469a10000000b1d7470a10000000598eb1401000000023d2613010000000c1601d421000000067a1b1451000000023d2843a1000000067d1d2b11000000023d2f96a1000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,3,5,5,7],⟨[],[0]⟩⟩,[(1559,.height 4),(22963,.height 7),(17774,.vote 4 5),(16043,.vote 5 6),(9218,.vote 6 7),(5614,.both 4 5),(10230,.nested 5 6),(16597,.both 6 7)],0x100000016843d76c100000013c6a8f8c100000013c6a8f8c10000001114e2aa2100000013fb9c95a100000010f4dc67210000000b821d4f610000000a2c88a4610000000a4aa17dc1000000087a6421e10000000516427e610000000aa80b2ce1000000087a5af571000000043d2fc5d10000000591cc5da1000000043d269e1100000001b21148210000000a2c9746a1000000051654cc01000000043d38ed9100000001b21fee210000000516377c4100000001b214efc100000001b20d9cc1000000000000000,0x540,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,31,31,0,0,0,0,0,0] [0,0,1,3,5,5,7,111,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.all validated2)) (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.split [.split [.leaf ⟨[0,0,1,3,3,3],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,3,3,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,27],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,5,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,3,7],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,3,3,11,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,11,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,11],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,19],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,27],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,43],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,59],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,11,63],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,3,3,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,3,15,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,11],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,19],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,27],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,15,63],false⟩ [⟨[0,1,2],[5]⟩]],.leaf ⟨[0,0,1,3,3,19],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,27],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,3,31],false⟩ [⟨[0,1,2],[5]⟩]],.split [.split [.leaf ⟨[0,0,1,3,5,3,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,35],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,43],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,3,63],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,5],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,5,7,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,103],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,7,111],false⟩ [⟨[0,1,2],[]⟩],.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,31,31,0,0,0,0,0,0] [0,0,1,3,5,5,7,111,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,3,3,3],⟨[0,1,2],[5]⟩⟩,[(10452,.height 5),(60051,.vote 0 1),(8082,.vote 3 4),(5533,.vote 4 5),(5429,.nested 3 4),(7058,.nested 4 5),(3393,.slope 2 3)],0x100000004ee3f604100000004fdc86d41000000048d23258100000003caec84c1000000024697110100000001e576426100000001e576426100000001e571ae8100000000c234cc010000000246869641000000024684c18100000001e56886c100000000c22d7901000000006116bc8100000000c229cf8100000000c2262601000000000000000,0x4624,6⟩,
  ⟨⟨[0,0,1,3,3,5,3],⟨[0,1,2],[]⟩⟩,[(5113,.height 4),(2840,.height 5),(2840,.height 6),(52090,.vote 0 1),(11872,.vote 3 4),(12446,.vote 4 5),(5413,.vote 5 6),(5113,.nested 0 1),(2272,.nested 3 4)],0x100000006fbae7c01000000065925990100000006592cec01000000047199960100000003cf1806010000000405349001000000032c87d001000000028a06400100000001e784b00100000002db645401000000032cac6f010000000196563781000000019643e80100000000a2819001000000042067740100000003cf26ac010000000238d41e0100000001e7935601000000021dafe001000000019643e80100000000f3c2580100000000a281900100000001e7a1fc0100000000a290360100000000a2819001000000000000000,0x11c4a008114000,6⟩,
  ⟨⟨[0,0,1,3,3,5,5],⟨[0,1,2],[]⟩⟩,[(6443,.height 6),(52102,.vote 0 1),(11720,.vote 3 4),(13311,.vote 4 5),(6853,.vote 5 6),(1694,.nested 3 4),(3551,.both 4 5),(4326,.nested 5 6)],0x1000000044e47c8710000000586bf2ee100000004bb95e7e100000002b671111100000002d6edaf2100000002a5aaa6c1000000025dbffe710000000197c46ab1000000016b6f876100000002d1b8b3b1000000025ddb6eb1000000012ee92371000000012ee002c1000000007922be010000000365a2d7e100000002d70aefe1000000016b857521000000012ee9237100000000792a0b6100000001bd8fb011000000016b8ccdc10000000079315e6100000000792a1101000000000000000,0x20c00c21a4002020940000,6⟩,
  ⟨⟨[0,0,1,3,3,5,7],⟨[0,1,2],[]⟩⟩,[(4002,.height 4),(4143,.height 6),(57542,.vote 0 1),(11521,.vote 3 4),(12703,.vote 4 5),(6239,.vote 5 6),(1779,.nested 3 4),(2071,.both 5 6)],0x100000005435a2c4100000005d4ad10e100000004f85ec0210000000357d7c1c100000002fb70cee10000000311947731000000027c3fbd4100000001eb93cdc1000000017dc154210000000318d86761000000027c256d51000000013e1700b1000000013e24bc51000000007f45536100000002fb4972a1000000017da0d4c1000000013e126cd1000000007f36ad61000000017da56a81000000007f337a01000000007f3e7681000000000000000,0x1030a00204a000,6⟩,
  ⟨⟨[0,0,1,3,3,5,11],⟨[0,1,2],[]⟩⟩,[(2455,.height 4),(2455,.height 5),(2455,.height 6),(51050,.vote 0 1),(18567,.vote 3 4),(16364,.vote 4 5),(6654,.vote 5 6)],0x1000000057cc3240100000005c300190100000004f0493a0100000003d7556601000000034adb7c010000000278249d0100000001ebaab3010000000231e7a80100000001a56dbe0100000002be6192010000000231e7a801000000015f30c90100000000d2b6df01000000008c79ea0100000001ebaab30100000001a56dbe0100000000d2b6df01000000008c79ea01000000008c79ea01000000000000000,0x200004800020,6⟩,
  ⟨⟨[0,0,1,3,3,5,15],⟨[0,1,2],[]⟩⟩,[(2291,.height 4),(2291,.height 5),(2291,.height 6),(51059,.vote 0 1),(18054,.vote 3 4),(17545,.vote 4 5),(6469,.vote 5 6)],0x1000000051eebb4010000000560777d01000000049bd422010000000395a4fe0100000003128d6c01000000024dea110100000001cad27f01000000020c5e4801000000018946b601000000028f75da01000000020c5e48010000000147baed0100000000c4a35b010000000083179201000000018946b60100000000831792010000000083179201000000000000000,0x924800248000020,6⟩,
  ⟨⟨[0,0,1,3,3,5,19],⟨[0,1,2],[]⟩⟩,[(2523,.height 5),(11313,.height 6),(43133,.vote 0 1),(25637,.vote 3 4),(4927,.vote 4 5),(2306,.nested 0 1),(4612,.nested 3 4),(2306,.successor 4),(3242,.slope 5 6)],0x100000007da4c3b0100000007da4c3b0100000007355c1c0100000003fcab81010000000357bb620100000005468bbf0100000004a19ba00100000002b2cb4301000000020ddb2401000000048290d901000000048290d90100000001eed05d010000000338b09b010000000149e03e01000000044b9624010000000338b09b0100000001eed05d010000000149e03e010000000149e03e01000000000000000,0x1c0669180000,6⟩,
  ⟨⟨[0,0,1,3,3,5,23],⟨[0,1,2],[]⟩⟩,[(1592,.height 5),(11577,.height 6),(45097,.vote 0 1),(25407,.vote 3 4),(3654,.vote 4 5),(2195,.nested 0 1),(4389,.nested 3 4),(2195,.successor 4),(3895,.slope 5 6)],0x100000007a2a6a0010000000705a524c10000000668aafc8100000003f4bb088100000002babf6501000000059738364100000003f49afd6100000002bab0bf010000000180b8c501000000044af465c1000000044af63a8100000001d7029d010000000310de35610000000139f7fa010000000310de35610000000139f7fa010000000139ecfd81000000000000000,0x1c04d280000,6⟩,
  ⟨⟨[0,0,1,3,3,5,27],⟨[0,1,2],[]⟩⟩,[(3301,.height 5),(7022,.height 6),(48912,.vote 0 1),(30988,.vote 3 4),(7916,.vote 4 5),(1861,.slope 5 6)],0x100000006758e8c01000000070936d70100000005e1deee010000000426deba0100000003932f1c010000000426deba01000000037fbaa40100000002ff86d101000000025d3fd9010000000375f1c20100000002e249770100000001baf8e10100000001baf8e101000000012750960100000001bb0eda0100000001275f3c01000000000000000,0x30088000000,5⟩,
  ⟨⟨[0,0,1,3,3,5,31],⟨[0,1,2],[]⟩⟩,[(2019,.height 5),(8244,.height 6),(49730,.vote 0 1),(31158,.vote 3 4),(5737,.vote 4 5),(3113,.slope 5 6)],0x1000000064a190f01000000064a190f010000000524789a0100000003fed8250100000002d937b00100000003fed8250100000002d937b00100000002d937b00100000001b3973b010000000370cb660100000002ddfed50100000001b865b30100000001b865b30100000001259922010000000125a7c801000000000000000,0x710440000000,6⟩,
  ⟨⟨[0,0,1,3,3,5,37],⟨[0,1,2],[]⟩⟩,[(15376,.height 6),(22006,.vote 0 1),(17429,.vote 3 4),(14435,.vote 4 5),(4442,.successor 2),(5923,.nested 3 4),(12415,.both 4 5),(7972,.successor 5)],0x10000000b957ab0710000000cb44a3e210000000ac1bfe661000000069e8a8b9100000005cac86521000000069e7f85b10000000584257131000000034f3fc531000000027b76426100000009db7996b100000008465afb1100000004232fc771000000042322002100000001a7a908010000000615bf9fd100000004f706274100000001a7b0646100000001a7a55e81000000000000000,0x298910,5⟩,
  ⟨⟨[0,0,1,3,3,5,39],⟨[0,1,2],[]⟩⟩,[(15650,.height 6),(6520,.vote 0 1),(18420,.vote 3 4),(15476,.vote 4 5),(12635,.nested 0 1),(4521,.successor 2),(6029,.nested 3 4),(12635,.both 4 5),(8114,.successor 5)],0x10000000bca6012310000000a1b4ee4210000000af2dd62e100000006bccbfad100000005e53f71a100000006bce31671000000059d71bc71000000035e722cf10000000286dbc9e1000000079451aae1000000086be516910000000435f0415100000004360d23e100000001af36a001000000050d80a54100000001af232de100000001af3a4981000000000000000,0x531220,5⟩,
  ⟨⟨[0,0,1,3,3,5,47],⟨[0,1,2],[]⟩⟩,[(13914,.height 6),(5140,.vote 0 1),(33085,.vote 3 4),(23532,.vote 4 5),(8110,.nested 0 1),(2902,.successor 2),(8110,.both 4 5),(5208,.successor 5)],0x10000000bacfae4e10000000ab3e95bc10000000ab3e95bc100000007c8a70e2100000006cf94464100000004dd68128100000003e454267100000003e453376100000002eb3f30c100000007c8a7ad8100000007c8a84ce100000004dd68cc7100000002eb3df20100000001f2294c0100000001f22a8ac1000000000000000,0x453000,6⟩,
  ⟨⟨[0,0,1,3,3,5,55],⟨[0,1,2],[]⟩⟩,[(16830,.height 6),(37661,.vote 0 1),(26274,.vote 3 4),(4809,.nested 0 1),(9617,.nested 3 4),(4809,.successor 4)],0x10000000c17782f810000000abf7eef410000000abf88170100000006b7b42401000000055fc40b810000000abf67218100000008f4d86241000000055fb1bc010000000407c54d0100000009678ed6c1000000096797fe810000000407d3f30100000006b7a2bee100000002afd8de0100000002afdc8781000000000000000,0x822000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,3,3,5,63],⟨[0,1,2],[]⟩⟩,[(13991,.height 6),(22974,.vote 0 1),(27220,.vote 3 4),(35815,.vote 4 5)],0x10000000c824928010000000c824928010000000af20003010000000961b6de0100000007d16db90100000007d16db9010000000641249401000000064124940100000004b0db6f010000000961b6de0100000007d16db90100000004b0db6f0100000004b0db6f010000000320924a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,3,7],⟨[0,1,2],[5]⟩⟩,[(4326,.height 4),(2008,.height 5),(63659,.vote 0 1),(13758,.vote 3 4),(12456,.vote 4 5),(1923,.nested 3 4),(1870,.late 5 6)],0x1000000044ef722c1000000051336444100000004363f7e81000000027ac3ad8100000002454d7a010000000243994b4100000001c14e472100000001301b66c100000000dde6a401000000019c8b9281000000008980320100000000898b2e81000000000000000,0x1486310,7⟩,
  ⟨⟨[0,0,1,3,3,11,3],⟨[0,1,2],[5]⟩⟩,[(16436,.height 6),(20768,.vote 0 1),(17561,.vote 2 3),(15823,.vote 5 6),(5348,.nested 0 1),(5348,.both 2 3),(2674,.successor 3),(5348,.both 4 5),(10695,.nested 5 6)],0x10000000c3095cf41000000077c1f91810000000820668b41000000099faec601000000066a6f5de100000008fb5afb010000000521e8f781000000066a6f5de100000003d970df0100000005c6467c8100000003354320a100000003354320a1000000014880ae01000000070e9317410000000446e4814100000005c62cbc0100000003352daae1000000047d989a0100000001eca7448100000003352daae100000001486f83010000000335448e41000000014881d281000000014881d281000000000000000,0x810008,5⟩,
  ⟨⟨[0,0,1,3,3,11,5],⟨[0,1,2],[]⟩⟩,[(3278,.height 4),(3278,.height 5),(3278,.height 6),(76633,.vote 0 1),(110,.vote 4 5),(13424,.vote 5 6)],0x10000000504ddc80100000005c06f5c0100000004a714fe01000000040c592d0100000003ae906301000000034c0f1a0100000002ee46500100000002907d86010000000232b4bc0100000002713a980100000001d4ebf20100000001195a5e0100000000bb919401000000032ff1d601000000027460420100000001d9a4710100000001195a5e0100000000bb91940100000000bb919401000000000000000,0x2400800102,6⟩,
  ⟨⟨[0,0,1,3,3,11,7],⟨[0,1,2],[5]⟩⟩,[(4065,.height 4),(4266,.height 5),(2331,.height 6),(70461,.vote 0 1),(8613,.vote 5 6),(7896,.nested 0 1),(434,.both 2 3),(201,.successor 3),(1734,.late 5 7)],0x10000000635732621000000054ce4bc8100000005c1224c2100000004ff51b181000000048b017e010000000416b650c100000003a2661d41000000032e1d3f0100000002b9cdb201000000030757d881000000024580bf01000000015ce8260100000000e899e6010000000307549a21000000024580bf01000000015ce55e4100000000e899e60100000000e899e601000000000000000,0x410004,5⟩,
  ⟨⟨[0,0,1,3,3,11,11],⟨[0,1,2],[5]⟩⟩,[(76,.height 4),(6937,.height 6),(66163,.vote 0 1),(6263,.vote 4 5),(20429,.vote 5 6),(71,.both 2 3),(61,.nested 5 6)],0x1000000056a165071000000061f1ae4410000000558a462f100000004badd108100000004a96b230100000003e8cac1f100000003d9871221000000032457b3a10000000317424181000000019d0b9f91000000019225380100000001922b9ec1000000018972a8010000000015cb8ff1000000000d132b01000000000ae7c81100000000045cf181000000000ae33431000000000459480100000000045c7b61000000000000000,0x1080,6⟩,
  ⟨⟨[0,0,1,3,3,11,15],⟨[0,1,2],[5]⟩⟩,[(4826,.height 4),(4069,.height 5),(64810,.vote 0 1),(6258,.vote 2 3),(4305,.vote 5 6),(8129,.nested 0 1),(1419,.both 2 3),(705,.both 5 6),(5479,.late 5 7)],0x1000000081eea8dc10000000614b4b851000000067630814100000005eeb4d1f10000000564b0c59100000005d970f54100000003ff624d2100000003c66ec3f1000000033c680ee10000000398716d0100000002b25a0e81000000019e2eb611000000011422afa100000002b25a0e81000000011422afa10000000114255c01000000000000000,0x88030,5⟩,
  ⟨⟨[0,0,1,3,3,11,19],⟨[0,1,2],[5]⟩⟩,[(6940,.height 5),(9336,.height 6),(53641,.vote 0 1),(13560,.vote 3 4),(2871,.nested 0 1),(6465,.both 2 3),(4792,.nested 3 4),(2396,.successor 4)],0x10000000a999cab0100000006fb0000d100000006fb014da100000008881e1c01000000052bb330010000000888249c11000000052bb6389100000006fb029a7100000003e0c66401000000052bb716710000000253aa3c0100000003e0c9a401000000018d1c2801000000052bba1f010000000253acd5a100000003e0c9a401000000018d1c2801000000018d1ec1a1000000000000000,0x10402,5⟩,
  ⟨⟨[0,0,1,3,3,11,23],⟨[0,1,2],[5]⟩⟩,[(7659,.height 5),(2069,.height 6),(39800,.vote 0 1),(17604,.vote 2 3),(16762,.vote 3 4),(6689,.nested 0 1),(1542,.both 2 3),(1143,.nested 3 4),(571,.successor 4),(6161,.late 5 7)],0x10000000b2075f8e100000007b3f66a2100000007b3fe604100000006d8ea085100000005b4c5850100000007b4291d0100000005b4d818a100000005b4db83c10000000447a0f501000000036c73b5f1000000029151ed01000000029164c76100000001b6406201000000029161d94100000001b6406201000000000000000,0x8000100,5⟩,
  ⟨⟨[0,0,1,3,3,11,27],⟨[0,1,2],[5]⟩⟩,[(7965,.height 5),(7965,.height 6),(63376,.vote 0 1),(12730,.vote 3 4),(545,.nested 0 1),(7419,.both 2 3)],0x10000000a4788b2a1000000073e52c2f100000006799b9ae100000009caa28b5100000005ef340401000000087fc5e4a100000004b1d8cce10000000802dd29d1000000047367030100000005ef248ed100000002aba4350100000004735a215100000001c7c2ce0100000004735a215100000001c7c2ce0100000001c7b87fe1000000000000000,0x202,5⟩,
  ⟨⟨[0,0,1,3,3,11,31],⟨[0,1,2],[5]⟩⟩,[(8404,.height 5),(1093,.height 6),(56706,.vote 0 1),(18082,.vote 2 3),(6575,.nested 0 1),(1830,.both 2 3),(7311,.late 5 7)],0x10000000b303abd6100000007ffe7f7a100000007cf7470810000000783973c010000000642ef90010000000992d716a1000000063210c9c10000000642f8905100000004b233ac0100000003c1cc94e100000002d152340100000002d159eb2100000001e0e1780100000001e0e17801000000000000000,0x42,5⟩,
  ⟨⟨[0,0,1,3,3,11,43],⟨[0,1,2],[5]⟩⟩,[(4722,.height 6),(75612,.vote 0 1),(17532,.vote 4 5),(496,.both 2 3),(116,.both 4 5),(1522,.late 5 7)],0x1000000040e53cbc1000000049533fd8100000003f209d6c10000000390ca47e1000000037809918100000002bbc72c0100000002a68fb44100000002237529a10000000211c6f08100000001853ab1f1000000017389110100000001736dd281000000016548d8010000000011bf40310000000007201c810000000007127d41000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,3,11,47],⟨[0,1,2],[5]⟩⟩,[(4636,.height 6),(76603,.vote 0 1),(17340,.vote 4 5),(114,.both 4 5),(1307,.late 5 7)],0x100000004667fe3d1000000049ce8ae4100000003f31e37e100000003c8627801000000034d1174c1000000032860c7d1000000029e93d0a100000002877472a100000001f80c504100000001fb820701000000016210fc8100000001ea005fe100000001540faa01000000000700a941000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,3,11,59],⟨[0,1,2],[5]⟩⟩,[(8380,.height 6),(89863,.vote 0 1),(426,.both 2 3),(1331,.late 5 7)],0x10000000566cceb11000000065b924f810000000552d244a1000000046875f061000000045755f4010000000451e05ca10000000440c06041000000034fc5c9510000000341807701000000034fc5c9510000000341807701000000023715a241000000022baafa010000000005b55421000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,3,3,11,63],⟨[0,1,2],[5]⟩⟩,[(4872,.height 6),(90745,.vote 0 1),(4383,.late 5 7)],0x100000005bed2fbe10000000634b9de01000000052bf0390100000004c6e12e11000000042326940100000004c6e12e11000000042326940100000003ceef6031000000031a5cef0100000003ceef6031000000031a5cef0100000002d6fd92610000000211934a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,3,15,3],⟨[0,1,2],[5]⟩⟩,[(14310,.height 6),(49193,.vote 0 1),(13920,.vote 5 6),(8679,.nested 0 1),(4383,.wait 4 5 4),(8679,.nested 5 6),(836,.slope 4 5)],0x1000000097aaf16e1000000072f8a3f4100000007d0955ca100000007d0955ca1000000060f183cf1000000064ae623010000000508b9f0c10000000508b9f0c100000003c68dbe810000000325755d510000000142355a01000000050891a9c10000000409f54ea10000000409f54ea100000002e992dbf1000000028446150100000001e3348fc100000001e3348fc10000000142230a810000000142288a41000000000000000,0x600,4⟩,
  ⟨⟨[0,0,1,3,3,15,5],⟨[0,1,2],[]⟩⟩,[(8357,.height 6),(72097,.vote 0 1),(179,.vote 4 5),(11123,.vote 5 6),(114,.successor 3),(3092,.both 4 5),(5038,.nested 5 6)],0x1000000054054fa2100000005c153ec8100000004b7f60d410000000454a8e8c100000003bd41d001000000035842f80100000002f7ae3cc100000002a290afc10000000239bb018100000001dace352100000000bdea2a010000000328a05981000000027e378f4100000001e2786701000000011ce4d3c100000000bde6ad8100000000bdee0081000000000000000,0x900800,6⟩,
  ⟨⟨[0,0,1,3,3,15,7],⟨[0,1,2],[5]⟩⟩,[(4389,.height 4),(1566,.height 6),(68481,.vote 0 1),(7817,.vote 5 6),(7900,.nested 0 1),(3511,.nested 5 6),(6334,.late 5 7)],0x1000000068d02b71100000005b8f7bd01000000063687e741000000058a58858100000004e7af6221000000042f30ba5100000003ec8a79c10000000358f4260100000002f16850810000000273d9fb0100000000fb23fe0100000003451bed410000000273d567210000000178b07ec100000000fb20548100000000fb23fe01000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,3,3,15,11],⟨[0,1,2],[5]⟩⟩,[(4598,.height 4),(8276,.height 6),(69872,.vote 0 1),(5301,.vote 5 6),(8276,.nested 0 1),(3678,.nested 5 6)],0x1000000078a6f21b100000005dba240010000000644dcba0100000006823ed6810000000523766c4100000004e1ac61c100000003e7bdd681000000041c5b138100000003154539010000000291bfca010000000107198401000000036cf24a810000000291b6a241000000018a9b498100000001071231010000000107198401000000000000000,0x240,5⟩,
  ⟨⟨[0,0,1,3,3,15,15],⟨[0,1,2],[5]⟩⟩,[(4551,.height 4),(2460,.height 5),(73170,.vote 0 1),(3236,.vote 5 6),(8684,.nested 0 1),(1674,.nested 5 6),(6225,.late 5 7)],0x1000000070e60552100000005df446d0100000006557c190100000005e5d9bc11000000051628a941000000047ab1e8c100000003f9d2be81000000039a230121000000030d511701000000028b0699010000000104690a01000000028b22104100000001047f03010000000104690a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,3,15,19],⟨[0,1,2],[5]⟩⟩,[(7440,.height 5),(7440,.height 6),(64462,.vote 0 1),(13219,.vote 3 4),(7440,.nested 0 1)],0x10000000925761001000000077bbdb001000000077bbdb0010000000734c9a001000000058b11400100000006a6e18001000000058b114001000000058b11400100000004284cf001000000027e94900100000001a9b86001000000035370c001000000027e949001000000027e94900100000001a9b86001000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,3,3,15,23],⟨[0,1,2],[5]⟩⟩,[(7612,.height 5),(128,.height 6),(59452,.vote 0 1),(17713,.vote 3 4),(7612,.nested 0 1),(7484,.late 5 7)],0x100000008cbcb02e100000007a807940100000007a807940100000006f26d369100000005abdfb00100000006f26d369100000005abdfb00100000005816db1810000000440e7c401000000028d57dc0100000001b38fe801000000028d57dc0100000001b38fe801000000000000000,0x2000200,5⟩,
  ⟨⟨[0,0,1,3,3,15,27],⟨[0,1,2],[5]⟩⟩,[(7340,.height 5),(7340,.height 6),(73914,.vote 0 1),(3082,.vote 2 3),(983,.vote 5 6),(7340,.nested 0 1)],0x1000000098a4149010000000759bd96010000000759bd960100000007462d878100000005941e25010000000809553f0100000005e82deb8100000005b03dda0100000004442e63810000000275ff4c0100000001a3ff88010000000275ff4c0100000001a3ff8801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,3,15,31],⟨[0,1,2],[5]⟩⟩,[(7441,.height 5),(376,.height 6),(77677,.vote 0 1),(7441,.nested 0 1),(7065,.late 5 7)],0x100000008685819b100000007516bb40100000007516bb40100000006cf1a46c1000000058b42140100000006f4401e8100000005d238950100000005659f64a10000000428718f01000000027eaa890100000001a9c7060100000001a9c70601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,3,15,47],⟨[0,1,2],[5]⟩⟩,[(138,.height 6),(83277,.vote 0 1),(11020,.vote 4 5),(81,.wait 4 5 4),(5484,.late 5 7)],0x1000000038b9e5af1000000045f312ae100000003be900ec10000000315f855c10000000320088fc100000002b197ea61000000027c6f3f01000000022823628100000001dde7c001000000014bd527810000000141b18401000000000511d1c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,3,15,63],⟨[0,1,2],[5]⟩⟩,[(6617,.height 6),(84405,.vote 0 1),(1063,.successor 2),(7915,.late 5 7)],0x1000000092e1a91210000000930a8460100000007af4e5f0100000007af4a6451000000063306138100000007a526e4910000000623d141010000000623cdd7e100000004a2775a0100000004df4aa401000000033f871801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,3,19],⟨[0,1,2],[5]⟩⟩,[(26220,.height 5),(23397,.vote 3 4),(2799,.successor 1),(13995,.both 2 3),(22392,.nested 3 4),(11196,.successor 4)],0x100000011affd02310000000b70ca41f10000000b20b313e10000000b3191acd100000005098530010000000f1c7f69a100000008652c955100000008652c9551000000035bae2001000000086525dab1000000035ba8bde1000000035ba8bde1000000000000000,0x180,5⟩,
  ⟨⟨[0,0,1,3,3,23],⟨[0,1,2],[5]⟩⟩,[(24172,.height 5),(14666,.vote 2 3),(33536,.vote 3 4),(6906,.nested 0 1),(13813,.nested 3 4),(6906,.successor 4)],0x100000012dc231ce10000000d81cf95c10000000d81ca178100000007b7dd888100000005c9e53c010000000e80d8e44100000009a5f061e100000005c9f3e20100000003dbf7ec0100000003dbfb9581000000000000000,0x480,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,3,3,27],⟨[0,1,2],[5]⟩⟩,[(23492,.height 5),(14030,.vote 2 3),(29794,.vote 3 4),(5107,.successor 1),(14299,.gap 2 4),(4086,.nested 3 4),(9192,.successor 4)],0x10000000e61f702010000000996afa88100000007fd8bab010000000aa75b200100000004cb5256010000000d7855700100000005efa1e10100000007fd8f5481000000033240a8010000000332320201000000000000000,0x4410,5⟩,
  ⟨⟨[0,0,1,3,3,31],⟨[0,1,2],[5]⟩⟩,[(19006,.height 5),(15233,.vote 2 3),(65761,.vote 3 4)],0x10000000ede5cb6010000000cbe989c010000000a9ed48201000000087f106801000000065f4c4e010000000a9ed48201000000065f4c4e01000000065f4c4e01000000043f883401000000000000000,0x2400,4⟩,
  ⟨⟨[0,0,1,3,5,3,3],⟨[0,1,2],[]⟩⟩,[(2693,.height 3),(6772,.height 6),(51181,.vote 0 1),(14562,.vote 3 4),(10687,.vote 4 5),(7334,.vote 5 6),(95,.successor 2),(2597,.both 4 5),(4079,.nested 5 6)],0x100000006ebe59c4100000006f3c5aae10000000604de9c21000000048398b7a1000000039c84d56100000003a44e3ef10000000302726d4100000001ce434ca1000000034f5fd411000000030274cc51000000020193dfc100000001813a662100000001813c9b01000000009a183e010000000436788541000000039c7da421000000026843dea100000001ce3c1b61000000018135d241000000009a12d0a1000000021b36ab1100000001ce45324100000000e714d511000000009a167a21000000009a183e01000000000000000,0xe03501000,6⟩,
  ⟨⟨[0,0,1,3,5,3,5],⟨[0,1,2],[]⟩⟩,[(1144,.height 3),(4343,.height 6),(48813,.vote 0 1),(14806,.vote 3 4),(14457,.vote 4 5),(13387,.vote 5 6),(1066,.both 4 5),(1985,.both 5 6)],0x100000004353111c10000000462c0dda100000003c5c4e0a100000002ee6433e10000000272231ee1000000028606bf410000000209c83c61000000015ff72d21000000021e548ce100000001a89e622100000001607d1ae10000000104f16cd10000000104eaff81000000008f462fa100000001de0507510000000188ac222100000000c450900100000000d834306100000000a398c55100000000416acde100000000c46bb88100000000417af441000000004175d001000000000000000,0xd070331039401001c00ea101000,8⟩,
  ⟨⟨[0,0,1,3,5,3,7],⟨[0,1,2],[]⟩⟩,[(1604,.height 3),(4716,.height 6),(53500,.vote 0 1),(14340,.vote 3 4),(12197,.vote 4 5),(9367,.vote 5 6),(1494,.both 4 5),(2783,.both 5 6)],0x10000000484be0f4100000004b8eaa301000000040fcdeb6100000003091f0f210000000282320b2100000002926a035100000002172ff19100000001505e42e100000002683c982100000001f10b13510000000164a7ff91000000010b9a56a1000000010b9dd5f1000000007a4fc66100000002268ed1e1000000011342b80100000000e56881a1000000005bbeb621000000011352af81000000005bc54bc1000000005bc81801000000000000000,0x1c1039400700ea10200,8⟩,
  ⟨⟨[0,0,1,3,5,3,11],⟨[0,1,2],[]⟩⟩,[(5007,.height 6),(47343,.vote 0 1),(18202,.vote 3 4),(16125,.vote 4 5),(9185,.vote 5 6),(1409,.both 4 5),(2625,.both 5 6),(104,.slope 2 3)],0x1000000047e7e00e10000000473dbab1100000003ed1a23e1000000035de69fa100000002bda89701000000020064a17100000001a4e96f11000000017d395e8100000001c0d9ffa100000001a46433e1000000016bc3507100000001245c579100000000cc048bd1000000009356cfa1000000015a36c8f10000000103a4282100000000568bbf410000000081d96ad100000000568ca9a1000000000000000,0x7102671807289380190900100,8⟩,
  ⟨⟨[0,0,1,3,5,3,15],⟨[0,1,2],[]⟩⟩,[(4804,.height 6),(47111,.vote 0 1),(17853,.vote 3 4),(16800,.vote 4 5),(10232,.vote 5 6),(1118,.both 4 5),(2083,.both 5 6)],0x100000004653332410000000465858f9100000003e0755b010000000344d9b6a100000002bb682aa1000000023107584100000001ce4d7811000000018d984b610000000203eb7bc100000001999c9651000000018a84a83100000001236a2d0100000000edecf07100000000a47514e100000000ce08ec010000000044ae21a10000000044aca8c1000000000000000,0x18109c200c026100c8900100,7⟩,
  ⟨⟨[0,0,1,3,5,3,21],⟨[0,1,2],[]⟩⟩,[(2062,.height 5),(3570,.height 6),(55553,.vote 0 1),(16679,.vote 3 4),(13022,.vote 4 5),(6093,.vote 5 6),(413,.successor 2),(1921,.both 3 4),(685,.successor 4)],0x1000000048419487100000004b70aa4e1000000040e2074e100000003221f36d100000002ac238da1000000038424b23100000002c3b0180100000001c026900100000001ef84657100000001b48a1be100000001038767d100000000c88a48a10000000161d9d18100000000a514be010000000194e678310000000126fc3d010000000075fd14010000000075ffe9a1000000000000000,0x209a10453800010,7⟩,
  ⟨⟨[0,0,1,3,5,3,23],⟨[0,1,2],[]⟩⟩,[(2211,.height 5),(3781,.height 6),(57593,.vote 0 1),(15533,.vote 3 4),(12436,.vote 4 5),(5071,.vote 5 6),(489,.successor 2),(2059,.both 3 4),(827,.successor 4)],0x100000004c7a194d100000004fe3f95a100000004492547a1000000034c2036f100000002cd9efbe100000003ad2988e100000002e2cfccd100000001d092aa01000000020f496bd100000001d00ef7a100000001124bbff100000000d30c5de1000000017161d35100000000a9077c01000000013c3d16d1000000007e83b201000000007e79f9e1000000000000000,0x898211300008,6⟩,
  ⟨⟨[0,0,1,3,5,3,31],⟨[0,1,2],[]⟩⟩,[(2498,.height 5),(2498,.height 6),(51017,.vote 0 1),(19355,.vote 3 4),(18228,.vote 4 5),(6404,.vote 5 6)],0x100000004777e600100000004777e600100000003e88e940100000003599ec80100000002caaefc01000000028337160100000001f4474a0100000001accf640100000001accf64010000000165577e01000000011ddf980100000000d667b20100000000d667b201000000008eefcc01000000008eefcc01000000000000000,0x8190104c000080,6⟩,
  ⟨⟨[0,0,1,3,5,3,35],⟨[0,1,2],[]⟩⟩,[(380,.height 3),(36204,.height 6),(8757,.vote 4 5),(142,.successor 1),(663,.successor 2),(18314,.gap 3 5),(18031,.both 4 5),(17510,.successor 5)],0x10000001c814ea9610000001644fa28a100000016f11149e100000012cd936c210000000e9fde35210000000de99a4c410000000de57da671000000064488ea6100000016fb371d3100000012cd7ea7910000000ded91ec410000000a722583f10000000a7232ba01000000042dade4010000000ded91ec410000000a722583f100000006447f8d31000000042da35261000000042dade401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,3,39],⟨[0,1,2],[]⟩⟩,[(37005,.height 6),(8143,.vote 4 5),(19158,.gap 3 5),(17847,.both 4 5),(17847,.successor 5)],0x10000001ceb8aa36100000016d6a12ba1000000178d6ca82100000012fa2580210000000efceed6210000000e462096410000000e46261cf1000000066c63336100000018d3fefec100000013451906110000000eb1d1de010000000ab4a0bab10000000ab492ea0100000004483ac4010000000ab4a0bab1000000044845d16100000004483ac401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,3,43],⟨[0,1,2],[]⟩⟩,[(31796,.height 6),(22854,.vote 4 5),(6777,.successor 1),(696,.successor 2),(6777,.gap 3 5),(18939,.both 4 5),(12162,.successor 5)],0x100000016525dfb9100000014209a95c100000011eedf3c9100000013bfb018a10000000f5c3159a10000000b599cd9e10000000927e142d10000000695335fe10000001509860c910000001065639cd10000000ea0fe6c410000000af8bd2ad10000000818fb98010000000463776c0100000006954939f10000000463864fe1000000000000000,0x880,4⟩,
  ⟨⟨[0,0,1,3,5,3,47],⟨[0,1,2],[]⟩⟩,[(31757,.height 6),(24600,.vote 4 5),(6623,.successor 1),(6623,.gap 3 5),(18510,.both 4 5),(11886,.successor 5)],0x10000001645e89df1000000145b339bd10000001222c209f100000013aea8cd410000000f8b8239410000000b793b99110000000940c2ec7100000006a9831bc1000000154000abe100000010882e64210000000f3db2ac910000000b1a8852f100000008248341010000000471071a010000000470ff8ec1000000000000000,0x1100,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,3,5,3,55],⟨[0,1,2],[]⟩⟩,[(35361,.height 6),(9390,.vote 3 5),(19888,.vote 4 5),(23574,.gap 3 5),(11787,.successor 5)],0x10000001a58935401000000190758c3010000001664e3a1010000000fcebecc010000000d2c49aa010000001513a91001000000127133ee0100000007e75f66010000001513a9100100000011906238010000000a89d4880100000007e75f66010000000d2c49aa010000000544ea44010000000544ea4401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,3,63],⟨[0,1,2],[]⟩⟩,[(28504,.height 6),(11228,.vote 3 4),(60268,.vote 4 5)],0x1000000178dc70c0100000018cf03600100000014fee3ae01000000131d0930010000000fed87a8010000000fed87a8010000000cbe062001000000098e849801000000112ec3fc010000000e9fe09e010000000cbe062001000000098e849801000000098e849801000000065f031001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,3],⟨[0,1,2],[]⟩⟩,[(4560,.height 6),(40094,.vote 0 1),(16237,.vote 3 4),(16991,.vote 4 5),(20271,.vote 5 6),(363,.both 3 4),(581,.nested 4 5),(904,.both 5 6)],0x1000000043f4ad2910000000460646d6100000003d9c625a1000000033509d1b100000002c1e15461000000026e2b325100000002032d5aa100000001c048b90100000001c001ef2100000001448806e100000001019fbbc10000000171ea615100000001019868c100000000d4fffd010000000080cae0110000000085c631a1000000004b89dc310000000042e15d610000000037ba3211000000001648bf010000000042ebf4a100000000164fdf6100000000164c35e1000000000000000,0x15e0c86321921a8507d836a781fb67c7fa786cc00032464880746a7041000800000,13⟩,
  ⟨⟨[0,0,1,3,5,5,5],⟨[0,1,2],[]⟩⟩,[(7576,.height 6),(39370,.vote 1 2),(18741,.vote 4 5),(33231,.vote 5 6),(370,.nested 4 5),(481,.nested 5 6),(231,.slope 3 4)],0x100000005d023bec1000000050415960100000004fd79b10100000005b5b42ac100000004e9a602010000000367740a810000000360d82581000000033930c78100000001bdb0ae0100000001b714c90100000001b078e40100000001b706230100000001b06a3e010000000195faaa010000000032bbabc10000000027b6ee610000000027b60401000000002c14ca410000000021100ce1000000000d3b7381000000000d3f1d010000000006a33801000000000d3f1d010000000013d3af01000000000d37ca01000000000000000,0x9608b141a037c7da51c877f1768183860006,12⟩,
  ⟨⟨[0,0,1,3,5,5,7,3],⟨[0,1,2],[]⟩⟩,[(12683,.height 7),(16003,.vote 3 4),(16089,.vote 4 5),(14722,.vote 5 6),(14338,.vote 6 7),(3357,.both 3 4),(5371,.nested 4 5),(8360,.both 5 6),(9079,.nested 6 7)],0x10000000c6ed79b310000000d655541610000000c14fdbd6100000009091ed591000000080dffac21000000070ed4e87100000006d8b8a56100000004d536c201000000075adeefb100000006719ff33100000004070507e100000004892fd9710000000407099bc1000000026a9f558100000006d8b115710000000406ffb881000000039feec53100000002038488c100000004070560f10000000203851301000000020389a6e100000000ce38f80100000008009e4731000000080de0e56100000005691e799100000004d51bcc210000000406f14161000000026a8bda010000000406f6e9d10000000203769be100000002037b2fc100000000ce2d658100000004d52b4f61000000026a939ba100000002037fc3a100000000ce310f01000000026a98226100000000ce317da100000000ce352721000000000000000,0x110050281228100000,6⟩,
  ⟨⟨[0,0,1,3,5,5,7,5],⟨[0,1,2],[]⟩⟩,[(12616,.height 7),(14292,.vote 3 4),(21623,.vote 4 5),(13922,.vote 5 6),(11519,.vote 6 7),(3339,.both 3 4),(5342,.nested 4 5),(8316,.both 5 6),(9031,.nested 6 7)],0x10000000b5bb1ed910000000dd46d75e10000000c04ad5e21000000087bc245b10000000803243be10000000807a56a6100000006cf7a773100000004ceb5338100000007d1f938310000000668cc1b31000000040186a711000000050433886100000004018fced1000000026758f20100000006cf7fbc410000000401a1add1000000039b1410110000000200dac26100000004017ae1010000000200c2c8110000000200cbefd100000000cd22a601000000096c2ee4e1000000080300202100000004ce99a3e100000004d31ad261000000040181323100000002674d4181000000050403eb0100000004016821010000000200b00811000000029ccb96610000000200b92fd100000000cd13a60100000004ceb1882100000002675eb1e10000000200d0133100000000cd25f58100000002673fa7a100000000cd12c6e100000000cd1a19e1000000000000000,0xe052c182195400800000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,3,5,5,7,7],⟨[0,1,2],[]⟩⟩,[(11113,.height 7),(14870,.vote 3 4),(22744,.vote 4 5),(17598,.vote 5 6),(10746,.vote 6 7),(2941,.both 3 4),(4706,.nested 4 5),(7325,.both 5 6),(7956,.nested 6 7)],0x10000000a0146b2b10000000bbcd808c10000000a9624eb410000000779042791000000070ec537c1000000062f106a5100000005ffb865a1000000043c0d07610000000671bdc89100000005a56010a100000003875f241100000003f95c4931000000038755fc51000000021e03ad2100000005ffaaa7a1000000038753ecf1000000032cf3226100000001c3a3e361000000038754e0b100000001c3a8f12100000001c39fc96100000000b4a51e01000000070eeb5541000000043c30bfc10000000387767ca1000000021e1dad6100000003876e48a100000001c3c2591100000001c3b9315100000000b4b97121000000043c0590c1000000021e046c6100000001c3a6e1d100000000b4aacb21000000021e052f6100000000b4aed62100000000b4a78321000000000000000,0x8336014a098c8000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,7,11],⟨[0,1,2],[]⟩⟩,[(6708,.height 7),(18392,.vote 3 4),(26370,.vote 4 5),(22897,.vote 5 6),(18455,.vote 6 7),(1183,.nested 4 5),(2479,.both 5 6),(3517,.both 6 7)],0x1000000073e02eaa1000000078687e55100000006c58c34a100000005be2d32a1000000051125844100000003d76fe6b100000003844542f1000000034df436c100000003e353c051000000034ca2c4d100000002c0fd14d10000000290de3e5100000002247bf31100000001df6049c10000000314dc73210000000233f47b7100000001d77c5551000000016074fde100000001ecd17ed100000001607ef1810000000119480d9100000000c561c7210000000245f5329100000001fb9e67c100000000fdcee16100000000d388a30100000000549cbb8100000000fdc835410000000054956a6100000000549d6081000000000000000,0x698004016804c0208a8180533ac000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,7,15],⟨[0,1,2],[]⟩⟩,[(7089,.height 7),(18341,.vote 3 4),(26917,.vote 4 5),(23642,.vote 5 6),(16738,.vote 6 7),(1198,.nested 4 5),(2512,.both 5 6),(3563,.both 6 7)],0x100000007a391e4c100000007fc043a9100000007301f4f01000000060def1ec100000005653c0c210000000427675fe100000003cac77db1000000038b5ca561000000042280ffe100000003817c635100000002f414a4c100000002cbc0dbe100000002559443d100000002072d47a100000003387be77100000002506bc01100000001fc82bc41000000017a1eef51000000020c59be71000000017a0a3511000000013621a7f100000000d8be87e1000000020241eca10000000101210dc100000000d63851110000000055b037e100000001013145010000000055c09e010000000055b00901000000000000000,0x1d80402cc80240c1550c14cd60000000000000001000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,7,21],⟨[0,1,2],[]⟩⟩,[(7781,.height 7),(19477,.vote 3 4),(25685,.vote 4 5),(25391,.vote 5 6),(14367,.vote 6 7),(1890,.both 3 4),(1890,.both 5 6),(3521,.both 6 7)],0x100000008361a22d1000000089ec0d31100000007c78a89e10000000670ebc19100000005dbb4934100000006bf722bd100000005cd6f09010000000463f70be100000003a79337a1000000030a69261100000002147d6931000000047f4f52f100000003a8a47731000000027937f02100000003aad5f4f1000000023315673100000002e023333100000001d4541f910000000214806f910000000110d8511100000001d4541f9100000001029143a100000002b52d1d510000000244729c51000000015c43410100000001779b88110000000122394e2100000000741568e100000001223d16210000000074186f410000000074186f41000000000000000,0x4001802261231308c9023260018000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,7,23],⟨[0,1,2],[]⟩⟩,[(7850,.height 7),(19804,.vote 3 4),(25778,.vote 4 5),(25258,.vote 5 6),(14599,.vote 6 7),(1737,.both 3 4),(1737,.both 5 6),(3236,.both 6 7)],0x10000000867e1603100000008c80f548100000007ee463fc1000000069f64fb910000000602434ec100000006b858f07100000005e126b4210000000480f2dc6100000003e7cd83f100000003435dae81000000024d5ba5a1000000048c7835d100000003c0cb52f10000000295f02a2100000003c2cea25100000002417bee7100000002e0876da100000001e0671261000000024d5de7210000000136bdb1e100000001e067126100000001159ff681000000021576d561000000014012f8e1000000010abb6ab1000000006ab03d21000000010abe3c91000000006ab27ea1000000006ab27ea1000000000000000,0x40018024c24498449023240060000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,3,5,5,7,31],⟨[0,1,2],[]⟩⟩,[(2070,.height 6),(3835,.height 7),(20223,.vote 3 4),(25963,.vote 4 5),(32930,.vote 5 6),(14938,.vote 6 7),(41,.both 5 6)],0x100000006ca46598100000006cacac7610000000621d94461000000057863538100000004cf9df52100000004929e07f100000003eb1b06e1000000037d62a5e100000003cb58b2f10000000323a98d410000000298dfb7a100000003408edd510000000298dfb7a1000000022b2756a1000000022d6a7231000000014f74f591000000014f74f59100000000e07a3741000000022499e5010000000149292301000000014929230100000000db70c20100000000eb105fe1000000007445d2a1000000000284baa1000000000000000,0x45001e000058e640ccb995214c0400000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,7,37],⟨[0,1,2],[]⟩⟩,[(3673,.height 6),(18660,.height 7),(20787,.vote 3 4),(26651,.vote 4 5),(7578,.both 3 4),(12125,.nested 4 5),(6063,.successor 5),(4462,.slope 6 7)],0x10000000fb024319100000013e0c4e571000000105da0d7b10000000a925db5510000000a00589a310000000b959c91e10000000905dd4f6100000004c7b77c010000000f3dde1d310000000c0da6112100000006992a243100000008e09d6281000000069925905100000002f62bcc010000000bd1df46c1000000065d5658c1000000060fb1836100000002ba4a35010000000917796ab1000000048bbcdd31000000048bb8495100000001d17d0a010000000bb1d7a0710000000917796ab1000000048bbcdd31000000063d564531000000048bb8495100000001d17d0a0100000005747db1c100000001d18073c100000001d17cca41000000000000000,0x7066418a0100000,6⟩,
  ⟨⟨[0,0,1,3,5,5,7,39],⟨[0,1,2],[]⟩⟩,[(3702,.height 6),(18349,.height 7),(21107,.vote 3 4),(27070,.vote 4 5),(7483,.both 3 4),(11972,.nested 4 5),(5986,.successor 5),(4330,.slope 6 7)],0x10000000f7d59684100000013a06db0810000001028a72e810000000a701c106100000009dff154510000000b9ddf87b100000008f38bc0d100000004c30da3010000000f6943d2710000000bf17d5071000000068ea23bd10000000920aeec61000000068eb48b5100000002f76e10010000000bab9f90a10000000648b980e100000005fc2c56d100000002b17a590100000008fa1de601000000047d0ef1d1000000047d21415100000001cba6e60100000008fa0b9681000000047cfca251000000047d0ef1d100000001cb9840010000000562d76ba100000001cb9841e100000001cba6e7e1000000000000000,0x3833418a0100000,6⟩,
  ⟨⟨[0,0,1,3,5,5,7,47],⟨[0,1,2],[]⟩⟩,[(2033,.height 6),(15932,.height 7),(31786,.vote 3 4),(35814,.vote 4 5),(5988,.nested 4 5),(2994,.successor 5),(5452,.slope 6 7)],0x10000000e2fc101010000000f79fccc810000000cf78424810000000a2bc9d30100000008aa4b4d0100000006fdffbf010000000551acde0100000003a559fd010000000b2cb54f0100000008aa3ca7010000000551a1e1810000000551acde0100000003a559fd0100000001f9071c010000000933d2d20100000005db2d10010000000358b468010000000282874e0100000006b1443101000000042ecf32810000000282874e0100000001ac5a3401000000042ebce30100000001ac4b8e0100000001ac4b8e01000000000000000,0xc8100300000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,7,53],⟨[0,1,2],[]⟩⟩,[(1558,.height 6),(16619,.height 7),(15734,.vote 3 4),(44648,.vote 4 5),(7220,.both 3 4),(5352,.nested 4 5),(2676,.successor 5),(6193,.slope 6 7)],0x10000000bd4fe6fc10000000dbd95e4610000000b42b2276100000007a6884d4100000006ef12fe8100000009f3a3adc10000000782e25fc100000003780fc0010000000b257fc08100000008aa9c03810000000378199081000000075f78940100000005339168a100000001bc93090100000007cbadb3810000000454af4a8100000005c640b0c100000002993016010000000610384f81000000029939e6810000000454b1bea100000001bb75640100000005f1e830e10000000454c40e2100000001bb840a0100000001bb7f3481000000000000000,0x1c066001c5000800000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,7,55],⟨[0,1,2],[]⟩⟩,[(1573,.height 6),(16521,.height 7),(15841,.vote 3 4),(44744,.vote 4 5),(7187,.both 3 4),(5327,.nested 4 5),(2664,.successor 5),(6142,.slope 6 7)],0x10000000bca6bf1910000000dadac39c10000000b35ae108100000007a0d928b100000006ea3aa1610000000a0cb80431000000077d5ac651000000037742ac010000000b1b8c5de100000008a39587a1000000037733f16100000007a8a412a10000000530ad321100000001bdbf540100000007c2bc7ea1000000044fc0f46100000005bf9b725100000002963db10100000006091bdaa100000002962ef661000000044fa8371100000001b974b201000000044fa8371100000001b974b20100000001b97846e1000000000000000,0x1c066001c5000800000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,7,63],⟨[0,1,2],[]⟩⟩,[(1420,.height 6),(14333,.height 7),(27144,.vote 3 4),(50646,.vote 4 5),(6457,.slope 6 7)],0x10000000b265673010000000b00c6f881000000093e148d8100000008b739d90100000006f4876e0100000006f4876e010000000531d50301000000036f22980100000008b739d90100000006f4876e01000000036f2298010000000531d50301000000036f22980100000001ac702d01000000062956d4010000000466abbc01000000038556300100000002a400a4010000000466abbc0100000002a400a40100000002a400a40100000001c2ab180100000001c2b9be01000000000000000,0x1ce01982038400000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,7,71],⟨[0,1,2],[]⟩⟩,[(1272,.height 3),(30532,.height 7),(604,.vote 4 6),(4425,.wait 1 2 1),(12418,.gap 3 6),(10952,.nested 4 5),(22955,.both 5 6),(16843,.successor 6)],0x1000000156b359a2100000016705d19f1000000187aa24b710000000f4c92082100000010d448bb010000001051b106a100000010d448bb010000000a3315b2010000001051ae34c100000010d44534b10000000a55a11f310000000a3309af010000000a331177310000000496f282e1000000156b5b10c10000000dc4ff3fd10000000dc4ff3fd100000007a64ffcd10000000dc4fb050100000007a64c768100000007a64c7681000000030f4a76010000000dc51538d100000007a6624c5100000007a6624c51000000030f5bede100000007a65ec601000000030f591c01000000030f591c01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,3,5,5,7,79],⟨[0,1,2],[]⟩⟩,[(24499,.height 7),(16670,.vote 4 5),(2620,.vote 5 6),(149,.successor 1),(10107,.both 1 2),(1874,.gap 3 6),(10609,.nested 4 5),(22236,.both 5 6),(11238,.successor 6)],0x1000000145bc9a081000000165bf1939100000015a5deb2e1000000119d7570210000001318e4c9810000000da2e573610000000cbb7c17e10000000a5fdc75810000000da2e40b610000000cbb7aafe100000009e1612c0100000007b539dc01000000066b238ae100000004723876810000001342eb9ec10000000ed211e5a10000000a5e77bc41000000076906a8e10000000a5e75a041000000076904e6e100000004dd6e910100000002f6ccee0100000008e474968100000002f6d1ff8100000002f6d09781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,7,87],⟨[0,1,2],[]⟩⟩,[(31122,.height 7),(10185,.vote 3 4),(11457,.vote 4 5),(1103,.successor 2),(16113,.gap 3 6),(15010,.both 5 6),(15010,.successor 6)],0x100000017603859910000001933fcaf710000001924485481000000102c4a7391000000100cc69ad100000013352108c100000013ced777b10000000c013de7010000000e67cbd9310000000e67d4e4d10000000733e38d910000000c012fb1810000000c0138bd210000000566eae14100000017a62b95910000000d490375e10000001034e76be10000000900edad110000000c9ad556010000000566e770010000000900e95f810000000399efa0010000000900fffc91000000039a01b7410000000399fe4601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,7,95],⟨[0,1,2],[]⟩⟩,[(26909,.height 7),(14032,.vote 4 5),(20040,.vote 5 6),(919,.successor 1),(622,.both 1 2),(11580,.gap 3 6),(13742,.both 5 6),(12156,.successor 6)],0x1000000160c0e74110000001580cd0061000000166a051a61000000105ddf3551000000105ddc925100000010ad79d25100000010fe3527d10000000b8a8e5f410000000c30e6ec210000000be3019a2100000006985979710000000a1524a0d100000009a007b17100000004f24323c100000013164420910000000c8f499b210000000e02e08f21000000083e5d5cf100000009d49cee0100000004f24299010000000788df8101000000034c2c6601000000034c1e4ac1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,7,103],⟨[0,1,2],[]⟩⟩,[(36862,.height 7),(2555,.successor 2),(19709,.gap 3 6),(15767,.nested 4 5),(3614,.successor 5),(7954,.both 5 6),(13539,.successor 6)],0x10000001a254049a10000001bc3e962c100000019b7a99b810000001155cad3a1000000110cb8af2100000012de82a0a1000000119eef1aa100000008cf76282100000019fdd54a01000000183a98c5410000000eaf2582e10000000feec151810000000eaf2b0121000000069b9d8041000000183a98c5410000000eaf2582e10000000eaf2b0121000000069b9d804100000013d2e3c0c10000000b03608f210000000b036523010000000467c20e010000000b03608f210000000467be64810000000467c20e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,7,111],⟨[0,1,2],[]⟩⟩,[(31905,.height 7),(12357,.vote 4 5),(825,.successor 1),(1781,.both 1 2),(10405,.gap 3 6),(15880,.nested 4 5),(14792,.both 5 6),(12055,.successor 6)],0x100000017eab469d1000000183fab6a7100000017c04c630100000011bf3dc22100000011bf3af4010000000f601167510000000e5d826c0100000008df9c6c01000000159e25720100000015700caeb10000000eca19e7810000000cbe7fe3e10000000b98af214100000006a7c0550100000015c35f31010000000f874d1c010000000bc7d1c7c100000006a7b1af010000001180b21b010000000b1790b60100000008fb1e3801000000046fd37c01000000046fd37c01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,31,31,0,0,0,0,0,0] [0,0,1,3,5,5,7,111,0,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated6) (Vetted.all validated7)) (Vetted.join (Vetted.all validated8) (Vetted.all validated9))) (Vetted.join (Vetted.join (Vetted.all validated10) (Vetted.all validated11)) (Vetted.join (Vetted.all validated12) (Vetted.all validated13))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,1,7,31,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,1,7,31,31,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,63,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]],.leaf ⟨[0,0,1,1,7,31,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,31,63,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]]]],.leaf ⟨[0,0,1,1,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,15],false⟩ [⟨[0,1],[]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,1,7,31,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,31,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,31,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,31,63,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,31,63,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,31,63,127],true⟩ [⟨[0],[1]⟩]]]],.leaf ⟨[0,0,1,1,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,15],true⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,2,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,1,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,2,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,3],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,2,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,5,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,10],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,5,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,2,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,2,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,10],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,7,31],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,2,10],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,2,15],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,3,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,3],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,3,1,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,11],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,3,1,5,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,37],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,53],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,63],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,79],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,95],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,111],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,15,127],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,1,5,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,37],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,53],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,5,63],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,3,1,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,7,63],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,3,1,11,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,11],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,3,1,11,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,59],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,63],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,79],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,95],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,111],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,15,127],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,1,11,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,59],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,11,63],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,3,1,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,7],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,3,1,15,11,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,63],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,75],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,79],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,91],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,95],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,111],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,11,127],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,3,1,15,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,63],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,79],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,95],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,111],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,15,127],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,1,15,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,15,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,1,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,1,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,2],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,3,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,3,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,27],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,3,31],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,3,5,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,33],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,35],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,37],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,53],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,1,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,5,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,3],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,5,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,5,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,7],false⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,31,31,0,0,0,0,0,0] [0,0,1,3,5,5,7,111,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,31,31,2],⟨[0,1],[]⟩⟩,[(11431,.height 7),(37923,.vote 2 3),(9518,.vote 5 6),(26887,.vote 6 7),(3748,.nested 2 3),(3748,.nested 5 6),(6746,.nested 6 7)],0x10000000c5b309c810000000afeb3f70100000008e134eb0100000008101d16010000000b69f4a1410000000a2844f20100000008bbb06d0100000007a4e5938100000006ce6f3b81000000064868ee010000000324347701000000029e31d301000000010c13ee010000000698c2ff8100000005c250510100000003dfcd5e0100000005f7f53a0100000003fa9fd2810000000324297a8100000003242d2401000000010c0c9b01000000010c13ee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,3],⟨[0,1],[]⟩⟩,[(10309,.height 7),(47473,.vote 2 3),(8560,.vote 5 6),(20815,.vote 6 7),(3380,.nested 2 3),(3380,.nested 5 6),(6084,.nested 6 7)],0x10000000acdb1940100000009ea714f0100000008021838010000000745864b010000000a4b252b01000000092909970100000007e03fab0100000006e4d26f0100000006236ab70100000005aa89e40100000002d544f201000000025c641f0100000000f1c1a6010000000531a91101000000037e7fb301000000056202ff010000000396acaa0100000002d544f20100000002d544f20100000000f1c1a60100000000f1c1a601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,5],⟨[0,1],[]⟩⟩,[(13436,.height 7),(38478,.vote 1 2),(9616,.vote 5 6),(18594,.vote 6 7),(7541,.both 1 2),(4405,.nested 5 6),(7929,.nested 6 7)],0x10000000ab074f8010000000a17a83f110000000e8ad19cd10000000ab54830410000000bf451252100000008b4128ce10000000c847f266100000008fc298d8100000008fc298d8100000007628cb68100000003b14bd9810000000313baa161000000013b1cf2010000000900cf5bd100000005c8d4684100000007980b5e6100000004ad443e8100000004ad443e8100000003b135e081000000013b11f581000000013b11f581000000000000000,0x4000000100000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,7],⟨[0,1],[]⟩⟩,[(5152,.height 7),(20638,.vote 1 2),(43939,.vote 2 3),(10541,.vote 5 6),(15574,.vote 6 7),(1485,.nested 5 6),(2673,.nested 6 7)],0x100000005e4cf7e410000000551691e4100000004a484dd41000000042a9c5e41000000052b2c4cc100000004045f8cc100000004045f8cc10000000384179581000000038417958100000002e831ea810000000185ea1d81000000013614cc61000000008dd97a0100000001f336764100000001939e6a8100000001939e6a81000000013ea57c81000000006a372981000000006a372981000000000000000,0x4200300201000001000800008400800008000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,9],⟨[0,1],[]⟩⟩,[(13983,.height 7),(49410,.vote 2 3),(7117,.vote 5 6),(8402,.vote 6 7),(8252,.nested 2 3),(4585,.nested 5 6),(8252,.nested 6 7)],0x10000000c843df3210000000b2f35432100000008e0faa121000000082c9b17a10000000fbb4216a10000000d5c9f04210000000b0e64622100000009434ff82100000006f5155621000000079906f0e100000003d7bbf0010000000333d810e10000000147ee32010000000a0e06ce4100000008535ad4c100000006052032c100000004de02e1c100000003d7b0f3810000000147df8c010000000147f1db81000000000000000,0x8004002000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,11],⟨[0,1],[]⟩⟩,[(10781,.height 7),(10100,.vote 1 2),(48321,.vote 2 3),(6375,.vote 5 6),(8163,.vote 6 7),(6363,.nested 2 3),(3535,.nested 5 6),(6363,.nested 6 7)],0x100000009b7bcf64100000008b0cd8f8100000006e9af8d01000000065eaa41a10000000d721518810000000a5eadc741000000083c89c44100000007359a5d81000000056e7c5b0100000005ecedbd8100000002f671608100000002780db9a100000000fccccc01000000066b7a974100000003c0cd938100000002f687598100000000fcd7c88100000000fcd7c881000000000000000,0x20008000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,13],⟨[0,1],[]⟩⟩,[(9038,.height 7),(19726,.vote 1 2),(46023,.vote 2 3),(5478,.vote 5 6),(6105,.vote 6 7),(3779,.gap 1 3),(1554,.nested 2 3),(2963,.nested 5 6),(5334,.nested 6 7)],0x100000006c649a941000000063af10dc100000006a406e8c100000005572774810000000aa35f3a410000000756d39d41000000080c372941000000060b3f94c1000000048dc9c5c100000004f7b5dc81000000027bdcc3010000000211d7f42100000000d3f1d00100000004bc6fe9410000000325713cc1000000027be06c8100000000d3f9230100000000d3ee2681000000000000000,0x420000040000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,15],⟨[0,1],[]⟩⟩,[(7696,.height 7),(26850,.vote 1 2),(42993,.vote 2 3),(5257,.vote 5 6),(6371,.vote 6 7),(3766,.nested 2 3),(2523,.nested 5 6),(4542,.nested 6 7)],0x1000000072cf84841000000066bb8d8c1000000055e5b53c100000004c398cc0100000009b44e0e4100000006ee92294100000005e134a4410000000525821ac1000000040d0ac9c1000000043ae20481000000021d72d70100000001c32a5a2100000000b4792c0100000002adda00c1000000021d76808100000000b4807f0100000000b4758281000000000000000,0x2100000080000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,23],⟨[0,1],[2]⟩⟩,[(51917,.vote 1 2),(10650,.vote 5 6),(10778,.vote 6 7),(4557,.nested 5 6),(8202,.nested 6 7),(13898,.late 2 8)],0x10000000d9251a8c10000000c04b1aac10000000b0b7550b10000000a80d8ba010000000ca9221c810000000a63839241000000098de2208100000008d5e39441000000094b38334100000007a386038100000003d1c12d01000000032ed653e10000000145ed800100000004d678f34100000003d1bd83810000000145e62d010000000145f12981000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,23],⟨[0,1,2],[3]⟩⟩,[(56939,.vote 1 2),(9547,.vote 5 6),(9682,.vote 6 7),(4074,.nested 5 6),(7333,.nested 6 7),(12425,.late 3 8)],0x10000000abe98d50100000009dfc6e0e10000000963db44a10000000b519b70610000000949a1b4c1000000088aa49a6100000007e62649c1000000084f0c894100000006d441b601000000036a1d318100000002d873c3c100000001235dd8010000000453441541000000036a282e0100000001236181810000000123652b01000000000000000,0x20000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,23],⟨[0,1,2,3],[]⟩⟩,[(5352,.height 7),(77478,.vote 1 2),(1900,.vote 2 3),(4498,.vote 5 6),(5859,.vote 6 7),(1755,.nested 5 6),(3158,.nested 6 7)],0x100000004a0d19941000000040b76200100000005326953c100000004002ae3c100000004002ae3c100000003670babc10000000394389cc100000002f1106c8100000001788a0b010000000139d61a21000000007d8aac0100000001dcd342c10000000178706881000000007d74b301000000007d870281000000000000000,0x42040,7⟩,
  ⟨⟨[0,0,1,1,7,31,31,31],⟨[0,1],[2]⟩⟩,[(44068,.vote 1 2),(10337,.vote 5 6),(10220,.vote 6 7),(3209,.both 1 2),(7569,.nested 2 3),(4205,.nested 5 6),(7569,.nested 6 7),(12824,.late 2 8)],0x10000000a8273b31100000009ac4017210000000838fe0aa10000000778945c810000000f5a407de10000000b093596210000000995f389a100000008270f1c010000000675f51601000000070c602a81000000038626ed8100000002efd2bc61000000012cb18a0100000003864b8c81000000012cc3d981000000012cc3d981000000000000000,0x100000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,31,31,31],⟨[0,1,2],[]⟩⟩,[(236234,.height 7),(1285384,.vote 1 2),(1996706,.vote 2 3),(649064,.vote 5 6),(831316,.vote 6 7),(463,.nested 5 6),(834,.nested 6 7)],0x100000107ce14f9c1000000ed675f7bc1000000d300a9fdc100000107ce14f9c1000000d300a9fdc1000000d300a9fdc1000000b899f47fc1000000b899f47fc10000009e3c85e281000000695c8d250100000034dfedc101000000349db2300100000000636f5281000000002128c50100000000211dc881000000000000000,0x89ffff10c40300100045fffffffffe0310600500002,89⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,2],⟨[0,1],[]⟩⟩,[(13216,.height 8),(34368,.vote 2 3),(34875,.vote 7 8),(4773,.nested 2 3),(4773,.wait 6 7 6),(7995,.nested 7 8)],0x10000000e602aca010000000ccf0241810000000a52008681000000096869f1010000000d8ce16f010000000c13326c010000000a4b6f9e01000000090a82064100000007f9650841000000076404f96100000005d5b3869100000004aaf879c100000003803ad08100000002ead95f71000000012abf7e0100000007f50d950100000006f944cb8100000004bd6bf901000000076834740100000004f4e3cd4100000003e3c6cf4100000003e3c67f6100000002ead4cb9100000001c019bec1000000012abbd481000000012abb34c1000000000000000,0x100000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,3],⟨[0,1],[]⟩⟩,[(11478,.height 8),(46686,.vote 2 3),(26602,.vote 7 8),(4145,.nested 2 3),(4145,.wait 6 7 6),(6944,.nested 7 8)],0x10000000c18e417810000000b1fd1464100000008f693a2c1000000082bb4d2410000000bc4a8ad210000000a7ca7414100000008f0d859c100000007da1fcfc100000006ecf209c1000000066b313fa100000005113ebeb1000000040dd60901000000030a5eb20100000002889465310000000103700401000000060ea13241000000041df4c241000000066ee73141000000044e17c1c10000000360e9fbc10000000360e133a10000000288a6b4b100000001853dff0100000001037eaa0100000001036d19c1000000000000000,0x1000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,5],⟨[0,1],[]⟩⟩,[(14035,.height 8),(39515,.vote 1 2),(24399,.vote 7 8),(8491,.both 1 2),(5069,.wait 6 7 6),(8491,.nested 7 8)],0x10000000b1a4837d10000000a8d85b5c10000000f96f81df10000000b6831c8810000000c971783a1000000092c94d9e10000000d71c396610000000999eae3410000000999eae34100000007d93e746100000006323d111100000004f4fc3ac100000003b7bbcc8100000003191bfd71000000013d3af0010000000a036ee5f10000000673460881000000087cd7d66100000005439c9b4100000005439c9b4100000004218da461000000031929b91100000001dbe8e2c1000000013d45ec81000000013d41dac1000000000000000,0x80000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,7],⟨[0,1],[]⟩⟩,[(7097,.height 8),(35386,.vote 1 2),(34297,.vote 2 3),(16220,.vote 7 8),(96,.successor 5),(2626,.both 6 7),(4278,.nested 7 8)],0x10000000829a3c741000000075e97cc41000000066abf7b4100000005c87fd6410000000721654b41000000058b4d5541000000058b4d554100000004deda9ac100000004deda9ac100000003fd7a26e100000003267cf96100000002851e3a2100000001e3e2ac41000000019343109100000000a14df2010000000343480e4100000002aa49cbc100000002aa49cbc100000002199050e100000001933a1c6100000000f1db5d2100000000a146c84100000000a14e1b41000000000000000,0x1000000000000000030000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,9],⟨[0,1],[]⟩⟩,[(13636,.height 8),(53076,.vote 2 3),(11617,.vote 7 8),(8220,.nested 2 3),(185,.successor 5),(5045,.both 6 7),(8220,.nested 7 8)],0x10000000c77dce1e10000000b2c871ae100000008e09668e1000000083daaa5610000000fbc70b3610000000d688835e10000000b1c9783e1000000095bab32e1000000070fba80e100000007aaa5bcf1000000060d80a35100000004d78fb11100000003a1b4fe210000000306c051a10000000135e7f0010000000a49dcfb610000000890e875e10000000644f7c3e1000000051eff6ae10000000408edecf10000000306bccb5100000001d0cbd9110000000135e51e210000000135e51e21000000000000000,0x80000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,11],⟨[0,1],[]⟩⟩,[(6791,.height 8),(15700,.vote 1 2),(66147,.vote 2 3),(4664,.vote 7 8),(92,.successor 5),(2512,.both 6 7),(4094,.nested 7 8)],0x10000000777b0df0100000006b5661a010000000606a0e401000000053f74bb41000000070d3f1d810000000588a99381000000054e18e68100000004a9167801000000046e85cb0100000003d16d79810000000303ac2b4100000002695af58100000001cf0917010000000181c85a01000000009a52d601000000031f5e3b81000000028cf48b01000000020274f7810000000181dd144100000000e78bde81000000009a636b01000000009a4d7201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,13],⟨[0,1],[]⟩⟩,[(8548,.height 8),(32722,.vote 1 2),(36172,.vote 2 3),(8973,.vote 7 8),(5153,.nested 2 3),(116,.successor 5),(3163,.both 6 7),(5153,.nested 7 8)],0x100000007d0dc97e100000007012898a10000000590965921000000052a7777010000000b77bac3e1000000081e09ac6100000006f72e466100000005ddc36da1000000046d312e2100000004ce50edd100000003cb551711000000030900d2310000000246c6636100000001e5b1695100000000c243720100000003ee207e610000000335d75ea100000002878697d100000001e5ac7a11000000012358353100000000c23f7f6100000000c24a7be1000000000000000,0x200000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,15],⟨[0,1],[]⟩⟩,[(8093,.height 8),(12585,.vote 1 2),(56890,.vote 2 3),(9570,.vote 7 8),(4879,.nested 2 3),(110,.successor 5),(2994,.both 6 7),(4879,.nested 7 8)],0x1000000076654570100000006a1af27410000000544b5fec100000004e40c34e10000000adb80580100000007af7161810000000652783901000000058dd309410000000430d9e0c1000000048cd3d7a100000003979848c100000002dfb139610000000227c415c100000001cbc5469100000000b7e81401000000030a26c34100000002651b9ba100000001cbd416c10000000113ed076100000000b7f3edc100000000b7e8f141000000000000000,0x8004000000400000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,23],⟨[0,1],[2]⟩⟩,[(37841,.vote 7 8),(11418,.wait 6 7 6),(19126,.nested 7 8),(31615,.late 2 9)],0x10000001f563a4f010000001bcdb722010000001996c1c691000000185c00bfc10000001940a8f3b100000018179a5f810000001631a37ee1000000148f17328100000015a0b0b38100000011ae0512c10000000df52afd210000000b2a8c5481000000085fe8550100000006fa90fe6100000002caa056010000000bdb7f8681000000094e2410c100000006fa9a2621000000042ffb7d8100000002caa7a90100000002caa07581000000000000000,0x1000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,31,31,63,23],⟨[0,1,2],[]⟩⟩,[(4172,.height 8),(27204,.vote 1 2),(44601,.vote 2 3),(2397,.vote 6 7),(20848,.vote 7 8),(11,.successor 5),(292,.both 6 7),(475,.nested 7 8)],0x100000004d5b949a1000000045dcbb04100000003e70001a100000004d406698100000003e54d218100000003e54d2181000000036df07d810000000374bbfe0100000002fae75c0100000002a47ad861000000022bb0310100000001b8f3f70100000000f76abb0100000000d38b4601000000004eb80801000000003ea909010000000035aa9081000000001ad402010000000011dd6b010000000011efba81000000000000000,0x1f9fe7ffe3ffef0840f90c70860180ffffffff3ffffff9fffff9ffff9fffcfff9f1e186003c4c080c00f861c070003801c0081c02040408000013f9ff3ff3fff1fff9e10c0ff3c98f0980c0607ffffffffffaffffffffff3ffffffff9fffffffcffffffcffffff3ffffe7ffff3fffe7f9f0c3800f120407003e18701c000e01c000bffffffffffcffffffffff3ffffffff9fffffff9ffffff9fffffcfffff3ffff3fffcff1e10c0070000c0070404040402,45⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,31],⟨[0,1],[]⟩⟩,[(5209,.height 8),(24019,.vote 1 2),(50606,.vote 2 3),(1665,.vote 6 7),(16226,.vote 7 8),(31,.successor 5),(853,.both 6 7),(1390,.nested 7 8)],0x1000000064a6712e100000005b55f37e10000000520575ce1000000048b4f81e100000005b55f37e1000000048b4f81e1000000048b4f81e100000003f647a6e100000003f647a6e1000000036ddf357100000002eccb1e910000000270e9049100000001e9799921000000014351664100000000da86620100000000b76136b1000000009d3f2c61000000004e990f9100000000346cd5210000000034658221000000000000000,0xe003001c1030000e08102060580000000001800800c0000000e003000e0c0c0c1c00180081000007001020000000802,8⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,63],⟨[0,1],[2]⟩⟩,[(40852,.vote 1 2),(24762,.vote 2 3),(5901,.vote 7 8),(2527,.both 1 2),(6043,.nested 2 3),(3777,.both 6 7),(6043,.nested 7 8),(10097,.late 2 9)],0x100000008334572d1000000078b3a89410000000660fcd16100000005cf7124e10000000c15f7982100000008a9ee8841000000077fb0d061000000065ecb2461000000050502a2610000000545dbc7310000000487ed92310000000339964a1100000002b7ef90210000000243f9130100000000e7f8c4010000000243ffa83100000000e7fe082100000000e801b1a1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,63],⟨[0,1,2],[3]⟩⟩,[(48722,.vote 1 2),(19487,.vote 2 3),(5449,.vote 7 8),(2336,.both 1 2),(5588,.nested 2 3),(3492,.both 6 7),(5588,.nested 7 8),(9337,.late 3 9)],0x100000006f9ef358100000005e60fbb21000000055f826b810000000b2d1dbb210000000803096b8100000006ef29f12100000005e40f868100000004a4500e8100000004e04524c100000004309ee4c100000002fb82f341000000028398ac810000000218464aa100000000d684fe0100000002185269c100000000d68eb08100000000d6800a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,63],⟨[0,1,2,3],[]⟩⟩,[(1740,.height 6),(3133,.height 8),(87962,.vote 1 2),(2640,.vote 7 8),(3133,.nested 2 3),(1392,.nested 7 8)],0x100000002cd003f010000000296415a81000000064d5c050100000004566f3d810000000376584c0100000002eaed61010000000237a7d301000000025f82760100000001f1f60701000000017a7c1701000000012ace240100000000f8fb038100000000639eee0100000000f8e8b40100000000639048010000000063904801000000000000000,0x4080,7⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,95],⟨[0,1],[]⟩⟩,[(1043,.height 7),(4142,.height 8),(22775,.vote 1 2),(47142,.vote 2 3),(20077,.vote 5 6),(3735,.vote 6 7),(1085,.slope 7 8)],0x100000005a9febb010000000515a6a80100000004814e950100000003ecf682010000000515a6a80100000003ecf6820100000003ecf6820100000003589e6f0100000003589e6f0100000002c4465c01000000019b963601000000014420130100000001073e2301000000010662690100000000aeec460100000000b6a5d0010000000079c3e001000000000000000,0xd3080366100080100000018000000000d308006a000040200000,7⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,127],⟨[0,1],[2]⟩⟩,[(55401,.vote 1 2),(11894,.vote 2 3),(10062,.vote 5 6),(3237,.both 1 2),(6468,.nested 2 3),(6468,.late 2 8),(6468,.late 2 9)],0x10000000ab00d191100000009cfa1562100000008ac9a7d51000000079708fe010000000e8fe591610000000a88ae62210000000965a7d52100000007f38f84010000000681756c010000000681756c0100000004d1ac5001000000050f5b5401000000039d413c01000000022b27240100000001721a180100000001721a1801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,127],⟨[0,1,2],[3]⟩⟩,[(64320,.vote 1 2),(6063,.vote 2 3),(9112,.vote 5 6),(2932,.both 1 2),(5858,.nested 2 3),(5858,.late 3 8),(5858,.late 3 9)],0x100000008e2be038100000007db321f0100000006dfc95f010000000d304df401000000098a5749810000000882cb6501000000073396020100000005e463760100000005e4637601000000045d532801000000049530ea010000000345fe5e0100000001f6cbd201000000014f328c01000000014f328c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,31,31,63,127],⟨[0,1,2,3],[]⟩⟩,[(2525,.height 7),(2525,.height 8),(88497,.vote 1 2),(3928,.vote 5 6),(2525,.nested 2 3)],0x10000000362e3d40100000002f687598100000006354c5a01000000045fbb9c8100000003ab217b01000000031aa62d01000000028a2adf01000000028a2adf0100000001e19b040100000001f9af9101000000016934430100000000d8b8f50100000000907b4e0100000000907b4e01000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,191],⟨[0,1],[]⟩⟩,[(4714,.height 8),(22538,.vote 1 2),(47584,.vote 2 3),(8627,.vote 5 6),(16535,.vote 6 7),(2,.both 6 7)],0x1000000065256a56100000005cb784761000000054499e96100000004bdbb8b6100000005cb78476100000004bdbb8b6100000004bdbb8b610000000436dd2d610000000436dd2d6100000003afffe30100000002a240ffc1000000021b4e99a100000001947ff541000000010dfba281000000010dbcbc0100000000001f7341000000000000000,0x8000a000140000000100000000205002800010080000,7⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,255],⟨[0,1],[2]⟩⟩,[(77753,.vote 1 2),(4851,.vote 2 3),(2060,.successor 1),(15336,.late 2 9)],0x10000000ee4a599010000000d68d145010000000cde0b92810000000b6c05ce010000000e463a05010000000b4e8ddc010000000b4e915d0100000009d2b988010000000a489950010000000891d5180100000006db10e00100000006db10e00100000005244ca80100000005244ca801000000036d887001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,255],⟨[0,1,2],[3]⟩⟩,[(79175,.vote 1 2),(3409,.both 1 2),(2527,.nested 2 3),(1264,.successor 3),(13625,.late 3 9)],0x10000000b79ce13d10000000b79bf0d710000000a181e6c810000000cdb5a42810000000a1810ad210000000a1803cc4100000008b665720100000008b67418010000000754bec701000000061741ec01000000061741ec0100000004917171010000000491717101000000030ba0f601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,63,255],⟨[0,1,2,3],[]⟩⟩,[(4971,.height 8),(94054,.vote 1 2),(975,.vote 2 3)],0x10000000471c5880100000003e38cd70100000004fffe390100000003e38cd70100000003e38cd7010000000355542601000000035554260100000002c71b75010000000238e2c4010000000238e2c40100000001aaaa130100000001aaaa1301000000011c716201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,95],⟨[0,1],[]⟩⟩,[(16776,.height 7),(30100,.vote 1 2),(33952,.vote 5 6),(4793,.nested 2 3),(9586,.nested 5 6),(4793,.successor 6)],0x10000000fe448b6810000000e2699dd410000000c96a456810000000afb3dbc0100000012bfa346810000000da8e2a3010000000c52102f810000000a72191781000000095fd72181000000095fd37801000000040482570100000006b225694100000002adac3a0100000002ada4e701000000000000000,0x3000000000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,127],⟨[0,1],[]⟩⟩,[(10220,.height 7),(50518,.vote 1 2),(7466,.vote 2 3),(31796,.vote 5 6)],0x10000000b1d2c420100000009f8c6be0100000009232c200100000007fec69c010000000a4791a40100000007fec69c0100000007fec69c0100000006da61180100000006da61180100000005b5fb9401000000036d308c01000000036d308c010000000248cb0801000000000000000,0x2000000000100000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,63,2],⟨[0,1],[]⟩⟩,[(16738,.height 7),(20870,.vote 2 3),(54953,.vote 6 7),(7439,.nested 6 7)],0x100000012b4c7bc0100000010a0b1bec10000000e1074eb410000000c7885c4410000000e0796b7610000000c7885c4410000000c0e1b55c10000000a646fc7010000000a646fc701000000085059c9c1000000063c43cc81000000021417d201000000085050a2010000000746468dc10000000532326541000000053232654100000004282851010000000428285101000000031e1e3cc10000000214142881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,63,3],⟨[0,1],[]⟩⟩,[(14344,.height 7),(38698,.vote 2 3),(40582,.vote 6 7),(6375,.nested 6 7)],0x10000000faca7fd810000000e3fde5ec10000000c0d7ddd410000000aafe73c410000000c05e45e610000000aafe73c410000000a54b549c100000008e7ebab0100000008e7ebab01000000071ff019c10000000557f4888100000001c7fd6601000000063bea13c10000000473f057410000000473f05741000000038ff37901000000038ff3790100000002abf69ac100000001c7f9bc81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,63,5],⟨[0,1],[]⟩⟩,[(12164,.height 7),(76940,.vote 1 2),(10896,.nested 6 7)],0x10000000aea6b1801000000098e674c010000000a44400801000000089a4d10010000000ab676500100000007fe6eb801000000089a4d100100000006f05a180100000006f05a18010000000546672001000000039c74280100000000488e38010000000922072801000000079c5b4c01000000079c5b4c010000000616af70010000000616af70010000000491039401000000030b57b801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,7],⟨[0,1],[]⟩⟩,[(8593,.height 7),(42707,.vote 1 2),(19184,.vote 2 3),(25698,.vote 6 7),(3819,.nested 6 7)],0x1000000094887b9410000000852aeb641000000073869f8410000000666fcb041000000081c0d1dc100000006305b17c100000006305b17c10000000555d2e1010000000555d2e1010000000444a911c100000003337f428100000001112ba40100000002aae3f24100000002224ff50100000002224ff5010000000199bbf7c1000000011127fa81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,9],⟨[0,1],[]⟩⟩,[(16358,.height 7),(52065,.vote 2 3),(17038,.vote 6 7),(7270,.nested 2 3),(7270,.nested 6 7)],0x10000000ed413a7810000000d3411da010000000b2c10838100000009a60e984100000010c20a1f410000000e38095d810000000c300bb0810000000a280a5a0100000008200cad010000000820090381000000061807ad01000000020805000100000008a1f61f41000000071bf7dd810000000513fa3081000000040ffb5a01000000030bfc83810000000207fdad01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,11],⟨[0,1],[]⟩⟩,[(13840,.height 7),(58672,.vote 2 3),(15186,.vote 6 7),(6151,.nested 2 3),(6151,.nested 6 7)],0x10000000c8bbbfac10000000b2bc39c0100000009652355010000000829d4a4a10000000dbfb00a010000000c07ba08c100000009f7c839c10000000897cfdb0100000006dfdbae8100000006dfd9d9c10000000527e3d88100000001b7f7d6010000000603d69bc1000000036fe859010000000293ee42c100000001b7f42c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,13],⟨[0,1],[]⟩⟩,[(10684,.height 7),(1814,.vote 1 2),(64779,.vote 2 3),(13227,.vote 6 7),(4748,.gap 1 3),(4748,.nested 6 7)],0x100000007f5e81a01000000074c138a01000000085bc25201000000064d5108810000000a9600fc8100000007b1e66f01000000090580e90100000006a2305401000000054e95da01000000054e8e870100000003faecba010000000153a920010000000460b0f90100000002a734f40100000001fd67b70100000001539a7a01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,31,63,15],⟨[0,1],[]⟩⟩,[(9627,.height 7),(10524,.vote 1 2),(58460,.vote 2 3),(12832,.vote 6 7),(4278,.nested 2 3),(4278,.nested 6 7)],0x100000008ba21418100000007c54c4101000000068911aa0100000005adbc5f410000000b449389c1000000082102098100000006ef05848100000005fa30840100000004c833ff0100000004c829028100000003962181010000000132127e010000000263f90a0100000001cafac7810000000131fc8501000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,63,23],⟨[0,1],[2]⟩⟩,[(76320,.vote 1 2),(11307,.nested 6 7),(12373,.late 2 8)],0x10000000aa7a9dc410000000945ab4d410000000867c8133100000007f1275da100000009ce8422a100000007c8b77f81000000070a8704a10000000666b8f081000000070878690100000005559a1dc100000003a2bbd281000000003cff3c0100000006517ab50100000004bd1c07c10000000328bd5a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,23],⟨[0,1,2],[3]⟩⟩,[(77844,.vote 1 2),(10582,.nested 6 7),(11573,.late 3 8)],0x100000008abf2e28100000007dc686121000000076d751241000000092beee52100000007479cf6010000000695b8872100000005fc81c7010000000693e2380100000004fd16d08100000003664b69010000000038b49a0100000005e9c46a01000000046f534f8100000002f4e23501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,23],⟨[0,1,2,3],[]⟩⟩,[(6319,.height 7),(83194,.vote 1 2),(7678,.vote 6 7),(2809,.nested 6 7)],0x1000000053473c9c100000004830349e100000005e28b0c810000000478f792810000000478f7928100000003c42dd58100000003ec5cb30100000003237b8741000000025a9a5b8100000000c8d804010000000191d4a701000000012d5f7d4100000000c8ea5381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,31],⟨[0,1],[2]⟩⟩,[(33577,.vote 1 2),(53615,.vote 2 3),(6033,.nested 6 7),(6775,.late 2 8)],0x1000000068f6f4d8100000005cd99b881000000049244c7910000000449ee8e81000000056575b2e10000000449ee8e8100000003e1ca88e1000000038818f981000000038818f98100000002f16a254100000002046dcf81000000002a7524010000000287454b4100000001af838781000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,31,63,31],⟨[0,1,2],[]⟩⟩,[(5397,.height 7),(29853,.vote 1 2),(46441,.vote 2 3),(18309,.vote 6 7),(1,.nested 6 7)],0x1000000056da44a8100000004d33b7b810000000438d2ac81000000056da44a810000000438d2ac810000000438d2ac81000000039e69dd81000000039e69dd81000000030402e3410000000269983f810000000134c2f80100000000001b77410000000000124f81000000000000000,0x10000000,6⟩,
  ⟨⟨[0,0,1,1,7,31,63,63],⟨[0,1],[2]⟩⟩,[(37705,.vote 1 2),(40217,.vote 2 3),(3737,.vote 6 7),(961,.both 1 2),(2806,.nested 2 3),(4484,.nested 6 7),(10090,.late 2 8)],0x10000000939017b510000000849e9f6a100000006c3f773d1000000063b81b5010000000a1100bf210000000799f604a100000006a4242de100000005e387bc010000000542f8380100000004c2da5e0100000003c23f73010000000140c724010000000140b87e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,63],⟨[0,1,2],[3]⟩⟩,[(40050,.vote 1 2),(36529,.vote 2 3),(3457,.vote 6 7),(2335,.both 1 2),(4148,.nested 2 3),(4148,.nested 6 7),(9333,.late 3 8)],0x100000006ef03a66100000006246949c10000000554c3e20100000009ed423241000000072a5a1461000000067d6c3b8100000005726f1901000000048515610100000004676a2a01000000037a1072010000000128b026010000000128b02601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,63],⟨[0,1,2,3],[]⟩⟩,[(2757,.height 6),(2757,.height 7),(88728,.vote 1 2),(1162,.vote 2 3),(1838,.vote 6 7),(2757,.nested 2 3)],0x10000000363a9950100000002ed5846810000000678724b010000000477bca18100000003b28a74010000000314c8b601000000027706f801000000027706f80100000001d9453a01000000009dc1be01000000009dc1be01000000000000000,0x20,6⟩,
  ⟨⟨[0,0,1,1,7,31,63,127],⟨[0,1],[2]⟩⟩,[(37614,.vote 1 2),(50414,.vote 2 3),(1418,.successor 1),(10554,.late 2 8)],0x100000009be70a90100000008b90e990100000007acf7ffa100000006ae4a790100000008a4d21641000000069a019a01000000069a0df64100000005949f8a0100000005e5c3060100000004b7cf38010000000389db6a01000000025be79c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,127],⟨[0,1,2],[3]⟩⟩,[(34553,.vote 1 2),(50599,.vote 2 3),(2431,.both 1 2),(1802,.nested 2 3),(901,.successor 3),(9714,.late 3 8)],0x10000000814b3936100000007188f9991000000061c6848010000000814b8be61000000061c6ae561000000061c6ad5a1000000052043f101000000052043f10100000004241f9a010000000341c26201000000022bd6ec01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,127],⟨[0,1,2,3],[]⟩⟩,[(4971,.height 7),(62246,.vote 1 2),(32783,.vote 2 3)],0x100000003e38cd70100000003555426010000000471c588010000000355542601000000035554260100000002c71b750100000002c71b75010000000238e2c40100000001aaaa1301000000011c716201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,9],⟨[0,1],[]⟩⟩,[(23586,.height 4),(31091,.vote 2 3),(2518,.successor 0),(12589,.both 1 2),(20143,.nested 2 3),(10072,.successor 3)],0x10000000a4a9a4fd10000000a02903ba10000000a11aec6b10000000487f920010000000d97dcb821000000078d448801000000078d36cc61000000030546fc01000000078d49de710000000305563da100000003054b4121000000000000000,0xc0,5⟩,
  ⟨⟨[0,0,1,1,11],⟨[0,1],[]⟩⟩,[(21445,.height 4),(14433,.vote 1 2),(45741,.vote 2 3),(12254,.nested 2 3),(6127,.successor 3)],0x10000000d5a55fe810000000bfbbb5b0100000006d90188010000000522c126010000000d0690ae81000000088f38c2410000000522c12601000000036c80c401000000036c797101000000000000000,0x1a60,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,13],⟨[0,1],[]⟩⟩,[(15627,.height 4),(30565,.vote 1 2),(53779,.vote 2 3),(28,.both 1 2)],0x10000000a78353cc100000008b9f9d28100000005419374c1000000053d46b30100000008ba361d81000000053bcab08100000003819fbd01000000037e2f22010000000001b84d81000000000000000,0x180,5⟩,
  ⟨⟨[0,0,1,1,15],⟨[0,1],[]⟩⟩,[(14087,.height 4),(31826,.vote 1 2),(54087,.vote 2 3)],0x10000000972319e0100000007df295901000000064c21140100000004b918cf0100000007df29590100000004b918cf0100000004b918cf010000000326108a01000000000000000,0x180,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,1],⟨[0],[]⟩⟩,[(25716,.height 7),(16763,.vote 5 6),(33912,.vote 6 7),(8432,.nested 5 6),(15177,.nested 6 7)],0x10000001b173bec010000001a3e20168100000017caf0654100000017caf06541000000147ea4de8100000017caf06541000000147ea4de81000000147ea4de8100000011325957c100000011325957c10000000e225d45010000000711274f8100000005e3b00481000000025b0be2010000000f500082010000000d313aec410000000d313aec410000000b127556810000000d313aec410000000b127556810000000b1275568100000008f3afc0c100000008f3afc0c10000000711399f01000000025b0f8b81000000025b1a8801000000000000000,0x200000,4⟩,
  ⟨⟨[0,0,1,1,7,31,31,2],⟨[0],[1]⟩⟩,[(33144,.vote 5 7),(11428,.nested 5 6),(20571,.nested 6 7),(34856,.late 1 8)],0x10000001fdfc3eae10000001f6eff10a10000001d0e67df610000001bb717142100000018960847210000001b9e914ec10000001896084721000000176fc306a1000000141da8aee1000000141da8aee10000000ff70661a100000007fb8a0ea100000009942eca01000000033164ee010000001110b8e1a10000001048d427610000000d692706210000000d692706210000000a8979e4e10000000a8979e4e100000007fb8a0ea100000003316fea81000000033164ee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,3],⟨[0],[1]⟩⟩,[(19014,.vote 5 6),(21833,.nested 5 6),(28818,.nested 6 7),(30336,.late 1 8)],0x10000001b5176fef10000001a338479c10000001970063f41000000178f1277c1000000153dfb69c1000000176cb7e981000000153dfb69c100000013a1bcbec1000000110bf09441000000110bf094410000000d760f298100000003d9a6a90100000006c756d3810000000056dc540100000017e926c54100000013e28a19c100000013e28a19c10000000fdbed6e410000000fdbed6e410000000c717a2d81000000032bee010100000006199e2b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,31,5],⟨[0],[1]⟩⟩,[(22971,.vote 5 7),(12368,.nested 5 6),(23302,.nested 6 7),(1299,.late 1 6),(40061,.late 1 8)],0x1000000259b23e1d100000022d2fe0ac100000020af6e60c100000022345343410000001cee5656c10000002093a72c010000001ba0ffddc10000001cee5656c100000017a8596a4100000017a8596a4100000012bad2f9c1000000095d6e10c10000000b3cdf7e0100000003bef52a0100000013387e9b410000000fd1fc43c10000000fd1fc43c10000000c6b79ec410000000c6b79ec41000000095d6e10c100000003befc7d0100000003bef52a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,7],⟨[0],[1]⟩⟩,[(3089,.vote 5 6),(21818,.vote 5 7),(12836,.nested 5 6),(23106,.nested 6 7),(39151,.late 1 8)],0x100000023ea7bd78100000021ac39c1210000001fa5e8bec10000001fa5e8bec10000001c222563c10000001f37bb2dc10000001ad79cb0c10000001ad79cb0c1000000171cc28d41000000171cc28d4100000012732f21c100000008f75cea410000000ac24e8a0100000003961a2e010000000f94c9c2c10000000c5a7403410000000c5a740341000000097bedaec1000000039630270100000003961a2e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,9],⟨[0],[1]⟩⟩,[(8438,.vote 5 6),(12988,.vote 5 7),(26191,.nested 2 3),(11641,.nested 6 7),(14551,.late 1 6),(26191,.late 1 8)],0x10000001f7fa584a10000001d9f141d210000001c3f081aa100000014edb49221000000134d631e0100000029756df6c100000022c03273e10000001b6edeeb61000000168df84aa1000000100cc8732100000011ad11a9e100000008217bcd6100000009c1baf20100000003408ec4010000001c7332e6c1000000175e3ec5e1000000100ceb3d610000000ccc4bfea1000000098bacbfe10000000340a1138100000003409d6a01000000000000000,0x10000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,11],⟨[0],[1]⟩⟩,[(18416,.vote 5 6),(15449,.vote 6 7),(16649,.nested 2 3),(10997,.nested 6 7),(13746,.late 1 6),(24743,.late 1 8)],0x1000000224920e2a100000020350b07a10000001eae92dfc100000019a7aaa1c1000000163b8b37a1000000254ebed841000000204dd814010000001b09b39101000000170b2dd1c100000012b533c441000000126f57db010000000937abed8100000007ae618e0100000003128d6c010000001403a264010000000c4a3ed7c10000000937af9701000000031291158100000003128d6c01000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,13],⟨[0],[1]⟩⟩,[(19916,.vote 5 6),(18470,.vote 6 7),(9588,.nested 5 6),(18486,.nested 6 7),(1535,.late 1 6),(32006,.late 1 8)],0x100000020db8cef010000001eabe82ca10000001cefdc5a810000001d1bef5001000000191a3540c10000001d5e0bc041000000195c51b1010000001a64c372010000001620ecf28100000015187b31810000001221aa9a010000000910d54d01000000078e0d300100000003059ee0010000000e4e47f2010000000b8d40e2810000000910cdfa010000000305978d0100000003059ee001000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,15],⟨[0],[1]⟩⟩,[(20054,.vote 5 6),(18731,.vote 6 7),(10464,.nested 5 6),(18836,.nested 6 7),(31916,.late 1 8)],0x10000001f62bf24410000001d6cedaa810000001bc6653b010000001bc6653b01000000181ed12c810000001bf34dd00100000018622e0c0100000018622e0c010000001557c80701000000144a548901000000118ac6ac0100000008c5635601000000074f1be80100000002ec7190010000000b1c3a8f0100000008c571fc0100000002ec80360100000002ec719001000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,23],⟨[0],[1]⟩⟩,[(11087,.vote 1 2),(19650,.vote 5 6),(19805,.vote 6 7),(8454,.nested 5 6),(15218,.nested 6 7),(25786,.late 1 8)],0x10000001b00ef9be100000017a1d6d9c1000000164c75f781000000164c75f781000000137cdbd3c10000001803fb0e8100000013466f550100000013466f55010000001064b10701000000113e6302010000000e2c437301000000071625630100000005e7ba9041000000025cb4b00100000008f9ea9a010000000716256301000000025cbc0301000000025cad5d01000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,31],⟨[0],[1]⟩⟩,[(7926,.vote 1 2),(18052,.vote 5 6),(17848,.vote 6 7),(13218,.nested 2 3),(7343,.nested 5 6),(13218,.nested 6 7),(22396,.late 1 8)],0x10000001554d94b8100000012d7b786c1000000120dc2c6c10000000e5c55f7c10000000d0c405ec100000019305c0781000000146f19fcc100000010bdad2dc10000000e3cebf9c10000000b4894edc10000000c4f3b16810000000627980d010000000520fa21a1000000020d2b5c010000000627b90281000000020d415501000000020d365881000000000000000,0x100000,6⟩,
  ⟨⟨[0,0,1,1,7,31,31,63],⟨[0],[1]⟩⟩,[(16319,.vote 1 2),(71901,.vote 2 3),(1714,.vote 6 7),(1764,.late 1 7),(8303,.late 1 8)],0x10000000aef93e5010000000934d0bfe100000008af8a1301000000078f852a01000000066f80410100000008af8a1301000000066f804101000000066f804101000000054f7b5801000000054f7b5801000000042f766f0100000003199ad78100000002c8a6f70100000001db19fa010000000064efd801000000000000000,0x800000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,31,31,95],⟨[0],[1]⟩⟩,[(28146,.nested 5 6),(14073,.successor 6),(4263,.late 1 6),(53518,.late 1 8)],0x100000034dc2484010000003163f8e5210000002e6703d5010000002e6703d50100000027f1e326010000002e6703d50100000027f1e3260100000027f1e32601000000217cc27701000000217cc277010000001d639460810000000d39976d01000000160ab032c100000008d10f9e0100000008d116f101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,31,127],⟨[0],[1]⟩⟩,[(36846,.vote 5 6),(6686,.successor 0),(6686,.nested 5 6),(49781,.late 1 8)],0x10000002efd2647c10000002e858bf4a100000029b4a2fe810000002b3336728100000025a2f783810000002b3336728100000025a2f7838100000025a2f783810000002012b894810000002012b894810000001ab24c14010000000f32295901000000128ef51e010000000b207dde01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,1],⟨[0],[]⟩⟩,[(51467,.height 7),(48533,.nested 6 7)],0x100000032693585410000002fb2f05dc10000002b4d9760810000002b4d9760810000002431f93bc10000002b4d9760810000002431f93bc10000002431f93bc10000001d165b17010000001d165b170100000015fabcf2410000000edf1ecd8100000000a7e284010000002f75ba334100000028ae0d508100000028ae0d508100000021e6606dc100000028ae0d508100000021e6606dc100000021e6606dc10000001b1eb38b010000001b1eb38b01000000145706a8410000000d8f59c581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,31,63,2],⟨[0],[1]⟩⟩,[(49154,.nested 6 7),(50846,.late 1 8)],0x10000002dd214d9310000002eb74b63410000002ab6927d01000000278239f18100000023a84799810000002747a1554100000023a847998100000020e92046810000001c99fcb6010000001c99fcb601000000158bb1d2810000000e7d66ef010000000060d128010000002d039e2f4100000029334ddd0100000022556b8d8100000022556b8d810000001b77893e010000001b77893e010000001499a6ee810000000dbbc49f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,63,3],⟨[0],[1]⟩⟩,[(48635,.nested 6 7),(51365,.late 1 8)],0x10000002e661ac1010000002c80f025610000002b34c9478100000028091a2441000000241b5b704100000027cf1feae1000000241b5b70410000002163a0bfc10000001d01ed99010000001d01ed990100000015e87fc1c10000000ecf11ea81000000009c363c0100000028c3f0578100000021f89d9e4100000021f89d9e410000001b2d4ae5010000001b2d4ae5010000001461f82bc10000000d96a57281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,31,63,5],⟨[0],[1]⟩⟩,[(47245,.nested 6 7),(52755,.late 1 8)],0x10000002ff28b3fb10000002c2cbfa6a100000029725481c10000002c86d0ec81000000254f8f95c1000000293a027a2100000022abb73a41000000254f8f95c10000001e184e3f010000001e184e3f0100000016e10ce8410000000fa9cb9181000000013b48e4010000002799ad5c8100000021001077c100000021001077c10000001a667393010000001a6673930100000013ccd6ae410000000d3339c981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,7],⟨[0],[1]⟩⟩,[(47341,.nested 6 7),(52659,.late 1 8)],0x10000002f03887f210000002c128792a1000000295961c9c1000000295961c9c1000000253a465dc10000002877a47b4100000022950e724100000022950e72410000001e05145f010000001e05145f0100000016cfe260410000000f9ab0618100000001304c640100000021113affc10000001a742f33010000001a742f330100000013d72366410000000d3a179981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,9],⟨[0],[1]⟩⟩,[(32026,.vote 6 7),(20915,.nested 6 7),(47059,.late 1 8)],0x10000002ca1634ac10000002995fb39a10000002726f8bcc10000002726f8bcc10000002199ce12a100000027f49d6401000000230fcb5841000000230fcb58410000001d37d46d010000001c0ca36881000000175fdd81c10000001187e6968100000005d7f8c0010000001187df43810000000e9be4b8410000000e9be4b8410000000bafea2d0100000008c3efa1c100000005d7f51681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,11],⟨[0],[1]⟩⟩,[(31927,.vote 6 7),(20946,.nested 6 7),(47128,.late 1 8)],0x10000002c79ffac8100000029a5943b810000002735a7e4810000002703b7780100000021a66779c10000002780908741000000231cf2a78100000021f1501c810000001d42c99a010000001c17270f010000001768a08c81000000118e777f0100000005da2564010000000ea16fc9810000000bb4596e0100000008c743128100000005da2cb701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,13],⟨[0],[1]⟩⟩,[(31818,.vote 6 7),(20979,.nested 6 7),(47203,.late 1 8)],0x10000002c8c2165c100000029848a42e100000027139fbc010000002745a44cc100000021b4205aa10000002790ab25e100000021ff2733c1000000232b4298410000001d4eb7cd010000001c229c688100000017722d01c10000001195a2368100000005dc8ca0010000000ea75668410000000bb911ed0100000008cacd71c100000005dc88f681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,15],⟨[0],[1]⟩⟩,[(32021,.vote 6 7),(20917,.nested 6 7),(47063,.late 1 8)],0x10000002c44e577510000002965021f6100000026f5f2140100000026f5f21401000000219a8702610000002727d0cd4100000021e555184100000021e55518410000001d38758f010000001c0d3d378100000017605dae41000000118845cd8100000005d8160c010000000bb0336b0100000008c426904100000005d819b581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,23],⟨[0],[1]⟩⟩,[(34296,.vote 6 7),(20217,.nested 6 7),(45487,.late 1 8)],0x10000002a8112a83100000027d1ed84210000002577bac9c10000002577bac9c1000000207a6fc9e10000002547874f81000000203222928100000020322292810000001b1cbdd5810000001c3df2b3010000001697f3874100000010f1f45b8100000005a5f604010000000b4c10a70100000008790c7d4100000005a6085381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,31],⟨[0],[1]⟩⟩,[(36362,.vote 6 7),(19581,.nested 6 7),(44057,.late 1 8)],0x1000000290800a8810000002662c9c821000000241b858d81000000241b858d810000001f2f0a7281000000241b858d810000001f2f0a72810000001f2f0a72810000001a428f57810000001a428f578100000015e2221e41000000106999218100000005788728010000000834d03a4100000005788ad181000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,31,63,63],⟨[0],[1]⟩⟩,[(67753,.vote 2 3),(5863,.vote 6 7),(8795,.nested 2 3),(8795,.late 1 7),(8795,.late 1 8)],0x10000000eddd7f5a10000000deeea57810000000d44f324010000000acfe1e181000000095671200100000010d518f7a10000000e4093a5010000000bcb82628100000009d441608100000007dd005e8100000007dd005e8100000005e5bf5c8100000001f741020100000001f7410201000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,31,63,127],⟨[0],[1]⟩⟩,[(34375,.vote 1 2),(43242,.vote 2 3),(3020,.successor 0),(2416,.nested 2 3),(1208,.successor 3),(15739,.late 1 8)],0x10000001082798a010000000ee2bd05e10000000d430118010000000ba344df010000000a0388a6010000000e9c9da8010000000ab056ee010000000a0388a6010000000863cc6d010000000863cc6d0100000006c41034010000000546e3a301000000038497c201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,9],⟨[0],[1]⟩⟩,[(10160,.height 4),(19726,.vote 2 3),(6995,.successor 0),(15930,.gap 1 3),(12744,.nested 2 3),(14337,.successor 3),(20108,.late 1 5)],0x100000011a13885810000000bae635e810000000ae6366f010000000bde82e30100000005575e63010000001005ef370100000008e6e0558100000008e6e05581000000038f94420100000008e6ce0601000000038f859c01000000038f859c01000000000000000,0x220,5⟩,
  ⟨⟨[0,0,1,1,11],⟨[0],[1]⟩⟩,[(37867,.vote 2 3),(19118,.nested 2 3),(9559,.successor 3),(33456,.late 1 5)],0x1000000155d9e2b0100000012d29cbe8100000012b1eb50010000000aaecb6c01000000080318910100000011ce08b0810000000d5a876ec10000000803189101000000055765b60100000005576d0901000000000000000,0x480,5⟩,
  ⟨⟨[0,0,1,1,13],⟨[0],[1]⟩⟩,[(12828,.height 0),(955,.height 4),(40818,.vote 2 3),(9708,.both 1 2),(9825,.nested 2 3),(4913,.successor 3),(17666,.late 1 5),(3287,.slope 1 2)],0x10000000c1aab24a100000009313b80c100000007a90c25010000000a36b4d94100000004989fd20100000008fd271cc100000004988e110100000007a8fbcde1000000031060c801000000031068a981000000000000000,0x840,5⟩,
  ⟨⟨[0,0,1,1,15],⟨[0],[1]⟩⟩,[(10432,.vote 1 2),(54603,.vote 2 3),(4718,.successor 0),(3774,.nested 2 3),(1887,.successor 3),(24587,.late 1 5)],0x100000010f85ed0410000000f38b493610000000caf3b81010000000a25cf1001000000079c5b4c010000000d36ec714100000008aa4b4d01000000079c5b4c010000000512e78801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,2,1,1],⟨[0],[]⟩⟩,[(7857,.height 5),(35472,.vote 0 1),(27389,.vote 3 4),(18439,.vote 4 5),(219,.successor 1),(2012,.both 2 3),(3953,.both 3 4),(4658,.nested 4 5)],0x100000005eafb9ce10000000548240b3100000004eaadb051000000046f1287210000000397f68661000000037a01001100000002fe9b1d2100000001e9b1fea100000002f21910f100000002856333f100000001ec0d0b91000000017f560c61000000017f4c0f6100000000b70c5a01000000030eca34e1000000026a02755100000001ee674c210000000172d178610000000134fc3c21000000007b994aa1000000019bfe55010000000135033ac100000000b9681191000000007b9ee321000000007b96e581000000000000000,0x7103a1c10003c04000,8⟩,
  ⟨⟨[0,0,1,2,1,2],⟨[0],[]⟩⟩,[(3714,.height 2),(3714,.height 3),(6919,.height 5),(49326,.vote 0 1),(24349,.vote 3 4),(8520,.vote 4 5),(3459,.both 4 5)],0x10000000882f52d710000000882f52d71000000070e54b041000000062b44396100000004fb0dce610000000556c695410000000426902a41000000027d88a2a100000004d032b37100000003bc58885100000002d948ef2100000002134f129100000002134f129100000000d487c2e10000000530d621f10000000426798631000000027d7685c100000002d92f4ca100000002133cc31100000000d4791ce100000002134abe0100000000d4844c0100000000d4844c01000000000000000,0x287438b03080,8⟩,
  ⟨⟨[0,0,1,2,1,3],⟨[0],[]⟩⟩,[(8668,.height 5),(47828,.vote 0 1),(21387,.vote 3 4),(8705,.vote 4 5),(4625,.both 3 4),(6304,.both 4 5),(2483,.slope 2 3)],0x100000004d84fe541000000042e504ad100000003e051914100000004406467e1000000038f701ce1000000038e12423100000002f799730100000001d199e3a1000000022cb96731000000017bbfd90100000001e5af5e31000000017bbfd901000000017bd34d8100000000a1c82c0100000001aa14f74100000001aa1798e10000000163250501000000008e098ba10000000046fa78a1000000008e0481a1000000008e141201000000000000000,0x60e87840ea1c00ed002,9⟩,
  ⟨⟨[0,0,1,2,1,5],⟨[0],[]⟩⟩,[(6489,.height 5),(38474,.vote 0 1),(1820,.vote 2 3),(31805,.vote 3 4),(17445,.vote 4 5),(1351,.both 3 4),(2517,.both 4 5),(99,.slope 1 2)],0x1000000055f84b111000000051cb6f73100000004a4f30271000000048c7573e100000003c28e72c1000000030d2ea5d10000000285262b91000000022eb7b1c1000000023f4d92c1000000022403b08100000001bd4c51d1000000019110b16100000001548c2c1100000000eddd8c21000000014bee097100000000f8f5ce610000000052fc9981000000007c7689b10000000052fc9b61000000000000000,0xe0c902741c100474c03800069800002,8⟩,
  ⟨⟨[0,0,1,2,1,7],⟨[0],[]⟩⟩,[(2397,.height 3),(5406,.height 5),(49611,.vote 0 1),(2060,.vote 2 3),(27855,.vote 3 4),(10437,.vote 4 5),(2233,.both 4 5)],0x100000005b0658be100000005590907a100000004cc74939100000004b7967e2100000003d8579d2100000002e9bb99a10000000253c2f6f10000000207117de100000002eb8e5571000000025bcb89c10000000234ccc7f1000000019a22f941000000011509545100000000bef3aca1000000019b7c974100000000892a24a10000000089284e01000000000000000,0x101c87880d48381900ed3800002,9⟩,
  ⟨⟨[0,0,1,2,1,10],⟨[0],[]⟩⟩,[(2925,.height 4),(5721,.height 5),(45392,.vote 0 1),(32109,.vote 3 4),(10538,.vote 4 5),(130,.successor 1),(259,.successor 3),(2925,.slope 2 3)],0x100000005fe911f01000000061a6796010000000503747401000000050e9ce60100000004672f920100000005f368ad0100000004afc51d01000000031872360100000001eb10e4010000000143a390010000000197618d010000000143a390010000000257e28e81000000013889c4010000000249cb610100000001a26cb30100000000a75eae0100000000a75eae01000000000000000,0x10830802000,6⟩,
  ⟨⟨[0,0,1,2,1,11],⟨[0],[]⟩⟩,[(2625,.height 4),(5249,.height 5),(43250,.vote 0 1),(33916,.vote 3 4),(12336,.vote 4 5),(4,.both 2 3),(2620,.slope 2 3)],0x10000000593679ba100000005ac3c06c100000004b220b5a100000004b1860b41000000041b540c810000000592ad0f6100000004665590a100000002eee7720100000001c32f5ac1000000012d0287c100000001777d3341000000012c65478100000002332451a1000000012c59a60100000001777571a10000000096342601000000009629ce81000000000000000,0x8220c080000,6⟩,
  ⟨⟨[0,0,1,2,1,15],⟨[0],[]⟩⟩,[(3789,.height 4),(3789,.height 5),(46753,.vote 0 1),(852,.vote 2 3),(35003,.vote 3 4),(9813,.vote 4 5)],0x100000005ca61bf0100000005ca61bf0100000004f192d1010000000514d99401000000043c0aa60100000003cfa32f0100000002f6d44101000000028a6cca010000000236658f0100000001d62e360100000001b19ddc010000000145366501000000014536650100000000d8ceee0100000000d8ceee01000000000000000,0x8310604882048002,6⟩,
  ⟨⟨[0,0,1,2,1,17],⟨[0],[]⟩⟩,[(34676,.height 5),(12520,.vote 3 4),(316,.successor 0),(631,.successor 1),(17812,.gap 2 4),(17180,.both 3 4),(16865,.successor 4)],0x10000001b19552d810000001532afb08100000015cef88a2100000011ea5105810000000def29b3810000000d3c47b5010000000d333b46c100000005f8c5ac8100000015e56feb4100000011ea56f4410000000d4534dd0100000009f3efaae100000009f3f49c8100000003fb2752010000000d454ad60100000009f401fa6100000005f8c053c100000003fb32038100000003fb35f801000000000000000,0x20,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,2,1,19],⟨[0],[]⟩⟩,[(34914,.height 5),(13333,.vote 3 4),(18076,.gap 2 4),(16838,.both 3 4),(16838,.successor 4)],0x10000001b491a25c1000000158c5190410000001638a8009100000011e7848d410000000e240a29410000000d77b536810000000d77b23b61000000060f73c5c1000000176ce597a1000000122e6442a10000000ddd40cf510000000a19c370310000000a19cae401000000040a5128010000000a19c37031000000040a4b31c1000000040a512801000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,2,1,21],⟨[0],[]⟩⟩,[(8981,.height 0),(25099,.height 5),(29604,.vote 2 4),(11216,.vote 3 4),(615,.successor 1),(16733,.both 3 4),(7751,.successor 4)],0x100000014adfdde21000000136315a3d1000000107aa330310000001172ced4610000000d922d0f610000000ba1d3ecb100000009b185ca4100000005d0ed2b2100000010cd85e2f10000000cecdb93b10000000cecdd18c100000009b1a4746100000005d0fda40100000003e0a9180100000005d0fcba9100000003e0a74521000000000000000,0x90800,5⟩,
  ⟨⟨[0,0,1,2,1,23],⟨[0],[]⟩⟩,[(26901,.height 5),(16187,.vote 2 3),(23781,.vote 3 4),(7517,.nested 0 1),(17505,.both 3 4),(8109,.successor 4)],0x100000015ea2a99a100000018541f5fd100000014908eca9100000010eef4d0e10000000eb37038e10000000a80370db100000008668bdf01000000064ce88da10000001134968c110000000fcf5ed9710000000cbbb7fc310000000a80309701000000064cee28010000000433497001000000043343d5a1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,2,1,27],⟨[0],[]⟩⟩,[(33788,.height 5),(3031,.vote 2 3),(7620,.vote 2 4),(21775,.vote 3 4),(22525,.gap 2 4),(11263,.successor 4)],0x1000000192ca78b010000001897ce130100000015e8016a010000000f1ad0c9010000000c96576f010000001423ad8401000000119f3b7d01000000078d64bb0100000014239038010000001175bcee010000000a11c81c01000000078d5615010000000c963a23010000000508e40e010000000508e40e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,1,31],⟨[0],[]⟩⟩,[(25151,.height 5),(16465,.vote 2 3),(58384,.vote 3 4)],0x10000001584193e01000000167c9b680100000013a00e728100000010dd748e010000000e0de121010000000e0de121010000000b3e4db401000000086eba47010000000fe4f264010000000e00e798810000000b3e4db401000000086eba4701000000086eba4701000000059f26da01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,2],⟨[0],[1]⟩⟩,[(3507,.height 0),(59496,.vote 0 1),(4134,.vote 1 2),(6753,.vote 3 4),(8034,.nested 3 4),(13055,.late 1 5),(5021,.slope 2 3)],0x10000000499fbb881000000044d5bfba1000000035df0bd01000000040a54d181000000035df0bd0100000003bdade04100000002ce428301000000011f4dce01000000011f54e3c1000000008fae3a01000000011f55210100000001aef49661000000011f4dce01000000000000000,0x1c506,6⟩,
  ⟨⟨[0,0,1,2,3],⟨[0],[1]⟩⟩,[(62439,.vote 0 1),(2594,.vote 1 2),(13702,.vote 3 4),(5749,.both 3 4),(12431,.late 1 5),(3086,.slope 2 3)],0x1000000056291af41000000038c2100f10000000417180a6100000004d0cac54100000003dd9baa6100000003252df77100000002d8e292210000000196869421000000005843f82100000000b08e822100000000b0951401000000000000000,0x31406,6⟩,
  ⟨⟨[0,0,1,2,5,1],⟨[0],[]⟩⟩,[(6819,.height 5),(42785,.vote 0 1),(19037,.vote 3 4),(27612,.vote 4 5),(52,.successor 1),(52,.successor 2),(1402,.both 3 4),(2243,.nested 4 5)],0x1000000058da8c7c1000000051de8b9e100000004b7852da100000004e109a701000000040aed07c10000000394cd45a1000000030b59e4e1000000025ecfb4c100000001d5cf572100000001ac20fc810000000105d7400100000001764bc7c1000000012313cda1000000014c98470100000000f96747c1000000007cbfc4e100000000532134c1000000007cc54321000000005324de41000000000000000,0x773e00ea00000f68000000002,11⟩,
  ⟨⟨[0,0,1,2,5,2],⟨[0],[1]⟩⟩,[(5269,.height 3),(60248,.vote 0 1),(14818,.vote 3 4),(6863,.vote 4 5),(2265,.nested 0 1),(5269,.late 1 5),(5269,.late 1 6)],0x10000000981198901000000095e146561000000083e76520100000008539aeb010000000710f7b40100000005e37ed3c100000004b5fa780100000003887bda01000000039da0730100000002f1bc8b01000000012d7e9e0100000004b605f381000000041f3b290100000003887bda01000000025b02f9c100000001c43ded01000000012d7e9e01000000012d7e9e01000000000000000,0xc2000,5⟩,
  ⟨⟨[0,0,1,2,5,3],⟨[0],[1]⟩⟩,[(61867,.vote 0 1),(13886,.vote 3 4),(5477,.vote 4 5),(171,.successor 2),(4650,.both 4 5),(4821,.late 1 4),(9129,.late 1 6)],0x1000000091531b1e100000006b7474421000000078af7a301000000080150a2410000000677183941000000046f7ba161000000044f6694c1000000033b8a76c100000003b1ee2c3100000002b1a22c510000000113d8d24100000003c580c321000000033b8dc281000000019dc887210000000113d8d2410000000113dc1e01000000000000000,0x44000,5⟩,
  ⟨⟨[0,0,1,2,5,5],⟨[0],[1]⟩⟩,[(46996,.vote 0 1),(31044,.vote 1 2),(3216,.vote 3 4),(10239,.vote 4 5),(77,.both 1 2),(1127,.both 3 4),(1803,.nested 4 5),(5499,.late 1 6)],0x1000000042ee1c491000000036293a8a100000003913c449100000003f27bcaf10000000347c87a91000000027c1d52610000000255ec241100000001ec2fc5e1000000018088f5f1000000015df0fec100000000d37ca0010000000114dd058100000000cfa73b2100000000453685e10000000067d4b6d100000000453a2f61000000000000000,0x10040202,8⟩,
  ⟨⟨[0,0,1,2,5,7],⟨[0],[1]⟩⟩,[(55412,.vote 0 1),(18139,.vote 3 4),(10748,.vote 4 5),(2454,.both 3 4),(4571,.both 4 5),(8676,.late 1 6)],0x1000000061a5d6b8100000004ce97b66100000005274d8f6100000005b6aa9ea100000004be71b2a10000000359305021000000032c8997a10000000292e8c76100000002a6f314b100000001fa114c8100000000fe1d3fe100000001c419f3010000000096ae47a10000000096bd63c1000000000000000,0x80840120006,6⟩,
  ⟨⟨[0,0,1,2,5,10],⟨[0],[1]⟩⟩,[(3793,.height 0),(65547,.vote 0 1),(16542,.vote 3 4),(7060,.late 1 5),(7060,.late 1 6)],0x100000008added40100000007e3de15810000000719e4dc0100000007e3e1d801000000064fe7e001000000064fe4de01000000054296900100000003f1f0ec010000000327f3f001000000025df6f4010000000193f9f8010000000327f26f01000000025df6f4010000000193f9f801000000000000000,0x404002,5⟩,
  ⟨⟨[0,0,1,2,5,11],⟨[0],[1]⟩⟩,[(68557,.vote 0 1),(16467,.vote 3 4),(7166,.late 1 5),(7595,.late 1 6),(214,.slope 4 5)],0x100000008f414760100000007d875b601000000074dc3ab010000000820efba01000000067a9eef01000000062eb851a1000000056b4ced0100000004107b8681000000034cb03c010000000279842d0100000001a6581e0100000002796e340100000001a6497801000000000000000,0x8080,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,2,5,15],⟨[0],[1]⟩⟩,[(77795,.vote 0 1),(4981,.vote 3 4),(1457,.late 1 5),(12486,.late 1 6),(3280,.slope 4 5)],0x10000000704685f01000000060a5d6dc100000005757eca0100000005757eca0100000003e6953501000000049f2c446100000003e69535010000000257aba001000000041d8b08010000000316284601000000020ec58401000000010f0da601000000000000000,0xc000002,5⟩,
  ⟨⟨[0,0,1,2,5,21],⟨[0],[1]⟩⟩,[(7440,.height 0),(42930,.vote 0 1),(15452,.vote 3 4),(338,.successor 1),(3291,.successor 2),(9198,.both 3 4),(5907,.successor 4),(15443,.late 1 6)],0x10000000aa84d99c1000000099788c0e10000000886a67d21000000099798b3410000000775e9e041000000055431b841000000044356b66100000003328aacc1000000071ad98481000000055423b8710000000221a7800100000003327ba3610000000221a846c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,5,23],⟨[0],[1]⟩⟩,[(35526,.vote 0 1),(15692,.vote 3 4),(10345,.nested 0 1),(3702,.successor 2),(10345,.both 3 4),(6643,.successor 4),(17748,.late 1 6)],0x100000009edb981a10000000d096df29100000009edbc1ff100000008afef3be100000008aff68ee10000000733db365100000004f6d9175100000003b91cefa10000000634992c7100000006349bcac1000000027b6ee601000000027b7422a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,5,31],⟨[0],[1]⟩⟩,[(4058,.height 0),(76859,.vote 0 1),(3976,.vote 3 4),(15107,.late 1 6)],0x10000000acbeb7a010000000a7696a39100000008e2d3f5010000000954950d01000000076b7d880100000008710f4ae100000006c0dbe4010000000510a4eb0100000006c0dbe4010000000510a4eb0100000003606df201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,7,1],⟨[0],[]⟩⟩,[(10467,.height 5),(54509,.vote 0 1),(6689,.vote 3 4),(18010,.vote 4 5),(142,.successor 2),(3873,.both 3 4),(6310,.nested 4 5)],0x100000007d58ed5a100000006aa1d1c7100000006810b31f100000006d77e88c100000005933fece10000000442e602d100000003b7701b5100000002c99b16a10000000252b6128100000000eddd8e01000000041e189da1000000034083c0f10000000396f717c100000002c9a742e10000000164c6385100000000eddffaa100000000ede74da1000000000000000,0x1101000,5⟩,
  ⟨⟨[0,0,1,2,7,2],⟨[0],[1]⟩⟩,[(7525,.height 3),(47719,.vote 0 1),(4238,.vote 3 4),(7407,.vote 4 5),(13545,.nested 0 1),(6020,.nested 4 5),(13545,.late 1 6)],0x100000009d1b641010000001085d365010000000b20482801000000084780c601000000091ecb85010000000b6187732100000006ba55f801000000050bc07a01000000043475bb0100000001ae957e010000000aa2c82c0100000005e30b390100000004ea55ca010000000655c6f9210000000285e03d0100000001ae957e0100000001ae957e01000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,2,7,3],⟨[0],[1]⟩⟩,[(40629,.vote 0 1),(3352,.vote 3 4),(8505,.vote 4 5),(11180,.nested 0 1),(6674,.wait 3 4 3),(11180,.nested 4 5),(18480,.late 1 6)],0x1000000096c8c18810000000e4937ed210000000ab580324100000007e796902100000008b878d6e1000000098c52ea010000000686ec590100000004e52f6e010000000414465f6100000001a1b5980100000005b620828100000004a432dae10000000272a65d0100000001a1c43e0100000001a1b5e781000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,2,7,5],⟨[0],[1]⟩⟩,[(54959,.vote 0 1),(12733,.vote 3 4),(10085,.vote 4 5),(391,.nested 0 1),(4140,.both 3 4),(6624,.nested 4 5),(11068,.late 1 6)],0x1000000073150518100000005bd9eab410000000613bc1741000000073a07210100000005f5c6ae8100000003c10e31c1000000038901cfc100000002fae13781000000027bbd736100000000fe49a80100000003c005550100000002fae9b68100000000fe4de78100000000fe4de781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,2,7,7],⟨[0],[1]⟩⟩,[(54758,.vote 0 1),(5312,.vote 3 4),(9928,.vote 4 5),(3771,.nested 0 1),(4974,.both 3 4),(7959,.nested 4 5),(13298,.late 1 6)],0x100000007e766320100000008bdf5c4e1000000074d2da5610000000732703f8100000006db9ab781000000056ecee061000000043f576aa1000000039493a34100000002fbcacdf100000001318002010000000394afe1410000000131939f41000000013188a2c1000000000000000,0x4100,5⟩,
  ⟨⟨[0,0,1,2,7,10],⟨[0],[1]⟩⟩,[(61905,.vote 0 1),(12698,.nested 0 1),(12698,.late 1 5),(12698,.late 1 6)],0x10000000bd3706a01000000116de67b610000000c4c8964010000000975f388010000000975f388010000000dfbc251710000000975f38801000000071876a6010000000441e0ca0100000002d695dc0100000007b3084b810000000441e0ca0100000002d695dc01000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,2,7,11],⟨[0],[1]⟩⟩,[(60169,.vote 0 1),(13277,.nested 0 1),(13277,.late 1 5),(13277,.late 1 6)],0x10000000c5d7bc501000000124b8a24010000000cdc1a520100000009e463040100000009e46304010000000ef993e7c100000009e4630401000000076b4a4301000000047392f50100000002f7b74e01000000047392f50100000002f7b74e01000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,2,7,15],⟨[0],[1]⟩⟩,[(62272,.vote 0 1),(12084,.nested 0 1),(10608,.late 1 5),(13560,.late 1 6),(1476,.slope 4 5)],0x10000000b0046cc010000001082549e410000000b8dee780100000008ba757c0100000008ba757c010000000daac88501000000090a82a60100000006570eee01000000040d2d940100000002b373b80100000002b373b801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,7,23],⟨[0],[1]⟩⟩,[(43081,.vote 0 1),(13081,.vote 3 4),(6152,.nested 0 1),(2278,.successor 2),(10708,.wait 3 4 3),(4557,.successor 4),(20143,.late 1 6)],0x10000000bec6894810000000c36e978c10000000ae7b1fb010000000998a85f810000000998ab610100000006fa725a6100000005ab485201000000045c33120100000007a088d2c1000000037bd68c01000000029e308301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,2,7,31],⟨[0],[1]⟩⟩,[(87591,.vote 0 1),(12409,.late 1 6)],0x10000000852256201000000077b8f791100000006ef1f270100000006ef1f2701000000058c18ec0100000006306102a1000000058c18ec01000000042912b101000000042912b10100000002c60c7601000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,2,10],⟨[0],[1]⟩⟩,[(7206,.height 0),(45964,.vote 0 1),(3827,.successor 1),(13059,.both 2 3),(6694,.successor 3),(23251,.late 1 5)],0x10000000cd14b0e510000000e0d164f610000000ad2b44101000000068cf48f7100000004fbdd23e10000000b4bbe9911000000088af4499100000003b3662e0100000004b341905100000003222a0ce1000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,2,11],⟨[0],[1]⟩⟩,[(43152,.vote 0 1),(280,.vote 2 3),(5448,.successor 1),(15224,.both 2 3),(9776,.successor 3),(26120,.late 1 5)],0x10000000e9cc17c810000000df750de810000000c3d3bf801000000074e648981000000057ac1eb010000000af79bdb410000000921f42fc100000003a736100100000003a726e301000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,2,15],⟨[0],[1]⟩⟩,[(6807,.height 0),(67852,.vote 0 1),(25341,.late 1 5)],0x10000000e290f23010000000e2907a9d10000000b540c1c010000000b540c1c01000000087f0915010000000b5405b421000000087f09150100000005aa060e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,1,1],⟨[0],[]⟩⟩,[(8611,.height 5),(18411,.vote 2 3),(34392,.vote 3 4),(32233,.vote 4 5),(48,.successor 1),(1316,.both 2 3),(2144,.nested 3 4),(2845,.nested 4 5)],0x1000000080260ef0100000007d87148c1000000070cac040100000005c600f70100000004d041698100000003d72fb90100000002e4ad098100000002f3de7f6100000002cb8df8610000000213f1314100000001eb9b590100000001eb9b59010000000149eee4010000000235aded0100000001e4f0740100000001433cd90100000000f274bd8100000000ca0edb010000000050cf4181000000011ad887c100000000f282af81000000007936b5410000000050d63a810000000050d63a81000000000000000,0x1c0f51e9200002000,8⟩,
  ⟨⟨[0,0,1,3,1,2],⟨[0],[]⟩⟩,[(8406,.height 5),(49054,.vote 0 1),(21758,.vote 3 4),(8680,.vote 4 5),(3856,.nested 3 4),(5836,.both 4 5),(2410,.slope 2 3)],0x100000005023ff32100000004cb16db2100000003f62c0521000000046783818100000003a062f1810000000305ae382100000001e10b0a81000000024a090aa10000000182e0c261000000020515aca10000000182e0c2610000000182e0c26100000000ab99df81000000021caf5d21000000019d9176e1000000019d9553010000000158ad89610000000089d74b810000000044f35e010000000089e6bc010000000089e6bc01000000000000000,0x1e687a3880f3b61830c0,8⟩,
  ⟨⟨[0,0,1,3,1,3],⟨[0],[]⟩⟩,[(6333,.height 5),(45934,.vote 0 1),(25821,.vote 3 4),(16418,.vote 4 5),(1751,.nested 3 4),(2650,.both 4 5),(1094,.slope 2 3)],0x100000004751724010000000450e5a34100000003b360afc100000003f7e45c0100000003557a99c100000002b628f4c100000001fa5cc8c10000000206150f110000000163a9a6f100000001de4acf61000000015b2c1941000000015b16204100000000dde3584100000000bbcfbe1100000000bbd09101000000009c7b5b51000000003e961841000000001f57ae81000000003ea46081000000003e996401000000000000000,0x39a0f478803ef75c87006680700,9⟩,
  ⟨⟨[0,0,1,3,1,5,1],⟨[0],[]⟩⟩,[(14689,.height 6),(27391,.vote 3 4),(14571,.vote 4 5),(21353,.vote 5 6),(293,.successor 2),(3800,.nested 3 4),(7965,.both 4 5),(9938,.nested 5 6)],0x10000000dcdcf04610000000cd7055e410000000bae28be510000000cbddecb410000000a9e3cb6a1000000076edc3231000000065ef88d61000000085146af1100000006b9959c4100000006b9856321000000054f1faf21000000043f5bba11000000032f80782100000006b98a9661000000054f1e5b5100000002a7985561000000038a13910100000002a7908181000000010fdaba01000000087e89626100000006e6d0795100000007f6868641000000065ed1cea100000003b75ea731000000032f685f610000000499d28d71000000038a056e410000000389fc003100000002a77cde210000000197b8e911000000010fcb0421000000043f3ff7d1000000032f70c241000000010fd257210000000197b21e01000000010fcc1401000000000000000,0x1c1931060000000,6⟩,
  ⟨⟨[0,0,1,3,1,5,2],⟨[0],[]⟩⟩,[(4367,.height 4),(4594,.height 6),(39629,.vote 0 1),(25606,.vote 3 4),(13222,.vote 4 5),(8213,.vote 5 6),(86,.successor 2),(1941,.nested 3 4),(2340,.both 5 6)],0x10000000702cbb98100000006ebf3308100000005f6ff22010000000677fa3fc1000000056c2dbb0100000003cbb72e010000000340e5ec8100000004324e24c1000000036f3150c10000000363b721c100000002b6199341000000022b43ff8100000001a072e381000000037c7dfa8100000002b619f101000000015b0a972100000001dc0aa681000000015b0f2b01000000008ad0f6810000000435de6001000000038652ccc10000000340e9e10100000001e5dbcf4100000001a073090100000001cebe6d41000000015b0f2b0100000000d0399741000000008ad0f68100000001a076fd81000000008ad11c01000000008ad4c581000000000000000,0x1e07001a2c52288601804000006002240000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,3],⟨[0],[]⟩⟩,[(2990,.height 4),(3699,.height 6),(42235,.vote 0 1),(27006,.vote 3 4),(12668,.vote 4 5),(7673,.vote 5 6),(1444,.nested 3 4),(240,.both 4 5),(2045,.both 5 6)],0x1000000053a7d60110000000524d2e41100000004749551a100000004f00e85e100000004255861e100000002d791aa81000000027eb88fa1000000032573a461000000029469bc2100000002926324c1000000021053ffb100000001a1d67161000000013f612b6100000002966f815100000002042ba9e100000001020f7de10000000160d1fb5100000001022864e100000000673e492100000002a3fd089100000002885f3d61000000016e37aa910000000148fdb441000000015eaee0c1000000010e3848e1000000009fbaba910000000070e499210000000135b1720100000000673482010000000067486e01000000000000000,0x80f98fc0f201c530c12103000f800e3180000000403e0401cc61c22101801000000000004000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,3,1,5,5],⟨[0],[]⟩⟩,[(6638,.height 6),(12357,.vote 2 3),(34214,.vote 3 4),(22416,.vote 4 5),(18968,.vote 5 6),(957,.nested 3 4),(2006,.both 4 5),(2444,.nested 5 6)],0x100000007c077f391000000079f7e09e100000006eca4158100000006395cb2c1000000055aaf564100000003e0c16ea1000000039d549d4100000003a50ca6e10000000382d30e21000000031400430100000002f1c6aa4100000002933fe0e100000002246d15c1000000028ab87fe1000000022cb167410000000178e78781000000019b1b87c10000000178e1ef0100000000effb8c01000000020170bcc1000000019ac1264100000000cd61f94100000000e42ed76100000000ab237b11000000004475fdc10000000111d3c4a100000000cd5f2d01000000004475fdc10000000066acca410000000044733181000000000000000,0xfb38f0007e749de292406c4201810080110000002200000004080000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,5,7],⟨[0],[]⟩⟩,[(4246,.height 6),(37169,.vote 0 1),(2381,.vote 2 3),(26348,.vote 3 4),(15815,.vote 4 5),(9676,.vote 5 6),(719,.nested 3 4),(1508,.both 4 5),(2139,.both 5 6)],0x1000000046c71f5f10000000475021dd10000000403d7d05100000003bff0a7e1000000033af9e4210000000248e3c981000000021f0e68e100000002738b46b100000002268b7b5100000002132a36a100000001c47cde410000000178bb2501000000013690362100000001ce3297410000000162f4b2b100000000e24f91710000000133baedc100000000e23ba57100000000818f3be10000000134bcf4a1000000009a60b541000000008096c891000000003371be61000000009a67b98100000000337d388100000000336d4881000000000000000,0x7a381c0c0300755337490920d8080f8e003d9d32a79e0007000000007d38180407674877c692a484839c04078c00e8c900003000001e30007632ec60b000cc000c00006000003000000002,9⟩,
  ⟨⟨[0,0,1,3,1,5,11],⟨[0],[]⟩⟩,[(3557,.height 6),(34907,.vote 0 1),(2358,.vote 2 3),(27782,.vote 3 4),(18304,.vote 4 5),(11046,.vote 5 6),(131,.both 2 3),(669,.both 4 5),(1246,.both 5 6)],0x100000003fb6aaa01000000041a60c57100000003b691b5e1000000034e4c251100000002e71ed9010000000270ec8a710000000217aa2b2100000001f8d571a100000001bb90bb6100000001a5ef7cb1000000016864410100000001954a41b1000000013c061161000000017b6836310000000128c3e41100000000dbaa3d0100000001001ff0d100000000c207aa4100000000897a0ec1000000008fc156d1000000007b3bfee1000000003d991cd1000000002911f3e10000000029181721000000000000000,0x77fe08a2881c0032a667c238245800f694401c3a6549de003e9027d19781c01000003b5ffc6d3440c074c99b5ffc42995ff8498246f001e909b18300ed3ffe3818bffe12007f80ed3ff8e90862ff8080200e006000,22⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,3,1,5,15,1],⟨[0],[]⟩⟩,[(13878,.height 7),(24041,.vote 3 4),(14331,.vote 4 5),(7169,.vote 5 6),(18067,.vote 6 7),(472,.nested 3 4),(4543,.both 4 5),(8025,.both 5 6),(9472,.nested 6 7)],0x1000000103ef303610000000f9d97bb010000000e6137dd310000000f346835810000000d3c3f53d10000000aa5c190d100000009d8d7ba410000000925fe2fd10000000829e87ed100000007e0b74c5100000006e4a19b51000000070c0dd87100000005e8885841000000085ea4470100000006e4880ed100000004ec67d7c100000004ec72975100000003f05ce65100000002f44604a100000004ec73e671000000027643ecc100000002763496f100000000fc1d04010000000a5644eb6100000008f69847310000000a56b2c95100000008dc9869a100000006373efed100000005e863aa4100000004b77b9dd10000000439746ed100000003f0433c5100000003723c0d510000000399a84a7100000002f4314c4100000004ec42b67100000003f035004100000002761f4dc100000001f81b8b51000000017a145c5100000000fc0bfca100000002f43fb46100000000fc19530100000000fc0d0e61000000000000000,0x3550000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,5,15,2],⟨[0],[]⟩⟩,[(10636,.height 7),(30908,.vote 3 4),(18718,.vote 4 5),(10089,.vote 5 6),(13145,.vote 6 7),(216,.successor 3),(3158,.both 4 5),(5883,.both 5 6),(7246,.nested 6 7)],0x10000000c18265b010000000c7285e8410000000b1b37c5a10000000babbd4c310000000a9bcbac0100000008395330e10000000793e101a100000005eacb74c1000000064ad6dbc10000000527dbfd91000000054de58a11000000057026bc21000000048bf0796100000005fce1fb21000000054de9e4c100000003c9f592c10000000355f0e3f10000000307f6bb710000000245fbcce100000003c9d344c100000001e4e8998100000001e4f393b100000000c1fa340100000007e6a8b04100000006f057a7a100000006d1e8a80100000004d06d46e1000000048bf831a10000000342ee0bc100000002a6f9d41100000002c93b0621000000024601dd610000000307faded100000001e50410c1000000012305397100000000c20764e10000000245e2030100000000c1f313a100000000c1fbdbc1000000000000000,0x1a2a00000400000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,5,15,3],⟨[0],[]⟩⟩,[(10243,.height 7),(30203,.vote 3 4),(18920,.vote 4 5),(10619,.vote 5 6),(13398,.vote 6 7),(348,.nested 3 4),(3353,.both 4 5),(5923,.both 5 6),(6992,.nested 6 7)],0x10000000b99a0dda10000000b868c69010000000a9d0b66510000000b3ce526710000000a2cce226100000007dbd587b10000000744952a4100000005c66fee31000000060670353100000005085f93f100000005165d1ef1000000053383bb11000000045c57354100000005c96320f1000000051654e7a100000003a23f0de1000000033e38ac7100000002e830bf71000000022e25d8e100000003a2434b0100000001d11d916100000001d117554100000000ba061201000000069dea0351000000068aafc8610000000496ba36b1000000045c7ce241000000031e57ed31000000028b47dff100000002a86e7c11000000022e44ff4100000002e841100100000001d12fe0e1000000011721927100000000ba19b4e1000000022e2fc3a100000000ba11958100000000ba0c98a1000000000000000,0x1a6a0000020000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,3,1,5,15,5],⟨[0],[]⟩⟩,[(8045,.height 7),(357,.vote 2 3),(33307,.vote 3 4),(21695,.vote 4 5),(13856,.vote 5 6),(10487,.vote 6 7),(2351,.both 4 5),(4379,.both 5 6),(5522,.nested 6 7)],0x100000008a154bf61000000089771850100000007b637cb31000000093d4cb8f1000000081c89b92100000005c159a5d100000005db03b98100000004f9786291000000046916b711000000048c36543100000003fbd4a8b100000003eb1fbd71000000038713080100000004d48913a100000003fbf28df100000002e8f32f1100000002db1a08f1000000024ab85d7100000001c38c0ae100000002d1d806910000000168e4b3d10000000168f9a3f100000000905e0201000000062347adf1000000054ab3af2100000003998bb181000000024abe4c3100000002028ba1b100000001d5f9020100000002db3d2011000000024ad59b610000000180082a11000000012a0002f100000000e1cd587100000000a2d006e100000001b11b9ce1000000009058f441000000009069b461000000000000000,0x32960012028080024a421000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,15,7],⟨[0],[]⟩⟩,[(6786,.height 7),(5103,.vote 2 3),(35038,.vote 3 4),(21778,.vote 4 5),(12900,.vote 5 6),(8061,.vote 6 7),(1983,.both 4 5),(3694,.both 5 6),(4657,.nested 6 7)],0x100000008bdd98f3100000008db696e81000000081d6ecab1000000078883056100000006d7907c6100000004dacd035100000004f06e876100000003ce3e437100000003b86638f10000000350c42401000000035c3b5241000000034e29b2f100000002f9c363a100000003d0647311000000035c55c0a10000000274637bc100000002260f7ee100000001eee83ba1000000017ce71e410000000260fcee41000000013080bfe1000000013089bd710000000079d28601000000047673de610000000309246f6100000001b1da7d41000000018c4bd1a100000001eedf18910000000143d52cc100000000be59eca10000000089421241000000016d5e38a10000000079c7ad210000000079cede61000000000000000,0x200d4cc88004800214a10101148000060000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,15,11],⟨[0],[]⟩⟩,[(5143,.height 7),(9746,.vote 2 3),(35027,.vote 3 4),(23473,.vote 4 5),(11815,.vote 5 6),(6874,.vote 6 7),(1552,.both 4 5),(2892,.both 5 6),(3477,.nested 6 7)],0x100000006c0e6dae100000006b5b3b5810000000625d2bd810000000598c3224100000004f902d981000000040ad68f4100000003b982480100000002bd732341000000027d0c524100000002600e3501000000021fa7640100000002ac4983c1000000023c1adb8100000002cd8d7501000000025d7bf70100000001dcb5abc1000000017fe2fd81000000013f7c2c81000000011e08c90100000001dcbe054100000000ee5e59e100000000ee540f81000000005f544c01000000025ddb3941000000023c311801000000015ea279c1000000011e1df78100000000ee62edc1000000005f603101000000011e108501000000005f5d9581000000005f555a01000000000000000,0x212489136ce400092c94864512410312405000b084100c000000300000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,3,1,5,15,15],⟨[0],[]⟩⟩,[(4311,.height 7),(9298,.vote 0 1),(8304,.vote 2 3),(32366,.vote 3 4),(21528,.vote 4 5),(11189,.vote 5 6),(6365,.vote 6 7),(1301,.both 4 5),(2424,.both 5 6),(2914,.nested 6 7)],0x100000005a938bc91000000059fd55cb100000005273b05c100000004b0fd3a41000000042b14dfa100000003101068b1000000031f442a61000000024c02a691000000021605d99100000001fdba082100000001c7bd3b210000000213ea429100000001df923f21000000025989496100000001fb974f51000000018fa24a210000000141d3ad01000000010bd6e00100000000efcaae01000000018fa0a8f100000000c7d3c6e100000000c7d0c621000000004fefde0100000001df84b26100000000efc2a52100000000c7ca9f21000000004feaf20100000000efc3dc61000000004fecc121000000004fea5a21000000000000000,0x6264dd873230006525224124018189201240124c50100c00000220100000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,1,5,15,17],⟨[0],[]⟩⟩,[(5012,.height 5),(5012,.height 6),(5012,.height 7),(53128,.vote 3 4),(21163,.vote 4 5),(10674,.vote 5 6)],0x10000000e904198010000000e904198010000000ce212a4010000000d7177a0010000000bc348ac010000000985b4bc010000000866eac40100000008371e700100000007a7b9740100000006b8bbd001000000062956d40100000007185478010000000599f1d801000000062956d401000000050a8cdc0100000003bbf69001000000047b27e00100000003bbf6900100000002ccf8ec01000000047b27e00100000002ccf8ec0100000001ae2ef401000000011ec9f8010000000599f1d801000000050a8cdc01000000047b27e00100000003ebc2e401000000047b27e001000000035c5de801000000023d93f00100000001ae2ef401000000011ec9f801000000011ec9f801000000000000000,0x7d3800e28739102a08000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,5,15,19],⟨[0],[]⟩⟩,[(4688,.height 5),(4688,.height 6),(4688,.height 7),(54173,.vote 3 4),(21464,.vote 4 5),(10299,.vote 5 6)],0x10000000d9f3e60010000000d9f3e60010000000c0cde90010000000c92fe80010000000b009eb00100000008e81ef00100000007dbdf100100000008bb69a001000000072909d001000000072909d00100000005c35f500100000006a2e9e001000000053d3f600100000005c35f500100000004b71f7001000000037e2a4001000000048a6a2001000000037e2a4001000000029e9fb0010000000430ff8001000000029e9fb00100000001925fd001000000010c3fe00100000004b71f700100000003aadf90010000000430ff80010000000324bfa00100000001925fd001000000010c3fe001000000010c3fe001000000000000000,0xfa6001c6871c8a8d50300000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,5,15,21],⟨[0],[]⟩⟩,[(4442,.height 5),(4442,.height 6),(4442,.height 7),(2095,.vote 2 3),(53442,.vote 3 4),(20626,.vote 4 5),(10512,.vote 5 6)],0x10000000da34717010000000dc13f35810000000c43fcab810000000bea1450010000000a6cd1c60100000008ef8f3c0100000007724cb20100000007724cb20100000006f336840100000005f50a28010000000575f3fa01000000067420560100000004f6ddcc010000000575f3fa010000000477c79e01000000034f3e880100000003f8b17001000000034f3e8801000000027b6ee60100000003f8b17001000000027b6ee601000000017d428a0100000000fe2c5c0100000003f8b1700100000003799b420100000002fa85140100000001fc58b801000000017d428a0100000000fe2c5c0100000000fe2c5c01000000000000000,0x3e9c003ad0e39150c5030000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,3,1,5,15,23],⟨[0],[]⟩⟩,[(4217,.height 5),(4217,.height 6),(4217,.height 7),(3296,.vote 2 3),(53530,.vote 3 4),(20647,.vote 4 5),(9876,.vote 5 6)],0x10000000d17d4d9010000000d46fb29010000000bdd0878010000000b4f95880100000009e5a2d701000000087bb026010000000711bd750100000007eae8ac010000000699173a010000000670dfd101000000052f248901000000062070ff0100000004b67e4e01000000052f248901000000043dd8130100000003245434010000000415a0aa010000000324543401000000025b3f270100000003c531d801000000025b3f27010000000169f2b10100000000f14c7601000000034c8b9d0100000002d3e562010000000169f2b10100000000f14c760100000000f14c7601000000000000000,0xfb380075a1c722a18a0600000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,5,15,27],⟨[0],[]⟩⟩,[(3520,.height 5),(1145,.height 6),(5895,.height 7),(10187,.vote 2 3),(53587,.vote 3 4),(17391,.vote 4 5),(5900,.vote 5 6),(2375,.slope 6 7)],0x10000000a6ed278010000000a797e6701000000094b5ea701000000081d3ee70100000006ef1f2701000000055c4a27010000000492dfa7010000000625b4a701000000055c4a270100000004ac0cf70100000003a7e3670100000003a7e36701000000029b556701000000042e2a67010000000364bfe70100000001d1eae701000000029b55670100000001d1eae70100000001088067010000000325aa000100000001f78a4001000000012e1fc00100000000c96a80010000000325aa0001000000025c3f800100000000c96a800100000000c96a8001000000000000000,0x3eecd8001d32445c48211060000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,5,15,31],⟨[0],[]⟩⟩,[(3357,.height 5),(2311,.height 6),(4404,.height 7),(10057,.vote 2 3),(53150,.vote 3 4),(18843,.vote 4 5),(6831,.vote 5 6),(1047,.slope 6 7)],0x10000000aab79d0010000000aabe7ad01000000098bbe2501000000086b949d01000000074b6b1501000000062b418d01000000050b180501000000067621080100000005b602e70100000005231adec1000000042af61701000000044af9e401000000032ad05c0100000004209ab90100000003607c9801000000024e753a010000000315a470010000000255864f010000000195682e0100000003005b380100000001e0390301000000012022350100000000c016ce01000000024061b60100000000c025740100000000c016ce01000000000000000,0x7dd93b8001d9488b8ca228830000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,5,15,37],⟨[0],[]⟩⟩,[(4489,.height 6),(6426,.height 7),(258,.vote 2 3),(44597,.vote 3 4),(29252,.vote 4 5),(8859,.vote 5 6),(4182,.both 4 5),(1937,.successor 5)],0x10000000adf5a8a410000000acdc3f281000000099e4765610000000b89d97a810000000a089006c10000000705fc29a10000000705fd1f410000000584b2b5e10000000504444ae10000000504470dc10000000483d8a2c10000000483d5dfe100000004036a37c100000007a6a733e1000000065adc87410000000483ea0ba10000000403735801000000035835740100000002822817010000000382f8324100000001814220c100000002822efe310000000100dcd601000000050460bf41000000040381266100000002822efe310000000201b9ac0100000001814b41010000000100dcd6010000000100e25bc1000000000000000,0xa44062a40c544608000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,15,39],⟨[0],[]⟩⟩,[(812,.height 6),(9701,.height 7),(2997,.vote 2 3),(44930,.vote 3 4),(29127,.vote 4 5),(3028,.vote 5 6),(4028,.both 4 5),(1866,.successor 5),(3512,.slope 6 7)],0x1000000096e5eb881000000095d6def0100000008391ed0c10000000926bd6d0100000007b3a2228100000004cd62f44100000004cd6b8d8100000003c15f680100000002de9910c1000000035a4f9fe10000000262eae4810000000262e324c100000001e734f8810000000602bd8e61000000048fa2b0a100000002dea4b0610000000262ea0b01000000016b85860100000000efcf9a010000000361d7618100000001730ca481000000026a7c5c6100000000f75d320100000003ddb17fc1000000026a8eabe1000000017321c40100000000f76bd80100000000f76cb181000000000000000,0x1900861100108c10000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,15,47],⟨[0],[]⟩⟩,[(1647,.height 6),(7633,.height 7),(9248,.vote 2 3),(39979,.vote 3 4),(30280,.vote 4 5),(3840,.vote 5 6),(3555,.both 4 5),(1647,.successor 5),(2169,.slope 6 7)],0x10000000a457c90d10000000a7585edd100000009737ef14100000008991d2e41000000075189ea6100000004c264485100000004c26362a100000004b51afd11000000045532c77100000003e8028551000000030d9fb01100000002a06f417100000002333cdae10000000609e4c9d100000004c253aa61000000030d94b391000000030d9a550100000002333892010000000158d6cf0100000002fc6e01a10000000147a1e9e10000000221f9c29100000000da6916010000000221e7731100000000da5a700100000000da5eb8e1000000000000000,0x372201844000800000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,3,1,5,15,53],⟨[0],[]⟩⟩,[(2241,.height 6),(9995,.height 7),(8146,.vote 2 3),(59432,.vote 3 4),(6357,.vote 4 5),(9952,.vote 5 6),(3877,.slope 6 7)],0x10000000c1def75810000000c927700810000000b3463dc8100000009d6cd3b810000000878ba178100000006bfb6ec0100000005bc93cf810000000609d6dd01000000055acd4b0100000004abc3b90100000003fcba270100000004abc3b901000000034db095010000000767ea01010000000609d6dd01000000034db09501000000034db09501000000029ea7030100000001ef9d7101000000036b2fda01000000020d1cb601000000020d1cb601000000015e13240100000002bc264801000000020d1cb601000000015e132401000000000000000,0xfbb4f600074c02e9a40400c00000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,5,15,55],⟨[0],[]⟩⟩,[(2982,.height 6),(8940,.height 7),(8588,.vote 2 3),(57889,.vote 3 4),(8079,.vote 4 5),(10543,.vote 5 6),(2979,.slope 6 7)],0x10000000c9e7783010000000cfdda75010000000ba8c31f010000000a53abc90100000008fe947301000000073b8a2401000000065465c70100000006fef1720100000005a9da1c0100000005a9da1c010000000454c2c60100000004ff4e710100000003aa371b01000000075400590100000005fee9030100000003aa371b010000000454c2c60100000002ffab700100000002551fc5010000000354ba570100000001ffa3010100000001ffa30101000000015517560100000001ffa301010000000155175601000000000000000,0x3dd1ec000e9805a600801800000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,15,63],⟨[0],[]⟩⟩,[(1659,.height 6),(8590,.height 7),(12649,.vote 2 3),(53457,.vote 3 4),(12180,.vote 4 5),(7998,.vote 5 6),(3466,.slope 6 7)],0x10000000aa9b3b6010000000aa9b3b601000000098479cb01000000085f3fe001000000073a05f5010000000614cc0a0100000004ef921f0100000006c9be0f810000000614cc0a0100000004ef921f0100000003ca58340100000003ca58340100000002a51e49010000000614cc0a0100000004ef921f0100000002a51e490100000003ca58340100000002a51e4901000000017fe45e0100000002dcfe7c0100000001b7cbe40100000001b7cbe40100000001253298010000000125413e01000000000000000,0x2070000800c00200c0000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,15,79],⟨[0],[]⟩⟩,[(10167,.height 7),(27153,.vote 3 4),(14655,.vote 4 5),(12555,.vote 5 6),(3486,.successor 2),(5194,.nested 3 4),(9090,.both 4 5),(12096,.both 5 6),(5604,.successor 6)],0x10000000a75198141000000093d19370100000008b6380721000000087e566e01000000075a60584100000005387512e10000000512742cc100000005a6cc14a100000005243c022100000003cf93c9c1000000034d03b741000000032e3319a100000002ca7fdc41000000061ee0cee10000000519bc28c100000003667d47e1000000028cd0c581000000020a40b3010000000187b4b301000000051996c7b1000000028cc12e91000000028cd27791000000010518d201000000030f5fcdc100000001051b53410000000105292741000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,1,5,15,95],⟨[0],[]⟩⟩,[(15048,.height 7),(54299,.vote 3 4),(8994,.vote 4 5),(3554,.vote 5 6),(3689,.nested 3 4),(1845,.successor 4),(8592,.both 5 6),(3980,.successor 6)],0x100000010464985810000000ffcc130c10000000e9d664a810000000e5aa810c10000000cced855610000000aa200b7010000000a44eea4010000000b325c04810000000a2a823dc10000000946c1e2c1000000083ee81c01000000081ad0b2010000000737141701000000073729c141000000062f48a781000000041f8674010000000527484b41000000041f6e8481000000031796a90100000007e0942901000000052765b9010000000317ac7501000000020fbe8a01000000020fc60a01000000000000000,0x840000400000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,5,15,111],⟨[0],[]⟩⟩,[(11324,.height 7),(39915,.vote 3 4),(27902,.vote 4 5),(7658,.vote 5 6),(2362,.successor 2),(6600,.both 4 5),(4239,.successor 5)],0x10000000cab806d010000000c0896dc010000000b161030810000000be0c968010000000a4b58700100000007eb2fb78100000007207680010000000655b76c81000000058b03558100000005758c56c100000004c048a70100000004c04f3e8100000003f5949001000000098076348100000007eb0d4b0100000005475d768100000003f5847301000000032ad05c0100000002601c450100000006995d8a0100000002e753fe0100000003f58647c10000000195682e01000000019569a501000000000000000,0x840200000000000,6⟩,
  ⟨⟨[0,0,1,3,1,5,15,127],⟨[0],[]⟩⟩,[(15036,.height 7),(67740,.vote 3 4),(17224,.vote 5 6)],0x10000000f1fa694010000000f1fa694010000000d7177a0010000000d7177a0010000000bc348ac010000000bc348ac010000000a1519b8010000000d7177a0010000000bc348ac010000000b86affa010000000a1519b8010000000a1519b8010000000866eac4010000000bc348ac010000000a1519b80100000006b8bbd0010000000866eac40100000006b8bbd001000000050a8cdc0100000006b8bbd001000000050a8cdc01000000050a8cdc01000000035c5de801000000000000000,0x80000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,3,1,5,17],⟨[0],[]⟩⟩,[(13556,.height 5),(18978,.height 6),(51200,.vote 3 4),(10844,.nested 3 4),(5422,.successor 4)],0x1000000193fe16b01000000176e841e0100000014b465db0100000014b460f90100000010aa2be4810000000d214848010000000a199a100100000014b4488f0100000010aa2be48100000010aa1242010000000da27a03010000000a199a10010000000793338c010000000da27a03010000000a9ad31e01000000048b8554010000000a197f35010000000793213c810000000307ae38010000000d21288b010000000a198417010000000a197f35010000000793213c81000000048b8554010000000307ae3801000000048b6f5b0100000003079f9201000000000000000,0x78338400000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,19],⟨[0],[]⟩⟩,[(12964,.height 5),(18150,.height 6),(53328,.vote 3 4),(10371,.nested 3 4),(5186,.successor 4)],0x10000001825e2ddc10000001668c8f18100000013cd2877c100000013cd273f410000000ff00eef210000000c8e91b00100000009a8c0e70100000014489dff610000000fefea5021000000110614b7610000000d0a1b0dc100000009a8afd001000000073e83dc010000000d0a3facc10000000a246bd6810000000458c42a010000000a244bcb61000000073e7f482100000002e5ce580100000009a8aa51c1000000073e7f48210000000458b5840100000002e5ce580100000002e5caae81000000000000000,0x7833840000000000,7⟩,
  ⟨⟨[0,0,1,3,1,5,21],⟨[0],[]⟩⟩,[(10860,.height 5),(20501,.height 6),(50752,.vote 3 4),(10454,.nested 3 4),(5227,.successor 4),(2207,.slope 5 6)],0x10000001856e4a481000000169640590100000013f5530f8100000013f555808100000010106262c10000000c5b97e201000000095318310100000013d4243001000000108aedd8810000000f7293d3810000000c86d5b501000000099b17968100000006af6474810000000d24b115810000000a38fa4a0100000004618cb30100000009bc628981000000074d48fcc100000002ebb3220100000009bc628981000000074d48fcc100000002ebb32201000000046197af8100000002ebba7501000000000000000,0x706589800000000,6⟩,
  ⟨⟨[0,0,1,3,1,5,23],⟨[0],[]⟩⟩,[(10319,.height 5),(20183,.height 6),(51857,.vote 3 4),(10167,.nested 3 4),(5084,.successor 4),(2391,.slope 5 6)],0x100000017ac3014c100000015f7d9cf8100000013695b26c10000001369550c410000000f9fb4dda10000000bf6ffee01000000090615d601000000145d86838100000010055827210000001030138f610000000c1d6d744100000009463bf481000000066f04f6810000000cc86aa5c100000009f1357c810000000442cb2a0100000009f1206de10000000719f297a100000002d7285801000000071a1736a100000002d745a40100000002d7335481000000000000000,0x382626000000000,6⟩,
  ⟨⟨[0,0,1,3,1,5,27],⟨[0],[]⟩⟩,[(5328,.height 5),(16868,.height 6),(1329,.vote 2 3),(70704,.vote 3 4),(5770,.slope 5 6)],0x10000000ee23228010000000fd368a5010000000d586049010000000c6729cc010000000a8ae3870100000007f03de80100000006b2b9ba010000000add57ed0100000008624f9101000000092dc2160100000006b2b9ba010000000575358c010000000437b15e010000000771191401000000063394e60100000003b88c8a0100000004f610b80100000003b88c8a01000000027b085c0100000003b88c8a01000000027b085c01000000000000000,0x7018c03000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,5,31],⟨[0],[]⟩⟩,[(5375,.height 5),(17478,.height 6),(71095,.vote 3 4),(6052,.slope 5 6)],0x10000000f52e44101000000102cdf7a010000000d9f0b1b010000000cc50fe2010000000adab9c28100000009636e520100000006d599f3010000000bf142b10100000009636e520100000009636e520100000006d599f30100000006d599f3010000000447c5940100000007a96724010000000662809e0100000003d4b39201000000051b9a180100000003d4b39201000000028dcd0c01000000028ddbb201000000000000000,0x381980c00000000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,5,37],⟨[0],[]⟩⟩,[(21161,.height 6),(29849,.vote 3 4),(6668,.vote 4 5),(6114,.successor 2),(8151,.nested 3 4),(17085,.both 4 5),(10971,.successor 5)],0x1000000135bf887210000001141ab63810000000ff1662a51000000123837b2810000000ecdae8221000000091c4170b100000007f89c21610000000b633d4051000000091c32d41100000009de6a0941000000079765b911000000048e1dfb91000000036a8b05210000000e6ca4a9a10000000b6341c17100000005b1ac5261000000079775064100000005b19a0ea10000000247139401000000091c29999100000006d52106c100000002470fe121000000036a81e6c10000000247014481000000000000000,0x10300,5⟩,
  ⟨⟨[0,0,1,3,1,5,39],⟨[0],[]⟩⟩,[(20753,.height 6),(30202,.vote 3 4),(7539,.vote 4 5),(5996,.successor 2),(7994,.nested 3 4),(16756,.both 4 5),(10760,.successor 5)],0x100000012fc5c2b0100000010ec70b7810000000fa2a6ee4100000011de622d810000000e84b01e8100000008ef3c74c100000007d14c00810000000b2af703c100000008ef2cd74100000009d3d7cc010000000771f10cc10000000477987e410000000359ae65810000000e84c5fd410000000b2b10c08100000005958cf42100000007d1439bc10000000595796f41000000023bcdd60100000006b372c401000000023bd62081000000023bc68301000000000000000,0x8200,5⟩,
  ⟨⟨[0,0,1,3,1,5,47],⟨[0],[]⟩⟩,[(17609,.height 6),(40101,.vote 3 4),(21763,.vote 4 5),(3673,.successor 2),(10263,.both 4 5),(6591,.successor 5)],0x1000000113d4c9021000000103ff716c10000000ec6d5a8710000001001ed93410000000d8b7b92e100000009d9e7d911000000089e97922100000007637504d1000000062837874100000006282a791100000004ecef053100000004ecfa09b100000003b1b391610000000c5029002100000009d9b96b71000000062816f3b100000004ece8f80100000003b1aeba010000000276747c0100000002766aad61000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,3,1,5,53],⟨[0],[]⟩⟩,[(42604,.height 6),(20878,.vote 3 4),(24345,.nested 3 4),(12173,.successor 4)],0x1000000256935bf4100000021546843c10000001e9be5fd8100000022028ec8c10000001b353f07010000001101467a010000000d9a9f838100000022026680410000001b351e11810000001d798f354100000016ac462a410000000d9a8d34010000000a33e9e7010000001e9be7d24100000017ce9810810000000a33f88d0100000016ac4762c100000011013514e100000006cd469a010000000a33ef654100000006cd4a4381000000000000000,0x20,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,3,1,5,55],⟨[0],[]⟩⟩,[(42272,.height 6),(21495,.vote 3 4),(24155,.nested 3 4),(12078,.successor 4)],0x1000000251e9485c10000002111ee71410000001e5ed81b8100000021beb566410000001afef8fc0100000010df5f47010000000d7f80278100000021be8d1dc10000001afed806810000001db1e9f741000000167f06e9c10000000d7f6dd8010000000a1f9262010000001e5ed646c1000000179f19dc810000000a1fa10801000000179ef9d16100000010df44ba2100000006bfb6ec0100000006bfb34281000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,3,1,5,63],⟨[0],[]⟩⟩,[(32130,.height 6),(67870,.vote 3 4)],0x10000001cb9f930010000001cb9f930010000001922ba0a010000001922ba0a01000000158b7ae40100000011f43bbe010000000e5cfc9801000000158b7ae40100000011f43bbe0100000011f43bbe010000000e5cfc98010000000e5cfc98010000000ac5bd7201000000158b7ae40100000011f43bbe010000000ac5bd72010000000e5cfc98010000000ac5bd7201000000072e7e4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,1,7,1],⟨[0],[]⟩⟩,[(13838,.height 6),(4565,.vote 2 3),(26827,.vote 3 4),(13406,.vote 4 5),(20642,.vote 5 6),(276,.successor 2),(3580,.nested 3 4),(7504,.both 4 5),(9363,.nested 5 6)],0x10000000e53bafc010000000d9c752c010000000c84cd16410000000be150d4c10000000a00ba6f8100000007008e664100000006006f2101000000082f0353c100000006d863e1410000000660deb4610000000500542c2100000004004c2bc10000000300339481000000050062b6010000000280315b01000000028027650100000001000fc20100000009536c32010000000804862d41000000076109ebc100000006007b67810000000380573f4100000003003fdb0100000004aecc2cc100000003d8349b410000000360af6e6100000002802cc721000000018024c6c1000000010014108100000003003f3601000000010017ba0100000001000fc201000000000000000,0xf0cb0200000000,6⟩,
  ⟨⟨[0,0,1,3,1,7,2],⟨[0],[]⟩⟩,[(10790,.height 6),(27546,.vote 0 1),(23736,.vote 3 4),(8902,.vote 4 5),(8144,.vote 5 6),(4724,.nested 0 1),(215,.successor 2),(2792,.nested 3 4),(5851,.both 4 5),(7300,.nested 5 6)],0x100000008acfde8a10000000b28c3fcc1000000089462b9b100000007ccb8c76100000007ccb8c7610000000575b31fd100000004ae0877a10000000462e3f85100000004f0a8ea4100000003829b41e100000003e66dcfd1000000031eb691f100000002570b33e100000003e65c63b100000001f32e31d100000001f33f9e0100000000c7b30c01000000074244c0c10000000511bd03b100000004adec976100000002bac075d10000000256ef53a100000002998fc64100000001f32e31d1000000012b76f3f100000000c7a51be10000000256fd43c100000000c7a51be100000000c7b30c01000000000000000,0x701930820008000,5⟩,
  ⟨⟨[0,0,1,3,1,7,3],⟨[0],[]⟩⟩,[(8840,.height 6),(28801,.vote 0 1),(1767,.vote 2 3),(25912,.vote 3 4),(11664,.vote 4 5),(9777,.vote 5 6),(176,.successor 2),(2287,.nested 3 4),(4794,.both 4 5),(5981,.nested 5 6)],0x10000000890af6c010000000851bc8b41000000079f136d610000000741599dc10000000663e480410000000479139a2100000003d58919c100000004bfe7fde1000000043e8f060100000003bd9238b10000000331ebad51000000028e51ae6100000001eac1ebc10000000331fffbc100000001990247d10000000198f7212100000000a397e20100000004bee7f46100000003d584f841000000023c80032100000001eac173c10000000253c760010000000198eff85100000000f555f96100000000a39227c100000001eace810100000000a39d244100000000a3943881000000000000000,0xf032660202000100000,6⟩,
  ⟨⟨[0,0,1,3,1,7,5],⟨[0],[]⟩⟩,[(4835,.height 6),(39805,.vote 0 1),(2079,.vote 2 3),(26009,.vote 3 4),(11946,.vote 4 5),(8534,.vote 5 6),(1202,.nested 3 4),(2519,.both 4 5),(3069,.nested 5 6)],0x1000000049cad24610000000480e32e0100000004047390310000000440de5aa10000000397fd526100000002218f40d100000002310b0b2100000002b13990d100000002499fa4c100000002517521e100000001d38e26510000000147155f710000000120120ae100000001c0aa453100000000e9c18cb100000000e9c805c100000000650d2401000000027a2338a10000000203c8c2610000000101e39f2100000001224db5e100000000d6ed4c510000000055f7c2e10000000101e179c10000000055f419610000000055f94701000000000000000,0xe38f001c8d8100c00701c798c0000000311e00f323bc45001c002062000000081c0c4c00800000000000002,8⟩,
  ⟨⟨[0,0,1,3,1,7,7],⟨[0],[]⟩⟩,[(5248,.height 6),(41358,.vote 0 1),(1881,.vote 2 3),(26140,.vote 3 4),(11230,.vote 4 5),(6346,.vote 5 6),(1380,.nested 3 4),(2892,.both 4 5),(3524,.nested 5 6)],0x100000004c963038100000004a97b9a01000000042349cec10000000461ae898100000003daded1810000000235a4d4410000000250196e8100000002c7d10041000000025dd561010000000242e517a100000001ed6c7161000000014c26f8c1000000012808998100000001ed646c4100000000f6a90e6100000000f6b113810000000062a5e8010000000250473181000000012827b68100000000f6cdad610000000062bcc981000000012810d5010000000062ae23810000000062b48e01000000000000000,0x31c01ca6c080c008c188c000000c700f10eb114101c00084000000c0430008000000002,8⟩,
  ⟨⟨[0,0,1,3,1,7,11],⟨[0],[]⟩⟩,[(2593,.height 5),(2060,.height 6),(38949,.vote 0 1),(1891,.vote 2 3),(29636,.vote 3 4),(14328,.vote 4 5),(9157,.vote 5 6),(89,.both 2 3),(1297,.both 4 5)],0x100000004a6f43cb100000004bd8b2d51000000043b859fc100000003e3585f710000000360f48cc100000002b348e7b100000002508466e1000000022bd02c3100000001cd41ef0100000001c76a93c1000000016cdc7ae1000000019e1dc371000000013b5c5da100000001734469b100000000f6ee0a8100000000ac17c8a10000000075dfc8010000000116b9abb100000000eee50ee100000000776e4f71000000004f9ccda1000000004fab73a1000000000000000,0xb32040c0201000b22c44c00284010005ce4188333110003000a000e4000000c80000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,3,1,7,15],⟨[0],[]⟩⟩,[(1055,.height 5),(3245,.height 6),(36821,.vote 0 1),(3581,.vote 2 3),(25748,.vote 3 4),(18116,.vote 4 5),(11247,.vote 5 6),(187,.both 4 5)],0x100000004f1d1dd010000000506858851000000048be40f41000000041014956100000003950e71610000000311edffd1000000029d6f7da100000002ed9bfbf10000000277ef78f10000000277ef78f10000000202a7a0e1000000021b1861f100000001a5d089e100000001333cc0b100000000d0a75dc1000000011685450100000000b9ae2e01000000007064f3a10000000032742de1000000000b7c97e1000000000000000,0x3d203128005c007e91f4f21bfa407e800000fe9878970005e9007d2003d200003d2000000,12⟩,
  ⟨⟨[0,0,1,3,1,7,17],⟨[0],[]⟩⟩,[(13125,.height 5),(18375,.height 6),(52749,.vote 3 4),(10500,.nested 3 4),(5250,.successor 4)],0x100000018a48e3c0100000016afe06801000000140bf5bd01000000148921320100000010229a15010000000cb669e20100000009c7652401000000140bf5bd0100000010229a1501000000113c3bdc410000000d3395570100000009c765240100000007558bdb010000000a449099010000000466871d0100000007558bdb0100000002ef04be010000000ce87b440100000009c76524010000000a4490990100000007558bdb010000000466871d0100000002ef04be0100000002ef04be01000000000000000,0x78ce1000000000,7⟩,
  ⟨⟨[0,0,1,3,1,7,19],⟨[0],[]⟩⟩,[(12567,.height 5),(17593,.height 6),(54760,.vote 3 4),(10053,.nested 3 4),(5027,.successor 4)],0x100000017983baec100000015b8d770810000001331af714100000013a985d9210000000f72e8f8610000000c2c01c101000000095ced480100000013a97389a10000000f72ddfbe100000010da5637010000000ca3c0a941000000095ce113010000000705a6f98100000009d4bde38100000004369b0c010000000705993de100000002cf084401000000095ce691410000000705ab8d610000000436a25f0100000002cf16ea0100000002cf0bed81000000000000000,0x78ce28000000000,7⟩,
  ⟨⟨[0,0,1,3,1,7,21],⟨[0],[]⟩⟩,[(9348,.height 5),(20632,.height 6),(51887,.vote 3 4),(9993,.nested 3 4),(4997,.successor 4),(3143,.slope 5 6)],0x100000017744811c10000001597bfc2810000001314748841000000138b950da10000000f5b681fe10000000b953a250100000008b8c55b01000000139a7acbf10000000f8670aa410000000f4e39b8310000000bafa2c3c100000008e4e34d01000000061a1e580100000009c5dd4b81000000043041120100000006faf0f86100000002cacc480100000009c59e1fa100000006fadea8e100000002cabda20100000002cac14b81000000000000000,0xe262600000000,6⟩,
  ⟨⟨[0,0,1,3,1,7,23],⟨[0],[]⟩⟩,[(8935,.height 5),(20433,.height 6),(52647,.vote 3 4),(9789,.nested 3 4),(4895,.successor 4),(3301,.slope 5 6)],0x100000016f9b71dc10000001526e90a8100000012b0bfa14100000013257197a10000000f0b27b0e10000000b4bfc2501000000088099790100000013652f09410000000f256a68810000000f7cef31810000000b62ac9dc100000008a684810100000005ea56e6010000000992cb9081000000041a5e0b0100000006d676976100000002bc34ee0100000006d66447e100000002bc26480100000002bc29f181000000000000000,0x38989800000000,6⟩,
  ⟨⟨[0,0,1,3,1,7,27],⟨[0],[]⟩⟩,[(4205,.height 5),(17230,.height 6),(8945,.vote 2 3),(63107,.vote 3 4),(6513,.slope 5 6)],0x10000000f921ec7010000000f921ec7010000000d2cdc26010000000c9390fc010000000a2e4e5b01000000072405a20100000005f160a8010000000bef1f34c100000009f04502010000000856a3490100000005f160a80100000004bec30101000000038c1e070100000005fd1443010000000397d8f5010000000397d8f50100000002653b4e010000000397eeee01000000026549f401000000000000000,0xf121000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,7,31],⟨[0],[]⟩⟩,[(4687,.height 5),(17194,.height 6),(630,.vote 2 3),(71236,.vote 3 4),(6253,.slope 5 6)],0x10000000f72cac2010000000f8ede42010000000d1cd907010000000cd6a847010000000a64a30c0100000008bb93210100000006498de6010000000b3f9e9e0100000008d69c840100000008bb93210100000006498de60100000006498de60100000003d788ab01000000061d1f630100000003ab12d50100000003ab12d50100000002720c8e010000000271fde801000000000000000,0x1c66030000000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,7,39],⟨[0],[]⟩⟩,[(16036,.height 6),(2819,.vote 2 3),(36810,.vote 3 4),(15945,.vote 4 5),(3684,.successor 2),(5894,.nested 3 4),(12353,.both 4 5),(6459,.successor 5)],0x10000000f304e8a610000000dd53d3dc10000000cb7fab8110000000bc5db85a10000000af319aa2100000006d55e287100000006028177e100000008af975661000000075667154100000005d16887c100000005d16bcb11000000038a48e0d100000002b77ba2a100000008d9d0a9d100000004bbece88100000004bbf70fc1000000022400160100000004f0a6d84100000001a58a3da100000001a5925d01000000000000000,0x290180000,6⟩,
  ⟨⟨[0,0,1,3,1,7,47],⟨[0],[]⟩⟩,[(15199,.height 6),(51462,.vote 3 4),(26080,.vote 4 5),(7259,.wait 4 5 4)],0x10000000d3bfac9210000000d1504bfe10000000b75a6f7810000000c58d07d210000000a927cab8100000007e8ff54410000000705d508410000000675bee3010000000584bc280100000005a7593d8100000004c42ef181000000045c57b10100000003792d650100000009885a0321000000067705ce9100000005188a67010000000365b19a0100000001c6530b41000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,3,1,7,55],⟨[0],[]⟩⟩,[(38441,.height 6),(28609,.vote 3 4),(21967,.nested 3 4),(10983,.successor 4)],0x100000021c144eac10000001e129392410000001b9e1df3810000001eafb42e41000000188c8d37010000000f57d005010000000c463f48810000001eafdc76c1000000188cae2c810000001a98716d0100000014754322c10000000c465198010000000934bd3201000000157afc7a810000000934ae8c010000000f57f3b9a1000000062328cc01000000062333c881000000000000000,0x80,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,3,1,7,63],⟨[0],[]⟩⟩,[(29560,.height 6),(70440,.vote 3 4)],0x10000001a6dbf40010000001a6dbf40010000001720075801000000172007580100000013d24f700100000010849788010000000d36dfa00100000013d24f7001000000108497880100000010849788010000000d36dfa0010000000d36dfa00100000009e927b801000000108497880100000009e927b80100000009e927b801000000069b6fd001000000000000000,0x400000000,4⟩,
  ⟨⟨[0,0,1,3,1,11,1],⟨[0],[]⟩⟩,[(14479,.height 6),(14065,.vote 2 3),(18925,.vote 3 4),(8015,.vote 4 5),(21486,.vote 5 6),(1604,.successor 1),(4481,.both 2 3),(2878,.successor 3),(4398,.wait 4 5 4),(9669,.nested 5 6)],0x10000000f97281cf10000000eb46a21c10000000dfa3460610000000b4a1ce35100000009ad329f2100000009238ebe610000000673710781000000089a07ecf10000000786b594a100000005603f7bd1000000044cf69be1000000056031f8e10000000339b49d8100000004d69ce53100000002b01d35a100000002b019ef0100000001133afc0100000009ad63b2f1000000089a0d74610000000673937551000000056046af210000000560404c610000000339c01381000000044d1bfcf100000003c36722a100000002268e87d1000000019ce325e100000002b01e82e100000001133ea58100000002b023aea1000000011342c88100000001134029a1000000000000000,0x70430c0080000,6⟩,
  ⟨⟨[0,0,1,3,1,11,2],⟨[0],[]⟩⟩,[(12552,.height 6),(21031,.vote 2 3),(22655,.vote 3 4),(9397,.vote 4 5),(15987,.vote 5 6),(4084,.both 2 3),(2042,.successor 3),(4084,.both 4 5),(8168,.nested 5 6)],0x10000000c3fc037810000000e0a8a1d410000000cbd302401000000094f2ade8100000008d1bd7e810000000854501e8100000005e128258100000005e125990100000006dc042bc100000003eb6d8c8100000003eb6ed2c100000004e64c1f4100000002f092cc810000000468e005810000000273260fa10000000273260fa100000000fadac00100000008a6d6fd4100000007d6ea640100000004e6527e8100000004e6527e8100000002f097e581000000036e068bc100000001784bf2c10000000273293f4100000000fadd4c810000000273293f4100000000fadd4c8100000000fadd4c81000000000000000,0x1001809842080000,6⟩,
  ⟨⟨[0,0,1,3,1,11,3],⟨[0],[]⟩⟩,[(11331,.height 6),(19826,.vote 2 3),(25439,.vote 3 4),(11740,.vote 4 5),(15074,.vote 5 6),(3687,.both 2 3),(1843,.successor 3),(3687,.both 4 5),(7373,.nested 5 6)],0x10000000b0ebacb610000000c43642b310000000b7feed10100000008675a0ea100000007f61ea1610000000784f583a1000000054ec8e121000000054eaf534100000006312090910000000389c905e10000000389cad051000000046c56a4d100000002a7647ae100000003fb2714210000000236323031000000023632303100000000e27a840100000007138a3d01000000046c349161000000046c48b5a100000002a7595521000000031873c29100000001539886510000000236245ad100000000e26f72e1000000023632167100000000e27a6f6100000000e27a6f61000000000000000,0x200c026128220000,6⟩,
  ⟨⟨[0,0,1,3,1,11,5],⟨[0],[]⟩⟩,[(1089,.height 4),(1089,.height 5),(4049,.height 6),(2402,.vote 0 1),(18589,.vote 2 3),(33106,.vote 3 4),(18523,.vote 4 5),(21153,.vote 5 6)],0x100000006ecc6910100000006ecc69101000000063a9ea801000000058876bf0100000004d64ed60100000003e5d6c7010000000371ff04010000000459ae8a0100000003c6aeb4010000000333aede0100000002a0af0801000000028186f501000000020daf320100000001f74fa80100000001644fd201000000015b87490100000000e7af86010000000175e0e401000000013790be0100000000baf07201000000007ca04c01000000005d783901000000003e502601000000003e502601000000000000000,0x3bcf8e650339ca380ba479e630e000700040000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,1,11,7],⟨[0],[]⟩⟩,[(1238,.height 4),(1238,.height 5),(2384,.height 6),(39561,.vote 0 1),(2036,.vote 2 3),(29386,.vote 3 4),(13518,.vote 4 5),(10640,.vote 5 6)],0x100000004d430d80100000004f150e6010000000466453201000000040ee508010000000383d9540100000002b1f6dc01000000026dc1ec0100000002dd10cb81000000028e8b7a010000000226eb280100000001bf4ad601000000019bdf74010000000157aa84010000000164599601000000010310cd0100000000cc9ed001000000008869e001000000016231d40100000000d4844c01000000006a4226010000000046d6c4010000000046d6c401000000000000000,0x6608300084019c7230c0472c10800338723700086009cb040200009ec43802010050000500002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,3,1,11,11],⟨[0],[]⟩⟩,[(5818,.height 6),(19421,.vote 2 3),(33488,.vote 3 4),(19781,.vote 4 5),(19808,.vote 5 6),(468,.both 2 3),(468,.both 4 5),(748,.nested 5 6)],0x100000006dc6d4d8100000006e8d519410000000645549c01000000058b94f08100000004f2845e81000000042f70db8100000003bc73798100000004999d2e010000000410e428c1000000036584298100000002dad343c100000002b725e4010000000260e7da8100000001a378a241000000015b9a4501000000015b9a450100000001221b9401000000008f981b81000000005620bd810000000047cc0dc1000000001cb0b2810000000047de5d41000000001cbf5881000000001cbf5881000000000000000,0x14ec01f67e0becc3437d9f6741bf67f05d0bfe7d82f41f80300000000000000000,11⟩,
  ⟨⟨[0,0,1,3,1,11,15,1],⟨[0],[]⟩⟩,[(18174,.height 7),(29472,.vote 2 3),(2498,.vote 5 6),(17530,.vote 6 7),(4042,.both 2 3),(3531,.both 4 5),(10371,.both 5 6),(12348,.nested 6 7),(2035,.slope 4 5)],0x10000000fa9ee2af10000001015c08d410000000e7e88c4710000000c7d25fe110000000acf8211510000000cb6ba57a1000000099df269c10000000c7dca39110000000b49e4e47100000008eab722d100000007a5d1f1f10000000975a9f00100000006ee1c5781000000092e162ab10000000682d14471000000060227e3b100000003e81d52e1000000054a9f467100000003417915f1000000034161dbd1000000014d5dcc010000000927192ef100000008a262ae7100000006f6b22eb10000000640b9c7510000000827f20da100000005b5d905c100000006a1a4231100000006146db471000000045beed8d100000003bdb88df1000000058d908c0100000003acb1d9810000000545fcc6b1000000034166c67100000002c0bd65b1000000014d61bae100000002afe27d41000000014d6978c1000000014d56e3e1000000000000000,0x340080000000a0002000000,5⟩,
  ⟨⟨[0,0,1,3,1,11,15,2],⟨[0],[]⟩⟩,[(16488,.height 7),(27032,.vote 2 3),(8603,.vote 5 6),(18315,.vote 6 7),(3948,.both 2 3),(3515,.both 4 5),(9385,.both 5 6),(11192,.nested 6 7),(1522,.slope 4 5)],0x10000000d5dcc91210000000ff854eab10000000de88ceb210000000b0c3f6fd10000000a910e9b610000000c71a7cd5100000009a2c443810000000acfc17b710000000b022757b1000000082feb91f100000007b19c72b1000000096226a641000000071a1bb7c1000000086bf2df5100000005eb10c0210000000587184ed1000000038d0cc2a100000004e6c5fa9100000002f59c0f2100000002f58d74d1000000012f0a200100000009759d3ab100000007fd5a4b2100000005d4e61b6100000007ddafaac1000000057e20d38100000005ae79c7b1000000038cf902b1000000056e097741000000038cfd57c100000004ded47f5100000002f577702100000002917efed1000000012ef882a10000000288b38cf1000000012f0c5281000000012f00a3e1000000000000000,0x60000001002000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,11,15,3],⟨[0],[]⟩⟩,[(15587,.height 7),(31393,.vote 2 3),(11382,.vote 5 6),(15833,.vote 6 7),(1604,.both 2 3),(3419,.both 4 5),(8865,.both 5 6),(10578,.nested 6 7),(1339,.slope 4 5)],0x10000000d69dedfe10000000f026ca7f10000000d9e1277e10000000b813846410000000a8703c4610000000adc4c6641000000092491a5c10000000ae3043bf10000000ac82f73310000000870a1577100000007b7bbcd310000000850debbd100000006b7c336c1000000075eba495100000005991cf72100000004b7b842d1000000035bdb34a100000004aa1b009100000002cc9b0fe100000002cc907cd1000000011e9e06010000000804fc59e1000000060c8bac610000000661d44e4100000005396890c100000005be68583100000003cc92b8310000000465b5a6d1000000035be924c10000000402e0375100000002cc91e82100000001eb2d33d1000000011e9f28a1000000026cdaab31000000011eaad381000000011ea25de1000000000000000,0xc000008000000a000008000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,3,1,11,15,5],⟨[0],[]⟩⟩,[(6030,.height 7),(18952,.vote 2 3),(30343,.vote 3 4),(15134,.vote 4 5),(11013,.vote 5 6),(9241,.vote 6 7),(1820,.both 4 5),(3391,.both 5 6),(4076,.nested 6 7)],0x100000008189054a10000000802551ea10000000759a3d76100000006c6726ba100000005f8f23de100000003f4063771000000045df1e261000000049a344b0100000004132da48100000003b7e20f81000000032247b881000000027d6a2411000000029ec418a1000000026f5bcb81000000022ef91451000000017699be31000000014f61fc61000000022f075591000000011785c5d100000001178167e1000000006fcf0c01000000045f7fa9a100000003c9e701e1000000029eb5b26100000001f8a5df81000000019af30e81000000014f56f4a10000000117737651000000006fc3e461000000014f6a0541000000006fcf2be1000000006fcbad81000000000000000,0x82804000020c8000000832000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,11,15,7],⟨[0],[]⟩⟩,[(5556,.height 7),(17063,.vote 2 3),(33312,.vote 3 4),(16711,.vote 4 5),(10508,.vote 5 6),(8293,.vote 6 7),(1677,.both 4 5),(3124,.both 5 6),(3756,.nested 6 7)],0x1000000074d5d16b100000007612cf89100000006c5be6421000000060864cf910000000580c61d0100000003a47b87a1000000040612f3e100000004154b929100000003c12e5e91000000033756489100000002e3391491000000024b5234e1000000026a0b42a1000000023e62f2b100000002030bee8100000001592bdf410000000135068e810000000202fc0e7100000001017ba701000000010182b8610000000066ff3001000000037dca2d01000000026a1633e1000000017abbec9100000001350db2a100000001018df6810000000067082e810000000134fda8610000000066fd55a1000000006702fd21000000000000000,0x902868022002000026200000044b20200000000000080000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,11,15,11],⟨[0],[]⟩⟩,[(11578,.height 7),(38793,.vote 2 3),(2326,.vote 3 4),(17623,.vote 5 6),(14212,.vote 6 7),(2968,.both 4 5),(5529,.both 5 6),(6972,.nested 6 7)],0x10000000b93e816810000000be2949b010000000a9d92908100000009af785f91000000086fea9711000000081481e7910000000764154cd100000008f20a0dc100000007fbb487c100000007055f01c1000000060f097bc100000006241db8f1000000056810b0e10000000585de56410000000477bb570100000003affa115100000002dcac2ea100000003ae38bbf1000000022d4b2a81000000022d567dc100000001078eb40100000003f647179100000003c9a1d6d10000000289aa42f100000002516494e1000000026f323a4100000001e4d69501000000011d154f5100000000cd8ec6a100000001c7bce64100000000b64707a100000000b6501701000000000000000,0x10434800002e401646301600b50004000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,11,15,15],⟨[0],[]⟩⟩,[(4751,.height 7),(19630,.vote 2 3),(30614,.vote 3 4),(15806,.vote 4 5),(13658,.vote 5 6),(9677,.vote 6 7),(1149,.both 4 5),(2142,.both 5 6),(2575,.nested 6 7)],0x1000000064d86c4710000000648b1af5100000005c32edce10000000538d6f55100000004ae7f0dc10000000371d7c9810000000399cf3ea100000003c7cfa3d10000000360c1cdd100000002f9b3f7d10000000292a621d1000000024f50b0810000000249700261000000022b63b73100000001e7c74f7100000001735dbaa1000000013fa4e94100000001a483e39100000000f3f73bd100000000f3dcebe1000000007c83000100000001a7c33ea100000000d3e7026100000000b07fcf7100000000469ee94100000000d3e682e10000000046a92fe10000000046942321000000000000000,0x4020004800000064019000600100290018808400ea01000401003a80200080004000300000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,3,1,11,15,17],⟨[0],[]⟩⟩,[(5225,.height 5),(5225,.height 6),(6062,.height 7),(37977,.vote 2 3),(38903,.vote 3 4),(6607,.vote 5 6)],0x10000000f4eddfb010000000f4eddfb010000000d76747b010000000b9e0afb0100000009c5a17b010000000852d0480100000007bd533d010000000b0967390100000009de6d2301000000093b83344100000007ad5c530100000006a83d66810000000612c05b81000000057755fb01000000043c64fb01000000042c6e110100000003274f2481000000043c64fb0100000003274f248100000002084e3e01000000015aded401000000082cd69a010000000701dc840100000005d6e26e0100000004abe8580100000004166b4d010000000380ee420100000001c0772101000000012afa1601000000012afa1601000000000000000,0x1f4cc1e39078e504040800000000000,8⟩,
  ⟨⟨[0,0,1,3,1,11,15,19],⟨[0],[]⟩⟩,[(5076,.height 5),(5076,.height 6),(6799,.height 7),(38253,.vote 2 3),(38348,.vote 3 4),(6448,.vote 5 6)],0x10000000fdac087010000000fdac087010000000df5c7b2010000000c10cedd010000000a2bd6080100000008757fad0100000007e445f1010000000bdcda150100000009d775b08100000009a861b00100000007c368db0100000006b8b8268100000006277e6a8100000005aeea7f01000000047ceb8901000000045b2b660100000003515dbe81000000047ceb890100000003515dbe81000000024790170100000001850aba0100000006ceb4d0010000000489cde00100000003f894240100000003675a680100000001b3ad340100000001227378010000000122737801000000000000000,0xf120e320e394101020000000000,8⟩,
  ⟨⟨[0,0,1,3,1,11,15,21],⟨[0],[]⟩⟩,[(4183,.height 5),(8367,.height 7),(31318,.vote 2 3),(44470,.vote 3 4),(4359,.vote 4 5),(3119,.vote 5 6),(4183,.slope 6 7)],0x10000000b15a11b010000000b15a11b0100000009ae922901000000084783370100000006e074450100000005571f37210000000412566101000000068b8edf01000000059c34750100000004cac901c100000003959b3a010000000395a01c01000000025674588100000002567f550100000001671d980100000001671d98010000000077bbdb01000000039aa92c01000000025674588100000001671d980100000000ef69100100000004acc4120100000003bd69a80100000002ce0f3e0100000000ef5a6a0100000000ef5a6a01000000000000000,0xf604000386301e8c300000010000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,11,15,23],⟨[0],[]⟩⟩,[(4135,.height 5),(8269,.height 7),(30612,.vote 2 3),(45279,.vote 3 4),(4896,.vote 4 5),(2674,.vote 5 6),(4135,.slope 6 7)],0x10000000b055e82010000000b055e820100000009a27ce601000000083f9b4a0100000006dcb9ae01000000055a0edd010000000416f6760100000006eae32b010000000588018f0100000004edc99401000000038ae7f801000000038ae31601000000024f71e981000000024f66ed010000000162d2f6010000000162d2f60100000000763eff0100000003a0a8d101000000024f71e9810000000162d2f60100000000ec8ca40100000003aee0f40100000002c245aa0100000000ec9b4a0100000000ec9b4a01000000000000000,0xf600000e18c07a33000000040000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,11,15,27],⟨[0],[]⟩⟩,[(4728,.height 5),(4728,.height 6),(5571,.height 7),(47418,.vote 2 3),(31500,.vote 3 4),(6054,.vote 5 6)],0x10000000df1c8bf010000000df1c8bf010000000c43dbb6010000000a95eead0100000008e801a40100000007911ce1010000000709d7f9010000000c3cb0fe810000000a8ec3f58100000008e0d6ec810000000732e9e381000000060c41c2810000000584fcda8100000004fcd88f0100000003de3a890100000003ce26530100000002e0a4528100000003de3a890100000002e0a4528100000001de29ab01000000013ec6720100000003b2e25801000000032b9d70010000000195ceb801000000010e89d001000000010e89d001000000000000000,0x1801c48205c650650c6404000000000,8⟩,
  ⟨⟨[0,0,1,3,1,11,15,31],⟨[0],[]⟩⟩,[(3810,.height 5),(8359,.height 7),(41668,.vote 2 3),(40767,.vote 3 4),(1586,.vote 5 6),(3810,.slope 6 7)],0x100000009af641f0100000009af641f0100000008533bb40100000006f7134901000000059aeade0100000004c1bae44100000003913a9f0100000007c6838881000000066a5b1d81000000050e32b28100000003b20a478100000003913a9f010000000255e1dc81000000027598c2010000000186719d010000000186719d0100000000974a780100000003243959010000000255e1dc810000000186719d0100000001044bbe01000000026516af0100000000da028c0100000000da028c01000000000000000,0x400d080042e99b0430901c2400400000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,11,15,43],⟨[0],[]⟩⟩,[(3535,.height 6),(5060,.height 7),(27834,.vote 2 3),(31590,.vote 3 4),(20181,.vote 4 5),(6983,.vote 5 6),(3293,.both 4 5),(1525,.successor 5)],0x10000000a77f5c1310000000a6a1c5011000000097b215fa1000000087e4cfe110000000781789c8100000005ecf2f6610000000587cfd961000000055540a79100000004bd8fa5910000000425dea391000000038e2da191000000038e2de42100000003290ac721000000045882e561000000038e3cccb100000002a23f6c0100000001f9af910100000002c3da0e61000000012f5b362100000001f9b0376100000000ca463a0100000002a24033b100000001f9b03761000000012f69570100000000ca463a0100000000ca46bf21000000000000000,0x21001614082104000c000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,3,1,11,15,47],⟨[0],[]⟩⟩,[(3084,.height 6),(4415,.height 7),(26116,.vote 2 3),(34218,.vote 3 4),(21605,.vote 4 5),(6358,.vote 5 6),(2873,.both 4 5),(1331,.successor 5)],0x10000000922406f7100000009162b30d10000000845a97f210000000769128ed1000000068c7b9e810000000583c6210100000004d34dbde100000004a729bc510000000422cfe651000000039e761051000000031a1c3a51000000037259efc100000002c1e18ca1000000040cc3f511000000031a1ea6f10000000269a33c0100000001b92b74010000000269aa81e10000000108b618a100000001b92e7bc100000000b077c80100000001b92e7bc100000000b077c80100000000b07a34a1000000000000000,0x210101614084104020000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,11,15,59],⟨[0],[]⟩⟩,[(55,.height 6),(8383,.height 7),(8944,.vote 0 1),(27852,.vote 2 3),(54628,.vote 3 4),(139,.vote 5 6)],0x1000000087fdd7c01000000087fdd7c01000000078e73ba01000000069d09f80100000005aba0360100000003ca5f870100000003c8ccb201000000069d09f80100000005aba0360100000004ba36740100000003c8ccb20100000002d8f5c50100000002d762f00100000002d8f5c50100000002d762f00100000001e78c030100000001e5f92e0100000003bf5bb40100000002cf84c70100000002cf84c70100000001dfadda010000000004b87f01000000000325aa01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,1,11,15,63],⟨[0],[]⟩⟩,[(2573,.height 6),(8235,.height 7),(38673,.vote 2 3),(42279,.vote 3 4),(5409,.vote 5 6),(2831,.slope 6 7)],0x10000000a7f373f010000000a7f373f010000000949ff17010000000814c6ef0100000006df8ec70100000005aa569f0100000004751e77010000000814c6ef0100000006df8ec70100000005aa569f0100000004751e770100000004751e7701000000033fe64f0100000004751e7701000000033fe64f01000000033fe64f01000000020aae2701000000026a70500100000001cfd43c0100000001cfd43c0100000001353828010000000135382801000000000000000,0x2a300020000200000001800000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,11,15,79],⟨[0],[]⟩⟩,[(4514,.height 4),(14710,.height 7),(40352,.vote 2 3),(20198,.vote 5 6),(127,.successor 1),(3466,.both 2 3),(3307,.both 4 5),(10367,.both 5 6),(2959,.successor 6)],0x10000000d9e4adc710000000ec48101c10000000cb7aa5cf10000000b3a17e3b10000000a5371e4110000000b3a154b710000000a53672a910000000a41912211000000095aeb2271000000079f3cf1d100000006b88bf1f1000000079f3821f100000006b8885e01000000079f29db91000000068ebcd7410000000404528f71000000031d9f85610000000958f7ee3100000005895a82d1000000058948aad100000002a065ca010000000481a4b4a100000001cd7c384100000001cd6df1e1000000000000000,0x22180000000040000000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,11,15,95],⟨[0],[]⟩⟩,[(21264,.height 7),(36620,.vote 2 3),(15130,.vote 5 6),(248,.successor 1),(6751,.both 2 3),(13750,.both 5 6),(6237,.successor 6)],0x100000013cfa1f301000000146636c43100000012295584910000000ee4503aa10000000d3e00e3d10000000ee303b4110000000d3dffd031000000122580bf11000000107f3450a10000000d3a2f06b10000000b93dfafe10000000d3a277c610000000b93de9c410000000849c31df100000006a4b8fab100000006a0e6e64100000004fa97c6c10000000b1b4f44a1000000085293b4310000000509c71b01000000035bda1201000000034c9c17c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,1,11,15,111],⟨[0],[]⟩⟩,[(15854,.height 7),(52015,.vote 2 3),(15970,.vote 5 6),(189,.successor 1),(377,.successor 3),(2753,.wait 4 5 4),(7703,.both 5 6),(5139,.slope 4 5)],0x10000000c6fecea710000000d349d39910000000b869be9710000000ad7027d11000000093ea00e110000000824639411000000077bfae5d1000000093fbb074100000008567c55c1000000076d5e99c100000006842391c10000000663cdf41100000005ab3284210000000836279c71000000075e4188910000000491640ab100000003b863176100000007151a09c1000000056657736100000006b4ea9ab1000000038b2c540100000001d25c27c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,1,11,15,127],⟨[0],[]⟩⟩,[(19589,.height 7),(60940,.vote 2 3),(19470,.vote 5 6)],0x100000015e475360100000015e475360100000013b4031701000000118390f8010000000f531ed9010000000f4fb744010000000d22acba0100000013b4031701000000118390f8010000000f531ed9010000000d22acba010000000d1f4525010000000af23a9b010000000af23a9b0100000008c1c87c0100000008c1c87c010000000691565d0100000008c1c87c010000000691565d010000000691565d010000000460e43e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,1,11,17],⟨[0],[]⟩⟩,[(10921,.height 5),(14841,.height 6),(19747,.vote 2 3),(32185,.vote 3 4),(374,.successor 1),(10173,.both 2 3),(7839,.nested 3 4),(3920,.successor 4)],0x100000014bfdbaaf10000001452422a01000000124ee856610000000d6d1e17510000000afc2eeda10000000d6d1922610000000823150b010000000ea55b3c710000000d6ce0f07100000009c3931ad10000000822fad1910000000afc0be2b1000000061a42f70100000008230ecab100000003a96a0701000000061a3dc1610000000270e7960100000009c38eeff1000000088b16b96100000004e1c7985100000003a9538ca1000000061a3dc1610000000270e796010000000270e36b21000000000000000,0x60440000,5⟩,
  ⟨⟨[0,0,1,3,1,11,19],⟨[0],[]⟩⟩,[(10957,.height 5),(14740,.height 6),(19948,.vote 2 3),(32800,.vote 3 4),(10207,.both 2 3),(7565,.nested 3 4),(3783,.successor 4)],0x1000000147b8216510000001470503a01000000125e62b2210000000d4d80d2710000000b0573f5e10000000d7876a9710000000829f2db01000000108a1a26c10000000d783e6e210000000a71de26c10000000829d89d310000000b055be591000000061f6953010000000829f7919100000003ac810b01000000061f6d40710000000272f6ee01000000089253b52100000003ac6a8ce1000000061f6d40710000000272f6ee010000000272fa1261000000000000000,0xc0880000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,3,1,11,21],⟨[0],[]⟩⟩,[(10097,.height 5),(10097,.height 6),(37363,.vote 2 3),(42443,.vote 3 4)],0x100000010ed298d0100000010ed298d010000000eab6847010000000c69a701010000000a27e5bb0100000009070518010000000785d994010000000b48c65e010000000a27e5bb0100000009070518010000000785d994010000000785d9940100000005a4632f010000000483828c010000000362a1e9010000000362a1e9010000000241c146010000000483828c010000000362a1e9010000000241c14601000000000000000,0x1030c000000,6⟩,
  ⟨⟨[0,0,1,3,1,11,23],⟨[0],[]⟩⟩,[(10131,.height 5),(10131,.height 6),(37450,.vote 2 3),(42289,.vote 3 4)],0x100000010fbc0e70100000010fbc0e7010000000eb80d95010000000c745a43010000000a30a6f101000000090ecd4801000000078c55bc010000000c745a43010000000a30a6f10100000009d0090e01000000078c55bc01000000078c55bc0100000005a9404d01000000048766a40100000003658cfb0100000003658cfb010000000243b3520100000003658cfb010000000243b35201000000000000000,0x1030c000000,6⟩,
  ⟨⟨[0,0,1,3,1,11,27],⟨[0],[]⟩⟩,[(7215,.height 5),(14992,.height 6),(12725,.vote 2 3),(50077,.vote 3 4),(11103,.both 2 3),(3888,.slope 5 6)],0x10000000f2a36c391000000107f38a4c10000000e3291e0210000000a04d2c13100000008de7bb5610000000da89651a1000000078c7097010000000b98bb72110000000aa1168ea10000000673576fb1000000054d0063e10000000a5af90291000000051e46e881000000088be0c39100000003b9106001000000066ebd02f1000000027b604001000000066eaab371000000027b519a0100000002aa03c261000000000000000,0x60040100000,5⟩,
  ⟨⟨[0,0,1,3,1,11,31],⟨[0],[]⟩⟩,[(6867,.height 5),(13133,.height 6),(16836,.vote 2 3),(50031,.vote 3 4),(10000,.both 2 3),(3133,.slope 5 6)],0x10000000da85027010000000edb71a4010000000cc94bde010000000905d8cd0100000007fcc5ea010000000c3b4cdaa100000006ddf49f010000000a8c04d58100000009ad008c8100000005e98d7b8100000004e07a98810000000996e6970100000004b66bfe8100000007783c7881000000035a4e900100000005c0918a01000000023c346001000000023c346001000000000000000,0xc0840000000,5⟩,
  ⟨⟨[0,0,1,3,1,11,43],⟨[0],[]⟩⟩,[(14601,.height 6),(21045,.vote 2 3),(31136,.vote 3 4),(17077,.vote 4 5),(1937,.successor 1),(5414,.both 2 3),(3476,.successor 3),(5313,.wait 4 5 4)],0x10000000d528c5cc10000000ce7dde3e10000000c06061981000000096cf3474100000008206e0e410000000820837b61000000058765b0c100000006d3d99ca1000000062d970441000000043ac7dce10000000394864ec100000005876e08c100000002ee4da30100000008cad9464100000005b40176b100000005b40be4b1000000034379d601000000033f5cc461000000014c8755c1000000014c8fadc1000000000000000,0x80040000,5⟩,
  ⟨⟨[0,0,1,3,1,11,47],⟨[0],[]⟩⟩,[(12361,.height 6),(32463,.vote 2 3),(27824,.vote 3 4),(10591,.vote 4 5),(1676,.successor 1),(3352,.successor 3),(6704,.wait 4 5 4),(5028,.successor 5)],0x10000000dee8bfc010000000d0ac2f8010000000c4af433010000000aa75c6a010000000903c4a101000000068e618e0100000005bc950f0100000005bc97790100000004eacafa010000000418fe7b01000000034731fc01000000034731fc010000000275657d010000000576a505010000000418fb76810000000275657d0100000001a398fe0100000001a3969401000000000000000,0x201000,5⟩,
  ⟨⟨[0,0,1,3,1,11,59],⟨[0],[]⟩⟩,[(27075,.height 6),(25350,.vote 2 3),(6881,.vote 3 4),(682,.successor 1),(18559,.both 2 3),(14302,.nested 3 4),(7151,.successor 4)],0x1000000176ba1d1d1000000164153edd100000014cf28cab10000000e8388f0710000000be70ea4f100000011d0307e6100000008e81ef001000000140a4b2c1100000011d041ad210000000b22324ab100000008e82787610000000ed81f7d9100000006ae1734010000000ed81f7d9100000006ae1734010000000b2215f1f100000004740f78010000000474021661000000000000000,0x1020,4⟩,
  ⟨⟨[0,0,1,3,1,11,63],⟨[0],[]⟩⟩,[(22485,.height 6),(39617,.vote 2 3),(37898,.vote 3 4)],0x1000000169db58701000000169db58701000000141a68780100000011971b69010000000f13ce5a010000000c90814b010000000a0d343c0100000011971b69010000000f13ce5a010000000c90814b010000000a0d343c010000000a0d343c010000000789e72d010000000a0d343c010000000789e72d010000000789e72d0100000005069a1e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,1,15,1],⟨[0],[]⟩⟩,[(12106,.height 6),(28367,.vote 2 3),(20459,.vote 3 4),(6995,.vote 4 5),(20376,.vote 5 6),(4372,.wait 4 5 4),(7324,.nested 5 6)],0x10000000e6e41e5810000000dee0560810000000cd3c8a5010000000b394f6481000000099ed62401000000077b8bca010000000669e3a301000000077b91be010000000669e997010000000558417001000000044699490100000004469949010000000334f1220100000002ac13c8c10000000111a0d401000000088d4d5781000000077ba481010000000669fbaa81000000055852d40100000003bdd8e401000000033501270100000003350e6e0100000002ac36b10100000002235ef401000000019a873701000000019a8737010000000111af7a010000000111a23301000000000000000,0xe018600000,6⟩,
  ⟨⟨[0,0,1,3,1,15,2],⟨[0],[]⟩⟩,[(10636,.height 6),(51369,.vote 0 1),(4657,.vote 2 3),(10974,.vote 3 4),(9496,.vote 5 6),(2593,.nested 0 1),(3841,.wait 4 5 4),(6434,.nested 5 6)],0x100000008d0efb5910000000ad0e2c15100000008c368ec31000000070b242eb10000000692ed625100000005f2acdd2100000004b21d707100000004b22c5901000000057a005a8100000003c1bb9d0100000003c1b7f38100000003c1b7f38100000002d14ae10100000002590cc23100000000f070bc01000000070f226ee10000000579e0f7c100000003c19dcbe100000003215aa9210000000259039a71000000025907868100000001689e1d8100000001689e1d8100000000f069690100000000f06645c1000000000000000,0x300018080a000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,3,1,15,3],⟨[0],[]⟩⟩,[(8779,.height 6),(20056,.vote 2 3),(33897,.vote 3 4),(16040,.vote 4 5),(12748,.vote 5 6),(3170,.wait 4 5 4),(5311,.nested 5 6)],0x100000009df0f87810000000a1a055681000000094d58948100000007d7b53e0100000006fa04d481000000056d275ac100000004a6b1148100000004d543808100000004a6c027410000000394506a810000000319d39ac10000000319d39ac100000002535d548100000001f00dfa6100000000c670c801000000056d24ac8100000003e041b48100000002b69c9ec100000002535ebc8100000001f0356b410000000129b9a6c10000000129b9a6c100000000c67bc48100000000c6673381000000000000000,0x388830180000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,5],⟨[0],[]⟩⟩,[(3598,.height 6),(34936,.vote 0 1),(3204,.vote 2 3),(28391,.vote 3 4),(14487,.vote 4 5),(13617,.vote 5 6),(664,.both 4 5),(1102,.nested 5 6)],0x1000000043162ab81000000044324c88100000003dd99b201000000037d258701000000030cedb7010000000264998701000000022c7e1701000000029f5cae81000000024b93b50100000001ff84458100000001a3b131010000000193ed8c01000000014943900100000000e0656e01000000008ed2800100000000fa72470100000000d1a3b701000000008006970100000000530cc581000000003ea2f101000000002b9e90010000000028c97701000000000000000,0x3df9fdfe7fbfe7ffbf3e0e46c0146007efe7feff9e3f389b8e203f79f8f379a630318100003efcffdff3c3e60de11006c7003ef3f1e6e698c0c6023000007bcfc78d8c42380301c0004700001038000000002,19⟩,
  ⟨⟨[0,0,1,3,1,15,7],⟨[0],[]⟩⟩,[(4004,.height 6),(36767,.vote 0 1),(3012,.vote 2 3),(29209,.vote 3 4),(13861,.vote 4 5),(10481,.vote 5 6),(1002,.both 4 5),(1663,.nested 5 6)],0x10000000483d073c100000004a8b467a1000000043841a3c100000003bcf1576100000003542cce81000000027ef183a100000002530f8fc1000000029f7f8ae100000002592f0de100000001f766b4a100000001ad6871e100000001959e5b61000000014dbb80c100000000f460acd10000000085f3fe01000000013c5cd68100000000c13395c1000000005e8676e10000000041d384c1000000003d8c8c41000000000000000,0xce0e468004200cf3e623a3800000670e41b0804300639608020000c72880300600180000c00002,8⟩,
  ⟨⟨[0,0,1,3,1,15,11,1],⟨[0],[]⟩⟩,[(17684,.height 7),(28626,.vote 2 3),(4559,.vote 5 6),(19110,.vote 6 7),(3529,.both 2 3),(2755,.wait 4 5 4),(9066,.nested 5 6),(11889,.nested 6 7),(2782,.slope 4 5)],0x10000000fc6c36581000000102784c3010000000e98d8f0010000000ca367eb610000000aecfb6d910000000d309d106100000009928af6110000000ca6731c910000000b711ce2c100000009367a307100000007f24c6e010000000a35ee10d1000000073daae121000000067a02b9f100000003e2cabf8100000007a324e05100000004ec1717e1000000054e434291000000033d0464c1000000033d02e911000000014b97b201000000092ef3036100000008a6d466e10000000727468a11000000063dfc5471000000085c19ca310000000591e7d0b100000006b46e93710000000624e432a100000004900d595100000003f1ab6fe1000000060738cae100000003e2d5bc01000000033d077cf1000000014b9b5b8100000004794719410000000254e2cd8100000002ca346621000000014b9f0501000000014b9dd541000000000000000,0xd90000004010000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,3,1,15,11,2],⟨[0],[]⟩⟩,[(17653,.height 7),(29608,.vote 2 3),(5684,.vote 5 6),(17001,.vote 6 7),(3633,.both 2 3),(2820,.both 4 5),(8976,.nested 5 6),(11835,.nested 6 7),(2790,.slope 4 5)],0x10000000e3811037100000010f11cd8110000000eb89d79b10000000bdd4941510000000b189ea0310000000d76039f7100000009cbe6f6210000000b6f949e710000000b93d6cba100000008af31fad1000000081adf95e10000000a7815185100000007746764410000000680791a4100000003e6b62a8100000007a39ff01100000004f1461861000000054c230a9100000003403828210000000340382821000000014ce89c010000000a2317bd5100000008910cacf10000000632dbcfd1000000085e54fea10000000597b781c10000000612ba4ce100000003e6abb3210000000606d6572100000003e6a7cf810000000340339441000000014ce4f2810000000477a7e92100000002577ce58100000002c699f8e1000000014cddea81000000014cddea81000000000000000,0x36400000080220000400000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,11,3],⟨[0],[]⟩⟩,[(16633,.height 7),(28748,.vote 2 3),(8986,.vote 5 6),(17373,.vote 6 7),(3414,.both 2 3),(3007,.both 4 5),(8434,.nested 5 6),(11141,.nested 6 7),(2265,.slope 4 5)],0x10000000dc03d69b10000000fafd7e0810000000e385667310000000b8828f8f10000000ad4b47ab10000000d0202dd9100000009c86ac1910000000b1f8e60510000000b40c9ba3100000008871dc29100000007fa9dd53100000009f9f79831000000075d87866100000006235d3f5100000003aec7518100000007684c724100000004df5f942100000004fd5efc2100000003119a28310000000311b59f71000000013a4138010000000815104f3100000005ebaf9ab10000000818fdfd91000000057c867d9100000005baa43e3100000003aeb9913100000005ae13543100000003aec3de610000000311ba3351000000013a44e181000000046a2c8c61000000026ad77d21000000029c672071000000013a3a1b61000000013a501461000000000000000,0x59004000020140000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,11,5],⟨[0],[]⟩⟩,[(5003,.height 7),(16876,.vote 2 3),(33155,.vote 3 4),(16922,.vote 4 5),(10637,.vote 5 6),(10108,.vote 6 7),(1434,.both 4 5),(2294,.nested 5 6),(3571,.both 6 7)],0x10000000681d5829100000006780c642100000005ebed4a41000000056148a29100000004c79f3a0100000003f2c0562100000003944c68e100000003b3e15c31000000034a04090100000002eb6a4671000000027dcbc301000000029e9ca401000000022b1c07a100000001ce9d0991000000011a0170a100000002257f07c100000001c3720c01000000012eb9ef1100000000e744ba2100000000e74de1e10000000060f550e1000000034c0365c100000002e2d4a5a1000000021077256100000001679502f1000000012a7127f100000001083c150100000000dc37bf61000000005816cee1000000010832b8c100000000580e7741000000005815ca41000000000000000,0x260000180da0110021000000012c80240008000100021955008000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,3,1,15,11,7],⟨[0],[]⟩⟩,[(4609,.height 7),(15024,.vote 0 1),(10237,.vote 2 3),(30928,.vote 3 4),(15142,.vote 4 5),(9385,.vote 5 6),(7735,.vote 6 7),(1363,.both 4 5),(2181,.nested 5 6),(3395,.both 6 7)],0x100000005ee33786100000005ef9b9cf1000000056e9c086100000004e0bd5581000000046125e581000000039afff3510000000345687fc10000000350540b2100000002fa99429100000002969737210000000240dc6e9100000002600f7e1100000001f6754ac100000001a2b1e06100000000fb3b64a100000001f847415100000001a2ae242100000001111542f100000000d15a4b1100000000d155b7310000000053be76e100000002be6d932100000001f66ea441000000011bc1ce8100000000fb39e62100000000d155b7310000000053be76e100000000fb333fa10000000053bcf8610000000053b94ee1000000000000000,0x100c0640020010000001880000001c64012000000000000000080000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,11,11],⟨[0],[]⟩⟩,[(11479,.height 7),(39808,.vote 2 3),(5959,.vote 3 4),(14953,.vote 5 6),(11100,.vote 6 7),(238,.both 2 3),(3474,.both 4 5),(5559,.nested 5 6),(7431,.nested 6 7)],0x10000000c403191010000000c79a571e10000000b3989244100000009e7c3d6b1000000089816eb8100000008e62bef010000000755c8cb0100000008541d6bc100000007776694e10000000689106f0100000005ab595961000000068068ce610000000537289ec10000000458962fb100000002a4acc28100000004ac9ce59100000003dbb0c28100000002e2c13ba1000000022c551031000000022c47549100000000e7a0e0010000000547a86f01000000042b15bb010000000355b5be61000000028045fec1000000021583ffb100000000d56b028100000002c767678100000002158a34c100000001402a382100000000d56ff9c100000000d564fd41000000000000000,0x6a218000006a003dac6301a806a0008000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,11,15],⟨[0],[]⟩⟩,[(3318,.height 7),(33027,.vote 0 1),(887,.vote 2 3),(29251,.vote 3 4),(13379,.vote 4 5),(10052,.vote 5 6),(5090,.vote 6 7),(981,.both 4 5),(1570,.nested 5 6),(2444,.both 6 7)],0x100000003fda915e10000000403772ac100000003a69982d1000000037dd5d511000000031cd7f90100000002987c0bb1000000025adc40e1000000023995615100000002062360b100000001d7e34991000000019506969100000001b5c375110000000169bc1aa1000000012d68bec100000000b4de4681000000016b097991000000012d67a0d100000000c49afa710000000096b8abc10000000096af8401000000003c4a17810000000169b3e2e100000000b4ddd4210000000096af8401000000003c4a178100000000b4d59c61000000003c49a521000000003c425221000000000000000,0x1c00698001c00d8401ce3a5000020000c0698007500d080200000d4020000100000000000c001ab00071e10000ea00640064801005000006a000000001a8000000000000000000001a40000000000000000000,10⟩,
  ⟨⟨[0,0,1,3,1,15,11,17],⟨[0],[]⟩⟩,[(9230,.height 6),(5710,.height 7),(38823,.vote 2 3),(36475,.vote 3 4),(5659,.vote 5 6),(4102,.nested 5 6)],0x10000000e311a76810000000e311a76810000000c85aaa2810000000ada3ace81000000092ecafa81000000094299c781000000077f6115810000000a13af2b81000000090b9ca1810000000890e62421000000072fcf3601000000077444d88100000005e4b98541000000040f248201000000030731b501000000053f9b9f81000000040f1985810000000403fd48810000000307288d4100000001ea17de010000000146ba94010000000773336881000000066b20de8100000005630e5481000000045afbca810000000495a9c3810000000370403d0100000001256d300100000001b818cb81000000012565dd01000000000000000,0x71ee6038e41e1dcd06030200000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,3,1,15,11,19],⟨[0],[]⟩⟩,[(9009,.height 6),(6039,.height 7),(38499,.vote 2 3),(36738,.vote 3 4),(5711,.vote 5 6),(4004,.nested 5 6)],0x10000000e5ae5ed010000000e5ae5ed010000000cac5f15010000000afdd83d01000000094f51650100000009439195010000000782439c010000000ac0ca5b0100000008f577af8100000008da3eb101000000072bb7d901000000076e8ac80100000005e1e6410100000004271952010000000315edae01000000055935940100000004271952010000000413607e010000000315edae01000000020654df0100000001598dea010000000643c66801000000044046a20100000004798db801000000035b2a4a01000000011e636e0100000001ad952501000000011e636e01000000000000000,0x1c76b81c641c3b680000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,11,21],⟨[0],[]⟩⟩,[(7034,.height 6),(3908,.height 7),(32297,.vote 2 3),(38223,.vote 3 4),(8958,.vote 4 5),(6455,.vote 5 6),(3126,.nested 5 6)],0x10000000ca5c1f7810000000ca5c1f7810000000b6cb45d810000000a33a6c38100000008fa99298100000007804af88100000006887df58100000007c61cfe8100000006fcde7081000000065ac28021000000055405740100000005ad76cac1000000045e0d504100000002e9645001000000022f0b3c01000000045e007f01000000037e661081000000030e9c82c1000000022f021441000000014f6d240100000000df9e1801000000041af430810000000351b5a281000000029ed2f50100000000df9e180100000000df96c501000000000000000,0x69818d6818d9a0808010000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,11,23],⟨[0],[]⟩⟩,[(6926,.height 6),(3848,.height 7),(31034,.vote 2 3),(39223,.vote 3 4),(9826,.vote 4 5),(6066,.vote 5 6),(3078,.nested 5 6)],0x10000000c788b42810000000c788b42810000000b444c20810000000a100cfe8100000008dbcddc81000000077412108100000006734f98810000000815a6528100000006e16730810000000673534201000000053f142001000000059725e6c1000000044ce2c84100000002ddf2a001000000022675f801000000044cd5f7010000000370aa708100000003029856c100000002266cd041000000014a46c80100000000dc2f30010000000344a9ca810000000294863d0100000000dc2f300100000000dc27dd01000000000000000,0x69818ca070edb0000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,11,27],⟨[0],[]⟩⟩,[(7713,.height 6),(6384,.height 7),(37259,.vote 2 3),(40449,.vote 3 4),(4767,.vote 5 6),(3428,.nested 5 6)],0x10000000d99ec12010000000d99ec12010000000c069a8f010000000a73490c0100000008dff789010000000884e1aa0100000006ed0fcf010000000b94d5cd810000000a01844a81000000086e32c78100000006dae1448100000006c506c9010000000560149c81000000040d7e250100000002fb1b39810000000503831a01000000040d7e250100000003d245030100000002fb1b39810000000223f17001000000016d4ba00100000003d4c2380100000002df91aa0100000000f5308e01000000016fc8d50100000000f5308e01000000000000000,0x18ed7031ac071b60404004000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,11,31],⟨[0],[]⟩⟩,[(6150,.height 6),(6244,.height 7),(36391,.vote 2 3),(44769,.vote 3 4),(3712,.vote 5 6),(2733,.nested 5 6)],0x10000000c176c96c10000000c176c96c10000000ab4d438c100000009523bdac100000007efa37cc1000000077c96d9c100000005fecec4410000000a1297ef2100000008afff9121000000074d67332100000005eaced5210000000611e760a1000000049bc2bce100000003b44e1d0100000002b302318100000004d042dcc100000003b43da24100000003c7563ea100000002b2f475e10000000217ed4401000000016548d801000000024a86258100000000c385b60100000000c37ab981000000000000000,0xc6cc063580e34d0400000200000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,11,47],⟨[0],[]⟩⟩,[(1420,.height 6),(2645,.height 7),(4355,.vote 0 1),(11932,.vote 2 3),(36116,.vote 3 4),(20785,.vote 4 5),(15642,.vote 5 6),(5692,.vote 6 7),(91,.both 2 3),(1323,.both 4 5)],0x10000000562517221000000055f8c843100000004ee69c1010000000473c5266100000003ff7b7b6100000003676c899100000003162431a1000000035230b9c10000000306eb2f9100000002b4e8bbe100000002694137d10000000273ab3bd100000002226973e10000000245852651000000017ff304010000000168042091000000013f5c2ca100000000c5839ad1000000009ce236e10000000122c4c6d10000000097591e0100000000cb265b51000000005140c8010000000051444de1000000000000000,0x1024810e2020011030102100880000001000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,11,63],⟨[0],[]⟩⟩,[(1433,.height 6),(7403,.height 7),(26635,.vote 2 3),(53620,.vote 3 4),(3852,.vote 4 5),(4476,.vote 5 6),(2580,.slope 6 7)],0x100000008fd10440100000008fd1044010000000800437801000000070376ac010000000606a9e00100000004d2c2a201000000040d104801000000065e27560100000005615a8a0100000004648dbe010000000367c0f2010000000367c0f201000000026af42601000000026af42601000000016e275a010000000320246d0100000002b1ef89010000000227f2d401000000019df61f01000000019df61f010000000113f96a0100000000e5a02e01000000000000000,0x202300800604120102000b474a001000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,11,75],⟨[0],[]⟩⟩,[(29411,.height 7),(23532,.vote 5 6),(5263,.wait 4 5 4),(23528,.nested 5 6),(9070,.successor 6),(9196,.slope 4 5)],0x100000016e202eb4100000018b8dc0221000000157d872741000000149fa25fb100000011d3faf76100000015ba224f61000000106a21e6510000001032da3d010000000ece5e79010000000df87a9d010000000c4cb2e5010000000fa44255010000000c4cb2e5010000000bf190e061000000059d94050100000011d59a10c10000000d13c759a10000000ce6add70100000009dc47d20100000009dc666351000000048bebde01000000083ac0b6a100000004e333b2810000000503412f01000000035780ca010000000357993e41000000000000000,0x9000000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,3,1,15,11,79],⟨[0],[]⟩⟩,[(28962,.height 7),(24700,.vote 5 6),(5211,.wait 4 5 4),(23169,.nested 5 6),(8933,.successor 6),(9025,.slope 4 5)],0x10000001689253f410000001858aa49b1000000152a0a4851000000145091d4210000001190230ce100000015672745a1000000102c84b0710000000ff3f52a010000000e94dbe0a10000000dc23666c10000000c1ce5f4c10000000f677bdc410000000c1ce076810000000bc2f387e10000000587a9ab01000000126cc942610000000ce52def010000000d98250da100000009b5d152e100000009b5c8ef11000000047a118e0100000004d4aaeb01000000034a95e781000000034a8f3141000000000000000,0x48000000000000,4⟩,
  ⟨⟨[0,0,1,3,1,15,11,91],⟨[0],[]⟩⟩,[(36591,.height 7),(21591,.vote 5 6),(10455,.wait 2 3 2),(20909,.nested 5 6),(10455,.successor 6)],0x10000002204792ae100000022ec9448510000001ef1c280710000001a49eb7f41000000175e29b7410000001fc41a6b01000000175e32df010000001f18b3b9610000001c05fd0ef1000000175e260dc100000014726445c10000001cd854f98100000014726d6d810000000baf196f8100000008c353fe010000001cb9107a410000001379115e4100000016747c8e610000000e9acd7be100000008c345580100000005d78390010000000b51a5aa8100000005d7873981000000000000000,0x480000,4⟩,
  ⟨⟨[0,0,1,3,1,15,11,95],⟨[0],[]⟩⟩,[(35785,.height 7),(33543,.vote 5 6),(20448,.nested 5 6),(10224,.successor 6)],0x100000021b554e30100000021fe7597010000001dfea46c010000001d2342500100000019237125010000001c90f9950100000016da6432010000001eda0688010000001b235611010000001a47f3f501000000164822ca0100000019b5ab3a0100000013ff15d7010000000b6d396c010000000891eb110100000019235f9101000000130b49bb0100000013ff0ada810000000e487577810000000891eb110100000005b69cb60100000005b68e1001000000000000000,0x4800000,4⟩,
  ⟨⟨[0,0,1,3,1,15,11,111],⟨[0],[]⟩⟩,[(24591,.height 7),(51920,.vote 5 6),(11745,.wait 4 5 4),(11745,.nested 5 6)],0x100000012fa6635c10000001438e87f010000001198df95e1000000116edeb7810000000fff57cd8100000010df616c610000000e561288110000000d3c4094010000000bdab9f4210000000bb0b915c10000000a41322bc10000000ae935a5410000000925acfe810000000b524652a1000000059e9bb101000000133a5196710000000f265a97610000000bfa3caa4100000008e6ad10810000000a75c069b1000000057f1bba0100000002df17cdc1000000000000000,0x3000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,15,11,127],⟨[0],[]⟩⟩,[(27626,.height 7),(72374,.vote 5 6)],0x10000001bc979ce010000001bc979ce0100000018b316f00100000018b316f001000000159cb41201000000159cb41201000000128651340100000018b316f001000000159cb41201000000159cb41201000000128651340100000012865134010000000f6fee56010000000c598b78010000000943289a010000000f6fee56010000000c598b78010000000c598b78010000000943289a010000000943289a01000000062cc5bc01000000000000000,0x4000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,15,1],⟨[0],[]⟩⟩,[(14149,.height 7),(23598,.vote 2 3),(5929,.vote 3 4),(9870,.vote 5 6),(25542,.vote 6 7),(4276,.wait 4 5 4),(7163,.nested 5 6),(9472,.nested 6 7)],0x100000010350a5601000000100d389c010000000ec7a3a6810000000cf82199d10000000aff9415810000000a55f2ca8100000008e2d4aae10000000b8b66a4410000000a2d2ee14100000008cef71e410000000770bf5b410000000770bf5b410000000645c37081000000053a1b56410000000322dc3a0100000004b45cc541000000029d1a96a1000000029d0e7b41000000010b9ebe010000000a75214101000000098d89f0810000000843d742d100000006d1191d81000000062777d281000000053a2911e100000006514cee410000000578e48a4100000004a07c264100000003c813c24100000003c813c2410000000322e73681000000029d0e7b41000000010b9ebe01000000029d1c36e1000000010ba9ba81000000010ba00b01000000000000000,0x3880000010000000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,15,2],⟨[0],[]⟩⟩,[(11844,.height 7),(4507,.vote 0 1),(33853,.vote 2 3),(6529,.vote 3 4),(8247,.vote 5 6),(17549,.vote 6 7),(3687,.both 4 5),(5899,.nested 5 6),(7886,.nested 6 7)],0x10000000cf75290210000000e00f99aa10000000c7d76aed10000000a79a2b8a100000009576d8c7100000008afcbd15100000007851eea1100000008c27664f100000008824dd57100000006efb716f1000000063ebf2271000000063ebf2271000000054ee9ffe1000000046c6da1f100000002a776df0100000003fb2195e100000002362d9c51000000023632303100000000e27a8401000000092357c4a10000000811121ad100000005cd837c710000000525e1c151000000046c721c1100000004872683710000000326125471000000032612547100000002a77a73e100000002363b57f100000000e281d70100000002362d829100000000e276c5e100000000e27a6f61000000000000000,0x38c00000080188000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,3,1,15,15,3],⟨[0],[]⟩⟩,[(9805,.height 7),(22928,.vote 0 1),(23513,.vote 2 3),(6798,.vote 3 4),(7190,.vote 5 6),(15302,.vote 6 7),(3052,.both 4 5),(4884,.nested 5 6),(6528,.nested 6 7)],0x10000000ae9d1b7a10000000b3a5e00210000000a56f424e100000008abefd22100000007bbafff610000000730efc0410000000639adc341000000074070f0c1000000070b4fddc100000005be080ac1000000052b84b7c1000000052b84b7c10000000464f8ff8100000003a96fec6100000002327a2401000000034bc55c8100000001d4cd386100000001d4bae8e100000000bb82ee0100000006ad657ee100000004cda447610000000442e4084100000003a963824100000003bf82aec1000000029b3a76c1000000029b3a76c1000000023270358100000001d4a8996100000000bb74480100000001d4c0ce4100000000bb87a58100000000bb78ff81000000000000000,0x1c60000000818800000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,15,5],⟨[0],[]⟩⟩,[(3919,.height 7),(12656,.vote 0 1),(13019,.vote 2 3),(31061,.vote 3 4),(16243,.vote 4 5),(9652,.vote 5 6),(7667,.vote 6 7),(1220,.both 4 5),(1952,.nested 5 6),(2610,.nested 6 7)],0x1000000055980eb81000000054b09de4100000004dd7b0481000000047d75b1c100000003f81a440100000002d1055f4100000002ed6368810000000301f8738100000002ab6adbc10000000270ddd8410000000210fab9c100000001eba49ec100000001c19e96810000000176a9c1e100000000e0ca63010000000176a6d3e100000000bb4d47a100000000bb4d47a1000000004ae6ce0100000002e18044c10000000281983e0100000001c1c83081000000014542a041000000010ad2e8c100000000e0ea2c8100000000bb68bee1000000004afcc70100000000e0d1db81000000004af09e81000000004af09e81000000000000000,0x13c00002136400e20084080000f1802000200001cba801c600880000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,1,15,15,7],⟨[0],[]⟩⟩,[(4057,.height 7),(36807,.vote 0 1),(4061,.vote 2 3),(26060,.vote 3 4),(11444,.vote 4 5),(5864,.vote 5 6),(5721,.vote 6 7),(1263,.both 4 5),(2021,.nested 5 6),(2701,.nested 6 7)],0x10000000563c190e1000000057abe98b100000005095426e1000000047f4834f1000000041bdf9e8100000002ea6d24910000000307c7baa1000000030019e3f100000002c37bb3b100000002603a27f100000002239bf7b100000001fcf89c3100000001d176e4e10000000183e391d100000000e8badb810000000183f4402100000000c1fbad5100000000c1f71971000000004d9748010000000297eb368100000001d16a9aa100000001140a7bb100000000e8b10ce100000000c1e95dd1000000004d8c4b8100000000e8c5b821000000004d9875e1000000004d94cc61000000000000000,0x4044d00000000000000045a0000000000000000000834800000000000005000000000000000000200000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,15,11],⟨[0],[]⟩⟩,[(3542,.height 7),(33528,.vote 0 1),(2100,.vote 2 3),(28534,.vote 3 4),(12746,.vote 4 5),(8639,.vote 5 6),(5685,.vote 6 7),(1103,.both 4 5),(1764,.nested 5 6),(2358,.nested 6 7)],0x10000000485a20a6100000004a1d884c1000000043ed3e9f100000003dc45cfb100000003749da68100000002cf23731100000002a54d54210000000289a03a310000000247ec28b100000002022463b100000001bc5c9eb100000001de17dfb10000000196623c610000000152b6e2b100000000cb37ed0100000001529e006100000000a94e5af100000000a960aa710000000043bfc001000000019e44931100000001964e542100000000f0f8bfb100000000cb22fc6100000000a95782b10000000043b86d0100000000cb250d210000000043b222610000000043c0c861000000000000000,0x45200130000420000000000ea004000200008000000000000015a002000020000004000014000000028000000000000380000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,3,1,15,15,15],⟨[0],[]⟩⟩,[(3156,.height 7),(30895,.vote 0 1),(2338,.vote 2 3),(29728,.vote 3 4),(14202,.vote 4 5),(9293,.vote 5 6),(6484,.vote 6 7),(824,.both 4 5),(1318,.nested 5 6),(1762,.nested 6 7)],0x10000000421ae680100000004375a088100000003deca62010000000382c390810000000326bcbf01000000026a1d7d81000000026eaf1c01000000027a381681000000023780028100000001f4c7ee8100000001b20fda8100000001b20fda8100000001871b02010000000145f2558100000000d224630100000001217124c100000000a2f0990100000000a2f9c0c1000000004fc3ec01000000012f9f6c010000000097cf3e01000000007e88878100000000329c8b010000000097c9cb01000000003296280100000000329d7b01000000000000000,0x31f0d0da80c460028401800800a40080000023c24b680319000004000000000000011e1855a00031800000c8008004400800c0000070000000001c0000000000000000000044000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,1,15,15,17],⟨[0],[]⟩⟩,[(1295,.height 6),(8618,.height 7),(29558,.vote 2 3),(43316,.vote 3 4),(7784,.vote 4 5),(1519,.vote 5 6),(2832,.nested 5 6),(5078,.slope 6 7)],0x1000000087eebc901000000087eebc90100000007634ece010000000647b1d301000000052c14d801000000035a29f10100000002f4dae20100000003dddb5201000000032786130100000002eb69e40100000001fd60640100000001fd606401000000011e880d010000000053f89500ffffffff8961ca01000000032a3de00100000001fa66ac01000000012fd7340100000000ca8f78010000000500bca701000000044a676801000000039412290100000002ddbcea0100000002ddbcea01000000023ba9370100000000ca9e1e0100000000ca8f7801000000000000000,0x7d8390e8200f461807a381c0000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,15,19],⟨[0],[]⟩⟩,[(1495,.height 6),(8096,.height 7),(28505,.vote 2 3),(43746,.vote 3 4),(9137,.vote 4 5),(1610,.vote 5 6),(2740,.nested 5 6),(4671,.slope 6 7)],0x10000000860ec57810000000860ec5781000000074e85c281000000063c1f2d810000000529b898810000000366f034810000000304eb6e810000000458acf8810000000335f17b010000000321dbe101000000020f754c01000000020f754c010000000137d9fc010000000073df1600ffffffffafdcdd01000000030feb980100000001e9f33f010000000125f8590100000000c3fae601000000042cbfda8100000002cbed968100000002cbed9681000000022f1d8b8100000000c4098c0100000000c3fae601000000000000000,0x1f60e43a0803a30c01e830d04000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,15,21],⟨[0],[]⟩⟩,[(1434,.height 6),(6627,.height 7),(27474,.vote 2 3),(45356,.vote 3 4),(11351,.vote 4 5),(1707,.vote 5 6),(2303,.nested 5 6),(3748,.slope 6 7)],0x100000007335c546100000007335c5461000000064cbbcd6100000005661b4661000000047f7abf61000000038024d78100000002b239b1610000000398da38610000000304981e61000000029648385100000001d4b8ad0100000001f5ab6de1000000011f83d221000000007acb8c00ffffffffd60eb2010000000292ea4041000000019bd38d2100000000f71b470100000000a4bcda0100000002fd207f610000000268de656100000001e51536a100000000a4bcda0100000000a4b93081000000000000000,0x7b5238341007b061b041ec1c8d89000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,15,23],⟨[0],[]⟩⟩,[(1417,.height 6),(6527,.height 7),(26599,.vote 2 3),(45786,.vote 3 4),(11936,.vote 4 5),(1776,.vote 5 6),(2270,.nested 5 6),(3690,.slope 6 7)],0x1000000071d2d5041000000071d2d50410000000639e5b84100000005569e204100000004735688410000000377b4328100000002acc7584100000003e139bf4100000002fdf2274100000002b1b4f10100000001ce6d590100000001eee48141000000011bd967c100000000797aa200ffffffffd7250401000000028968c7810000000195df32c100000000f3806d0100000000a2559e010000000263f7354100000001e216eac100000000a2559e0100000000a25cf101000000000000000,0x1eda4706d008081ec186820f60e0d8200000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,3,1,15,15,27],⟨[0],[]⟩⟩,[(1895,.height 6),(5857,.height 7),(23122,.vote 2 3),(47549,.vote 3 4),(14094,.vote 4 5),(2180,.vote 5 6),(2215,.nested 5 6),(3088,.slope 6 7)],0x1000000073f47c841000000073f47c84100000006617e70410000000583b5184100000004a5ebc04100000003398a804100000002ea59104100000004c59e11e100000003e7d4b9e1000000030a0b61e1000000022c4209e1000000020c918d01000000015e507b2100000000bfe3890100000000217956010000000279bcf041000000018c173b2100000000edaa4901000000009e7186010000000259ec684100000001db339c81000000009e62e001000000009e6ddc81000000000000000,0xf76cee1bd08c0403b7231b0080802ed918d08000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,15,31],⟨[0],[]⟩⟩,[(3176,.height 6),(3546,.height 7),(22090,.vote 2 3),(45996,.vote 3 4),(16717,.vote 4 5),(5409,.vote 5 6),(1920,.nested 5 6),(1145,.slope 6 7)],0x100000007240cf50100000007240cf5010000000663bb8f0100000005a36a290100000004e318c301000000040e2ded01000000036275f70100000004fe9aff81000000043e499981000000037df8338100000002bda6cd8100000002bda6cd81000000020b1107810000000181c0710100000000f85d8b01000000022566f901000000015764ef8100000000ce145901000000008962e601000000019c1a0c01000000008962e6010000000089544001000000000000000,0xcf669b2a0000d34d48002e34d8a000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,15,47],⟨[0],[]⟩⟩,[(10,.height 6),(2869,.height 7),(27860,.vote 0 1),(2844,.vote 2 3),(33141,.vote 3 4),(21734,.vote 4 5),(7355,.vote 5 6),(4177,.vote 6 7),(9,.both 4 5)],0x1000000042ce55121000000042de0d1d100000003db873d21000000038923f7d10000000336c0b28100000002e40820f10000000291fa27e10000000334d8ae5100000002e37a9a5100000002915e1851000000023f419651000000023f41965100000001ed29eca1000000014a8fcbe10000000148e73801000000019a0326e100000000f5c567a100000000a5456b4100000000a42a5e0100000000016803410000000000927c0100000000008d86a1000000000000000,0x800e20440300311800060000000f0000000000000000000400000c22381000000000000000000000,10⟩,
  ⟨⟨[0,0,1,3,1,15,15,63],⟨[0],[]⟩⟩,[(196,.height 6),(5457,.height 7),(44859,.vote 0 1),(4860,.vote 2 3),(37387,.vote 3 4),(1978,.vote 4 5),(2632,.vote 5 6),(2630,.slope 6 7)],0x10000000517482301000000052df83e01000000048c3c6f0100000003ea80a0010000000348c4d101000000028abd5b0100000002054d3301000000037eed900100000002f3e1dc010000000252260d0100000001b06a3e0100000001b06a3e01000000010eae6f01000000010eae6f01000000006cf2a001000000019467d50100000000f2a4b30100000000f2a4b30100000000a1c3220100000000a1b47c01000000000000000,0x7b41d8c0010000007683a400100000000040000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,1,15,15,79],⟨[0],[]⟩⟩,[(15795,.height 7),(34411,.vote 2 3),(24522,.vote 5 6),(3134,.wait 4 5 4),(12636,.nested 5 6),(4885,.successor 6),(4616,.slope 4 5)],0x10000000c751820a10000000d4a69ba610000000b8eecc9a10000000b1bdae48100000009a64093c100000009a64093c100000008eb73a521000000094f935001000000086967f90100000007833ca201000000069d114b01000000069d114b01000000069d09f801000000066b990ac100000003046b420100000007362465c1000000054bc46a81000000054bb18aa1000000027046740100000002d092df0100000001cc56ae0100000001cc479481000000000000000,0x1a800000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,15,95],⟨[0],[]⟩⟩,[(18447,.height 7),(43775,.vote 2 3),(21967,.vote 5 6),(10541,.nested 5 6),(5270,.successor 6)],0x10000001324b992410000001324b992410000001114f3b5410000000f052dd8410000000cf567fb410000000cf567fb410000000bc7cde60100000011abbe00c10000000f9bf823c10000000d8c3246c10000000b7c6c69c10000000b7c6c69c10000000a4ed2548100000005e3ea9c81000000046aef0b0100000009d13fb941000000075cee6b61000000046afdb10100000002f1fe760100000002f1f37981000000000000000,0x4800000000000,4⟩,
  ⟨⟨[0,0,1,3,1,15,15,111],⟨[0],[]⟩⟩,[(12205,.height 7),(46398,.vote 2 3),(3025,.vote 3 4),(26715,.vote 5 6),(5829,.wait 4 5 4),(5829,.nested 5 6)],0x10000000abc5137b10000000b53717f510000000a05e5ffb1000000098e7ee781000000085512822100000007f0a2c381000000071d8ae251000000073a3b0ec10000000683cfd6c100000005cd649ec10000000516f966c10000000516f966c1000000048a3f6681000000059e76af2100000002ca0687010000000784df8ee1000000046af2b4810000000530ffe17100000002ba602e01000000016cd2ecc1000000000000000,0x100800000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,15,15,127],⟨[0],[]⟩⟩,[(14114,.height 7),(40934,.vote 2 3),(44953,.vote 5 6)],0x10000000fc60c3c010000000fc60c3c010000000e323e36010000000c9e7030010000000b0aa22a010000000b0aa22a010000000976d424010000000e323e36010000000c9e7030010000000b0aa22a010000000976d424010000000976d4240100000007e3061e01000000064f38180100000004bb6a1201000000064f38180100000004bb6a120100000004bb6a120100000003279c0c01000000000000000,0x1000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,3,1,15,17],⟨[0],[]⟩⟩,[(751,.height 5),(20058,.height 6),(69537,.vote 3 4),(9654,.slope 5 6)],0x10000000c0c2775010000000c0c27750100000009b8cdca010000000ae276f601000000088f1d4b0100000005121a740100000003e869f501000000051221c70100000003e871480100000003e871480100000002bec0c90100000002bec0c9010000000195104a01000000037cfb8401000000025352580100000005d0727b0100000004a6c1fc0100000004a6c1fc01000000037d117d01000000037d117d01000000025360fe01000000000000000,0x783003000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,19],⟨[0],[]⟩⟩,[(665,.height 5),(19263,.height 6),(523,.vote 2 3),(70249,.vote 3 4),(9299,.slope 5 6)],0x10000000baebde2010000000baebde201000000097498da010000000a64c7ab01000000082aa2a30100000004d36b170100000003b65893010000000606ef748100000003ccca6c8100000004d36b17010000000299460f010000000299460f01000000017c338b010000000357378c01000000023a250801000000048abbe9810000000357378c010000000357378c01000000023a250801000000000000000,0xf06006000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,21],⟨[0],[]⟩⟩,[(333,.height 5),(19117,.height 6),(970,.vote 2 3),(70188,.vote 3 4),(9392,.slope 5 6)],0x10000000c3ff79e010000000c4dd7dd010000000a215fcf0100000009f7bf120100000007cb470401000000059ecef601000000037256e801000000059ecef601000000048892ef01000000037256e801000000025c1ae101000000037256e8010000000145deda010000000342b41501000000022c780e010000000458f01c010000000342b41501000000022c780e01000000000000000,0x1e0c06000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,23],⟨[0],[]⟩⟩,[(18919,.height 6),(3187,.vote 2 3),(68435,.vote 3 4),(9459,.slope 5 6)],0x10000000bfc3f31010000000c29d655810000000a0c8f70810000000983ca03010000000766831e0100000005493c3901000000032bf554010000000657dc0201000000043a951d01000000043a951d01000000021d4e3801000000032bf55401000000010eae6f01000000032bf55401000000021d4e3801000000032bdf5b01000000021d3f9201000000000000000,0x1e0c06000000000000,7⟩,
  ⟨⟨[0,0,1,3,1,15,27],⟨[0],[]⟩⟩,[(472,.height 5),(16903,.height 6),(15965,.vote 2 3),(49757,.vote 3 4),(8687,.both 2 3),(8216,.slope 5 6)],0x10000000a2fd614910000000b3aa40ac1000000096e12b02100000006291888310000000542cc316100000007ebcd4f91000000032d219f01000000064da17a91000000058bde16210000000246e3ee310000000160979761000000054bdfc7f1000000013c07520100000002e99c770100000001f112fa0100000004ff4e5c6100000001f121a001000000000000000,0x3000000000000,5⟩,
  ⟨⟨[0,0,1,3,1,15,31],⟨[0],[]⟩⟩,[(16668,.height 6),(19304,.vote 2 3),(55693,.vote 3 4),(8334,.slope 5 6)],0x10000000c1bb082010000000c1bb082010000000a3ed06e010000000861f05a01000000068510460100000004a830320100000002cb501e010000000861f05a01000000068510460100000004a830320100000002cb501e0100000002cb501e0100000000ee700a0100000002cb501e0100000001dce0140100000001dce01401000000000000000,0x700000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,15,47],⟨[0],[]⟩⟩,[(6821,.height 6),(21053,.vote 2 3),(45567,.vote 3 4),(23302,.vote 4 5),(3258,.wait 4 5 4)],0x100000007224857410000000710cbc5c10000000656638f81000000058a7ec7c100000004be9a0001000000038cc0a1810000000326d070810000000326c7a50100000002c0d77401000000025ae7430100000001f4f7120100000001f4f71201000000018f06e10100000002e6c3b66100000001864cfe0100000000cbe92d81000000000000000,0x400000000000000,6⟩,
  ⟨⟨[0,0,1,3,1,15,63],⟨[0],[]⟩⟩,[(18652,.height 6),(11312,.vote 2 3),(70035,.vote 3 4)],0x100000011f0be300100000012928ff801000000107ceca4010000000e97774c010000000c81d3f8010000000a6c30a40100000008568d50010000000dc57788010000000c51a5fc010000000a6c30a40100000008568d500100000008568d50010000000640e9fc010000000640e9fc01000000042b46a801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,1,17],⟨[0],[]⟩⟩,[(37867,.height 5),(10904,.vote 3 4),(4434,.gap 2 4),(13086,.nested 2 4),(16633,.nested 3 4),(17076,.successor 4)],0x10000001fc15020410000001b0d5dfb61000000198f1943a100000014e9655c410000001043bf30810000000f7d8b718100000006f872d901000000198f444b4100000014e994f7c10000000f7d9842c10000000b9e31bce10000000b9e3650c100000004a5abaa010000000f7da33f410000000b9e3ae4a100000006f886fd4100000004a5af538100000004a5b2fd01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,1,19],⟨[0],[]⟩⟩,[(38111,.height 5),(10207,.vote 3 4),(5203,.gap 2 4),(12545,.nested 2 4),(16707,.nested 3 4),(17227,.successor 4)],0x10000001fe59a49810000001b30952e0100000019ac50350100000015014cbec1000000105657ee810000000f8f42f74100000007006e4e010000001b6c92ec01000000150176dc010000001056727b610000000bab7658210000000bab7f7fe100000004aafdf8010000000bab7aec0100000004aafa4e8100000004ab01a181000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,1,21],⟨[0],[]⟩⟩,[(39926,.height 5),(25852,.vote 3 4),(22815,.nested 3 4),(11407,.successor 4)],0x10000001fdf2c2b410000001c0c166ac1000000197f5689010000001caf406fc1000000164f6acd810000000cbfab4481000000098fbf89010000001b9f6826c1000000153f8bcdc1000000153f8a95410000000fefa86521000000098fce2f01000000065fdeca01000000098fc8b0c1000000065fdb2081000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,3,1,23],⟨[0],[]⟩⟩,[(39559,.height 5),(26533,.vote 3 4),(22605,.nested 3 4),(11303,.successor 4)],0x10000001f944906c10000001bca27c14100000019436d9f010000001c6bdc3d41000000161b00d5810000000ca1b6cf8100000009794a06010000001bca0b30c1000000150d6cfe41000000161ae648a10000000fca1233e100000009793b60010000000650d240010000000650d5e981000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,3,1,27],⟨[0],[]⟩⟩,[(35976,.height 5),(8432,.vote 2 4),(19616,.vote 3 4),(23984,.gap 2 4),(11992,.successor 4)],0x10000001acde0a0010000001976c8980100000016c898880100000010152060010000000d66f0500100000012c3507001000000080a903001000000157180800100000011de95c0010000000ab8c04001000000080a9030010000000d66f05001000000055c602001000000055c602001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,1,31],⟨[0],[]⟩⟩,[(31289,.height 5),(68711,.vote 3 4)],0x1000000187a4c5d01000000187a4c5d0100000014fb1ce20100000014fb1ce201000000117bed67010000000dfcbdec010000000a7d8e7101000000117bed67010000000dfcbdec010000000dfcbdec010000000a7d8e71010000000a7d8e710100000006fe5ef601000000000000000,0x10000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,3,2],⟨[0],[1]⟩⟩,[(1522,.height 0),(64164,.vote 0 1),(783,.vote 1 2),(20223,.vote 3 4),(1934,.nested 3 4),(10165,.late 1 5),(1208,.slope 2 3)],0x1000000052ab8f18100000005013a83a10000000415bb850100000004e599a18100000003f32bdd01000000026139ea0100000001d6fb4a010000000022a6faa10000000022a5a101000000004535490100000000451f5001000000000000000,0x642c306,7⟩,
  ⟨⟨[0,0,1,3,3,1],⟨[0],[]⟩⟩,[(7776,.height 5),(49068,.vote 0 1),(13085,.vote 3 4),(20064,.vote 4 5),(3421,.nested 3 4),(4448,.nested 4 5),(2138,.slope 2 3)],0x100000004ef7a514100000004afd941410000000409a8b30100000004531479c100000003aa6e0981000000030dfd358100000001f74102010000000186fa06e10000000186fa06e10000000186f5730100000000be6e000100000001f5c25141000000016f27b30100000001b89379c1000000016f2409810000000131ea3581000000007a650201000000003d2ed781000000007a5a0581000000007a565c01000000000000000,0x590c002f20000,6⟩,
  ⟨⟨[0,0,1,3,3,2],⟨[0],[1]⟩⟩,[(5538,.height 2),(41830,.vote 0 1),(8778,.vote 3 4),(9220,.vote 4 5),(8065,.nested 0 1),(4565,.nested 3 4),(8149,.nested 4 5),(13771,.late 1 6),(84,.slope 2 3)],0x1000000096ca4b8010000000e578a9e010000000aa84be8a100000006e941b001000000078a16c881000000064869d86100000003c5098f8100000005a1a23a410000000324405de100000003243bca010000000141b184010000000950c48e0100000006425e9aa100000003c5023c8100000003242e0e610000000141a68781000000031e3e47e10000000141b52d810000000141b18401000000000000000,0x1220,5⟩,
  ⟨⟨[0,0,1,3,3,3],⟨[0],[1]⟩⟩,[(39711,.vote 0 1),(7455,.vote 3 4),(5055,.vote 4 5),(5986,.nested 0 1),(5256,.both 2 3),(8410,.nested 3 4),(11242,.nested 4 5),(16885,.late 1 6)],0x10000000972aee7c10000000c9e8d9aa10000000ab587838100000006eceea8c1000000078e5c3741000000064e63fc0100000003c8a8130100000005acf4068100000003273976810000000327304ec10000000142e52201000000064e5775c100000003c89e0e0100000003272727010000000142ddcf0100000003272cf0410000000142e270010000000142db1d01000000000000000,0x290,4⟩,
  ⟨⟨[0,0,1,3,3,5],⟨[0],[1]⟩⟩,[(56453,.vote 0 1),(14032,.vote 3 4),(9865,.vote 4 5),(235,.successor 2),(3050,.nested 3 4),(6393,.both 4 5),(9971,.late 1 6)],0x1000000068adf65c100000005e4288ba1000000058a22ae91000000061dc31ea1000000051d073e2100000002fba034f1000000028e8671e100000002d7398941000000022168fa81000000014744e65100000000da2cd0a10000000322264471000000028e80cc4100000000da2cd0a100000000da272b01000000000000000,0x1408090000,5⟩,
  ⟨⟨[0,0,1,3,3,7],⟨[0],[1]⟩⟩,[(51678,.vote 0 1),(9698,.vote 3 4),(7783,.vote 4 5),(7552,.nested 0 1),(246,.successor 2),(3795,.nested 3 4),(6706,.both 4 5),(1339,.late 1 5),(11203,.late 1 6)],0x10000000678a089c100000009760dc48100000006e42252a100000005d4e0d741000000065c902ec100000003b5e850e1000000032e491fc10000000388c0fa4100000002a69be53100000001971ed5a1000000010f729741000000032e386901000000010f63f141000000010f708681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,3,11],⟨[0],[1]⟩⟩,[(73565,.vote 0 1),(2904,.successor 3),(5064,.both 4 5),(13031,.late 1 6),(5436,.slope 2 3)],0x100000005bf5e050100000004f710456100000004a847c2810000000488511d01000000040cc14e810000000577ad12010000000309956d0100000001d27ee18100000001d27ee181000000030991b0c10000000137013f010000000309a4004100000001370fe50100000001370ce801000000000000000,0x80,5⟩,
  ⟨⟨[0,0,1,3,3,15],⟨[0],[1]⟩⟩,[(75488,.vote 0 1),(962,.vote 2 3),(7174,.nested 0 1),(5145,.late 1 5),(9202,.late 1 6),(2029,.slope 4 5)],0x1000000064b5bfd71000000093cf5b361000000067de58e8100000004f772b90100000004f77a0c0100000004f77a0c0100000003710d5101000000035e2b55010000000267a9dd010000000267a9dd01000000019a713e01000000019a7fe401000000000000000,0x4002,5⟩,
  ⟨⟨[0,0,1,3,3,19],⟨[0],[1]⟩⟩,[(4323,.height 2),(4900,.vote 3 4),(17291,.gap 2 4),(17291,.nested 3 4),(17291,.successor 4),(38905,.late 1 6)],0x10000001a923079410000001aa68bc4810000001a922dba2100000010e8a9d14100000010e8a7fc81000000101a8b1801000000073f24fe0100000015bd697bc10000000c13e3be210000000c13e8520100000004d4c354010000000c13e3be2100000004d4bfaa8100000004d4c35401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,3,23],⟨[0],[1]⟩⟩,[(15543,.vote 3 4),(7326,.nested 0 1),(23733,.nested 3 4),(11866,.successor 4),(41532,.late 1 6)],0x10000001b89b24a410000001cba7cf4c10000001a85e4e4010000001838f5adc100000017352847810000000d42eec88100000009f2322c01000000161a5ca6410000001093c5f1e100000009f240d20100000006a1808c0100000006a1843581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,3,27],⟨[0],[1]⟩⟩,[(12492,.vote 2 3),(1750,.vote 3 4),(6203,.successor 1),(23210,.gap 2 4),(4963,.nested 3 4),(11166,.successor 4),(40216,.late 1 6)],0x100000018f6ba4e61000000165ec393e1000000165ec6fe210000000e969c7c610000000bfe9e2fa10000001229aaf101000000086f28240100000018188a1e410000000b205ce8810000000e99ed2e01000000067e411c010000000530163c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,3,31],⟨[0],[1]⟩⟩,[(7792,.height 0),(2617,.vote 2 3),(60586,.vote 3 4),(29005,.late 1 6)],0x100000016fbc03c0100000017213439a100000013e3590281000000137309ca01000000103532d3010000000cf75bdc0100000009b984e5010000000d67ab148100000009b984e50100000009b984e501000000067badee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,1,1],⟨[0],[]⟩⟩,[(17588,.height 6),(15914,.vote 3 4),(26191,.vote 4 5),(13569,.vote 5 6),(205,.successor 1),(205,.successor 2),(5590,.both 3 4),(8945,.nested 4 5),(11792,.nested 5 6)],0x1000000117d0cbb41000000103136c7c10000000ee5d332610000000f8bb20d010000000cf4722e4100000009b746c92100000007c5d919410000000834432381000000067a2aefb100000003e2e4620100000008da46c2a1000000072021bd910000000834916f41000000067a66145100000004518ef941000000033d34469100000004516d6781000000033d1d6331000000014ba658010000000b02cd0341000000091166a66100000009b745810100000007c5d8ce41000000052e80952100000003e2e611410000000451576e81000000033d0b13b1000000014b97b20100000005d46e3b410000000488d3b761000000052eb2920100000003e311b84100000001f1855821000000014bb6ad4100000001f169e0e1000000014ba45dc1000000000000000,0x38c30800000,6⟩,
  ⟨⟨[0,0,1,3,5,1,2],⟨[0],[]⟩⟩,[(12750,.height 6),(16217,.vote 3 4),(32610,.vote 4 5),(19019,.vote 5 6),(138,.successor 2),(3743,.both 3 4),(6099,.nested 4 5),(9425,.both 5 6)],0x10000000be8a297e10000000b897de7610000000a54276dd10000000a8fa16dc100000008fb2cc78100000006bc6e2db10000000563808f010000000567af0021000000047d95061100000002b1bf60e100000006121c887100000004f09b7b31000000059f01c121000000047d8737b100000002fe6517f1000000023ec031a100000002ed4b9e81000000023ec4c58100000000e5e593a1000000070c02054100000006499e558100000005639679010000000397caa90100000002b1cfd421000000023ed7150100000000e5f439a10000000324c78bd100000002b1b9cc210000000158e818f100000000e5e760e100000000e5eb0a61000000000000000,0x1e071e000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,3,5,1,3],⟨[0],[]⟩⟩,[(12094,.height 6),(16109,.vote 3 4),(34992,.vote 4 5),(18401,.vote 5 6),(130,.successor 2),(3550,.both 3 4),(5785,.nested 4 5),(8939,.both 5 6)],0x10000000b4bbd42410000000acbf364e100000009cc186de10000000a04b52b2100000008850990610000000663c1f3e1000000051ca589a10000000520891ed100000004427a2171000000028e519ba100000005c21daf9100000004af81932100000005553521b10000000442923ee100000002d70a11110000000221531da100000002c6cde8f100000002213c3a4100000000da2015e100000005f6880b71000000051c8938e1000000036851a751000000028e454801000000022129eac100000000da116fe100000002fb4b03e1000000028e54e9410000000147260fa100000000da22684100000000da1018c1000000000000000,0x3c0787c0000400200000000,9⟩,
  ⟨⟨[0,0,1,3,5,1,5],⟨[0],[]⟩⟩,[(11512,.height 6),(14524,.vote 3 4),(38252,.vote 4 5),(19138,.vote 5 6),(220,.both 1 2),(3213,.both 3 4),(5140,.nested 4 5),(8001,.both 5 6)],0x10000000a8f1434f10000000a15763851000000090f34077100000009e78986e1000000084a3f9ec1000000060f741931000000050fac3b41000000053eedfab10000000437c6e681000000029a7594e1000000060bf2231100000004e1568d41000000051992bd510000000409276d4100000002b8ebfd11000000021bd1e3f100000002c9a877f1000000021be4337100000000ea8d05a100000005c80eed9100000004a00b88410000000250052a610000000291de3df100000001ed66587100000000c55b89a100000003154e8be1000000024ff8eb6100000000c54e172100000001280b521100000000c55cbd21000000000000000,0x7c03c3e920000800400000000,9⟩,
  ⟨⟨[0,0,1,3,5,1,7],⟨[0],[]⟩⟩,[(10760,.height 6),(15341,.vote 3 4),(40097,.vote 4 5),(20195,.vote 5 6),(2673,.both 3 4),(4277,.nested 4 5),(6657,.both 5 6)],0x10000000a282912b100000009cefae79100000008cd5859f10000000946ae2f0100000007f43e2b4100000006013b15310000000500e3a94100000004ebdb8591000000042b66682100000002b1ba56e100000005a9e10e110000000496e0f70100000004b091a55100000003b038ef6100000002c3f982910000000215b9647100000002c3f319f10000000215b4d0910000000106c5dda100000003d926b4c100000001ec921061000000019a77be1100000000a42e9ba100000001ec9ae1e100000000a434d92100000000a4312fa1000000000000000,0xf801e1f0000004001000000000,9⟩,
  ⟨⟨[0,0,1,3,5,1,11],⟨[0],[]⟩⟩,[(8260,.height 6),(21214,.vote 3 4),(41993,.vote 4 5),(23337,.vote 5 6),(1678,.nested 4 5),(3517,.both 5 6)],0x100000008c3f64b11000000089e66360100000007c579fb1100000007c1c753d100000006c20f76c100000005c9bce84100000004c29fbca100000003ad9b03b10000000325e83eb100000002b465656100000003ca423a1100000003068ce891000000038e3fad9100000002ca8a5c11000000024a3ce5a100000001fbc290210000000226306291000000019e7d9d91000000011e30272100000001e0145f5100000001680f4741000000007805172100000000b407a5810000000078051901000000000000000,0x7801f03e60c400000800008000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,1,15],⟨[0],[]⟩⟩,[(8458,.height 6),(20214,.vote 3 4),(42737,.vote 4 5),(23825,.vote 5 6),(1539,.nested 4 5),(3226,.both 5 6)],0x100000008fd6f102100000008d9d9c56100000007f9a82cc1000000080070d3e100000006fca9f08100000005f21a660100000004f51c29c100000003f703bf610000000361536f6100000002dffd14c100000004747ff9e100000003a7c5b2a100000003a7c5b2a100000002db0b6b6100000002d6b8f4110000000210c753f1000000025d89e72100000001c7d997210000000138f1ee41000000014a465f01000000006e193841000000006e13ee81000000000000000,0x1e007878040000000002000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,1,21],⟨[0],[]⟩⟩,[(9399,.height 6),(10930,.vote 3 4),(50994,.vote 4 5),(22214,.vote 5 6),(116,.successor 1),(116,.successor 2),(3169,.both 3 4),(3061,.both 5 6)],0x1000000092d170761000000090c4db7410000000813226621000000087132b491000000075737538100000005df1e24610000000523259221000000063d0497310000000580e6cf0100000003ab196e610000000409aec0b1000000034dbd628100000003abcdb0f100000002efd592f100000001d5bfa6e10000000177ca57b1000000034d7c7ef100000002c072d63100000001778974210000000272aefff100000001d60f2cb100000000bc0686210000000119faecd100000000bc059da1000000000000000,0x70072e040000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,1,23],⟨[0],[]⟩⟩,[(9218,.height 6),(11133,.vote 3 4),(51305,.vote 4 5),(22161,.vote 5 6),(112,.successor 2),(3036,.both 3 4),(3036,.both 5 6)],0x100000009012f468100000008ee01e90100000007f64050810000000846a140c1000000073bb88c0100000005c6d8e981000000050c5da78100000006782712c100000005667cf181000000039780288100000003f1779e410000000343c75b010000000394284b4100000002e67e494100000001cedd59810000000171a0ca4100000003ae34614100000002b33e78c1000000016e81618100000001d2397dc100000000ba7d658100000000ba7d6581000000000000000,0x1c01cb8100000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,1,31],⟨[0],[]⟩⟩,[(8023,.height 6),(17165,.vote 3 4),(49951,.vote 4 5),(22356,.vote 5 6),(2505,.both 5 6)],0x100000008a745efc1000000089cbce72100000007bc77367100000007bc77367100000006d1a87d2100000005e6d9c3d100000004fc0b0a8100000004525e1ef100000003b47f14f100000003266d97e100000004565dca5100000003b87ec05100000003b87ec051000000031a9fb651000000027cc0ac5100000001dee1a251000000027cc0ac5100000001dee1a2510000000146471ca10000000099df5ea1000000000000000,0x3800e7040000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,3,5,1,33],⟨[0],[]⟩⟩,[(28239,.height 6),(12036,.both 3 4),(43664,.nested 4 5),(16061,.successor 5)],0x100000018764d1c81000000177bc9cc410000001770fdf9810000001263de63c100000011453fe98100000010144961410000000b5a34f48100000005d9c395410000000488866c810000000180cebe010000001f29d09c410000001dca51e22100000017b4b9386100000016545bb021000000152af7b5410000000f26ab268100000009259e8d01000000070331ef2100000002b8d4ac0100000016885126810000001595343781000000108814a1c10000000f7ba85b810000000e5ce4074100000009b501ce8100000004225e3b4100000002e3534681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,1,35],⟨[0],[]⟩⟩,[(28062,.height 6),(11768,.both 3 4),(43801,.nested 4 5),(16368,.successor 5)],0x1000000185d6ba241000000175a41e301000000175db991410000001245b9a301000000112d488081000000102a9353c10000000b6390bc8100000005b3595e8100000004696a190100000001728f48010000001fb24b2e010000001d7606a201000000185e06b3c10000001609031641000000150ade50c10000000f07493e81000000095281794100000006cbffb8c1000000029d22d40100000015912f9e410000000f72bd7c810000000e82073ec100000009cd03968100000002d2dcf301000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,1,37],⟨[0],[]⟩⟩,[(27569,.height 6),(11789,.both 3 4),(43798,.nested 4 5),(16845,.successor 5)],0x10000001840430fa1000000172145a2d10000001740839ee10000001229170cb100000011108d3c61000000100ae23e110000000b44ff72210000000597958891000000044d76f9210000000156105c010000001e7684be210000001cdedb8821000000173e278731000000158db3f1a1000000147e0756110000000e96f35621000000088e37b7c100000006883b46610000000265a1d801000000107ae818b10000000f73fe006100000009cbafa621000000040ca6049100000002d4272d21000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,1,39],⟨[0],[]⟩⟩,[(27530,.height 6),(11551,.both 3 4),(43918,.nested 4 5),(17001,.successor 5)],0x100000018317137e10000001711689cf10000001736966ca10000001215906c9100000011026b61210000001025ad6cb10000000b5446ae61000000057ca5d5310000000438ec496100000001505031010000001ecf533ef10000001cb8c57fb10000001797bf7fa10000001568e780310000001482ef7db10000000e95d5cb6100000008c76f00410000000668028071000000025a7966010000000f6bf4342100000009e0e2ff6100000002c5889a61000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,1,43],⟨[0],[]⟩⟩,[(26038,.height 6),(13822,.both 3 4),(42796,.nested 4 5),(17344,.successor 5)],0x1000000184adb97c1000000166911614100000016bf7f3ca1000000125ca7512100000010d0276a610000000eb6cab5610000000a5409c8c1000000060bfb9261000000048cd506c1000000011a44be010000001d992833c10000001b369712a100000016c2fb2921000000145f467c610000001245e9c7610000000cfb3016c100000008a25de261000000063b3e92c100000001f17984010000000d6a39fd6100000009183d0ec1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,1,47],⟨[0],[]⟩⟩,[(25855,.height 6),(13700,.both 3 4),(42860,.nested 4 5),(17585,.successor 5)],0x100000018393c5b8100000016592ecd8100000016bbf1a3c10000001248a869c100000010c79aaec10000000ebae250410000000a52442a8100000005f44409410000000478855081000000010dcb62010000001d401fb7810000001af769cdc100000016738887c100000014270f9ac1000000121a573c410000000cd5b5d88100000008671dab41000000060f5bb48100000001d9369401000000092348b081000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,1,53],⟨[0],[]⟩⟩,[(24810,.height 6),(12124,.both 3 4),(43666,.nested 4 5),(19399,.successor 5)],0x100000017a78c2d0100000015ec1cf3c100000016a31f27010000001197e3ab410000001079f7ee810000000f3e3957410000000a896fa981000000051297ccc100000003c1aea28100000000b9e173010000001a5690a40100000018b21c631100000013bba1d64100000011e2a1b28100000010c0fa21410000000b80ea278100000006ea4808010000000525f0396100000001359eb201000000042a1b32c100000002e8bb1581000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,1,55],⟨[0],[]⟩⟩,[(25048,.height 6),(11506,.both 3 4),(43974,.nested 4 5),(19472,.successor 5)],0x100000017965b72c100000015eb231621000000169e541141000000117a4c74e1000000106a130cc10000000f982996210000000ac54b0e4100000004e1665ea100000003a0c8e94100000000bec5e4010000001b377fa51100000018e8e9dc31000000148b87d53100000011faec86810000001128a600210000000bc5dea64100000006d2d01af1000000050249d391000000013f0fb00100000002c2c4f941000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,1,63],⟨[0],[]⟩⟩,[(24494,.height 6),(13524,.both 3 4),(42967,.nested 4 5),(19015,.successor 5)],0x100000017dc52104100000015c258a48100000016755a8d0100000011e8a21441000000107a087de10000000e7fd01a010000000a0f0cda01000000058f809b41000000041982858100000000bbc4d9010000001b0ccc9e41000000188b55c501000000148bdcf7410000001202c40ae100000010088ba7010000000b0a88bc0100000007183c28410000000514fe6781000000013982ca01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,2],⟨[0],[1]⟩⟩,[(55521,.vote 0 1),(14532,.vote 3 4),(12778,.vote 4 5),(112,.nested 0 1),(282,.successor 2),(2588,.both 3 4),(5084,.both 4 5),(9104,.late 1 6)],0x100000006924930c1000000061a02b441000000059c4ac44100000005c5171e0100000004cf197c010000000362f465410000000295c4b20100000002a77d02410000000200f943c100000000fb687581000000022c60de41000000022c5d290100000001dce01b8100000000ee6f3f81000000009ef3c701000000009ef88d81000000000000000,0x6010080000,5⟩,
  ⟨⟨[0,0,1,3,5,3],⟨[0],[1]⟩⟩,[(51188,.vote 0 1),(17239,.vote 3 4),(19987,.vote 4 5),(136,.successor 2),(1246,.both 3 4),(2448,.both 4 5),(7756,.late 1 6)],0x100000006310689c100000005b20609410000000557006521000000056dad90410000000493ab04410000000383e1be6100000002c0938ec10000000286d6da2100000001d3188381000000013a059201000000010bece62100000000e59a4e410000000072d3d161000000004c886ac1000000004c8978c1000000000000000,0x1a0400900000,5⟩,
  ⟨⟨[0,0,1,3,5,5,1],⟨[0],[]⟩⟩,[(12168,.height 6),(15063,.vote 3 4),(23886,.vote 4 5),(34448,.vote 5 6),(206,.both 1 2),(3003,.both 3 4),(4804,.nested 4 5),(6422,.nested 5 6)],0x10000000ba4ff75810000000b3b9c3b010000000a1a0e75d10000000b2edb64e10000000975c782a1000000070438c8310000000603ac0fe100000005cfb8333100000005031cf011000000034a07150100000005689c0dc1000000044e94098100000002817e2d510000000315fe69710000000281907cd10000000148c9ec0100000005390dd981000000045281cfd100000005674ebee100000004529fd2a10000000285760e3100000002294e4be10000000266e291a100000001cd24221100000000b8733d0100000002e1bb69610000000229461ba100000000b867d1e10000000114b7dcb100000000b87677e1000000000000000,0x6008c10000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,3,5,5,2],⟨[0],[1]⟩⟩,[(21452,.vote 0 1),(16072,.vote 3 4),(17433,.vote 4 5),(16032,.vote 5 6),(3425,.both 3 4),(5479,.nested 4 5),(8529,.both 5 6),(11578,.late 1 7)],0x100000009a3dbe2d10000000915c29cb10000000871bf477100000009a9f84c81000000083788254100000005a8f9463100000004ee1b0c4100000004f2d2d291000000041bcf962100000002771068e10000000524ecb751000000041baed8e1000000020dcf963100000002adfc44f1000000020de6799100000000d255eba100000004fa15029100000004bf3ca32100000004ee3076c100000002c8cc8d810000000277194961000000020df8c91100000000d26491a1000000027702c1e100000000d250262100000000d26275a1000000000000000,0x184800000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,3],⟨[0],[1]⟩⟩,[(16250,.vote 3 4),(22189,.vote 4 5),(21072,.vote 5 6),(4771,.both 3 4),(7633,.nested 4 5),(11881,.both 5 6),(16205,.late 1 7)],0x10000000d83ac94110000000c8a94f4310000000bd70fe2d10000000d8a0269c10000000b83c9020100000007f1c5695100000006eb451b8100000006f0b880c100000005c41a9c710000000377d1a5e1000000073252f74100000005be9ebdd100000002e2035f4100000003c3429a2100000002e2111ae1000000012963a4a1000000069ccf7e0100000006de3a6f8100000003e0e8a921000000036f1a2da100000002dca180e100000001250a5ca1000000036f1b59a1000000012505746100000001251070e1000000000000000,0x1040002200000,6⟩,
  ⟨⟨[0,0,1,3,5,5,5],⟨[0],[1]⟩⟩,[(9420,.vote 3 4),(15148,.vote 4 5),(14119,.vote 5 6),(7123,.wait 1 2 1),(6815,.both 3 4),(10905,.nested 4 5),(14577,.nested 5 6),(21893,.late 1 7)],0x10000000fe2eaf4a10000000cd494ba810000000c8cdcf99100000014e79d4ab10000000f7aaf6b1100000009230e1d3100000009cfd804e10000000c41fa51a1000000082d22a2d100000004e7e391810000000c42277901000000082d4843a10000000416a50651000000075a14eb6100000004168e22f100000001a29ff8010000000de50b326100000009c17f871100000004e7f81ce1000000075a1a69a1000000041692b6d100000001a2a3a181000000082bce7d2100000004e8003e2100000001a2b0d9e10000000415145c7100000001a29e8a61000000000000000,0x49091000,6⟩,
  ⟨⟨[0,0,1,3,5,5,7],⟨[0],[1]⟩⟩,[(17215,.vote 3 4),(27354,.vote 4 5),(20832,.vote 5 6),(3737,.both 3 4),(5980,.nested 4 5),(9308,.both 5 6),(15574,.late 1 7)],0x10000000d934c18a10000000ca3e77e610000000bdd9473f10000000d8099c3610000000b9840ac610000000852b635510000000759d46e210000000734c23511000000062021f5610000000400f4e08100000006c3a05971000000054e11093100000003101f00210000000412ce559100000003100cb0a1000000018db0a98100000005617e066100000002b0c271a1000000023de84da100000000e5938d8100000002b0c35de100000000e59b56a100000000e58cb0a1000000000000000,0x62308002200000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,31,31,0,0,0,0,0,0] [0,0,1,3,5,5,7,111,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.all validated15)) (Vetted.join (Vetted.all validated16) (Vetted.all validated17))) (Vetted.join (Vetted.join (Vetted.all validated18) (Vetted.all validated19)) (Vetted.join (Vetted.all validated20) (Vetted.join (Vetted.all validated21) (Vetted.all validated22))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated23) (Vetted.all validated24)) (Vetted.join (Vetted.all validated25) (Vetted.join (Vetted.all validated26) (Vetted.all validated27)))) (Vetted.join (Vetted.join (Vetted.all validated28) (Vetted.all validated29)) (Vetted.join (Vetted.all validated30) (Vetted.join (Vetted.all validated31) (Vetted.all validated32)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated33) (Vetted.all validated34)) (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37)))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.all validated39)) (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated43) (Vetted.all validated44)) (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47)))) (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.all validated49)) (Vetted.join (Vetted.all validated50) (Vetted.join (Vetted.all validated51) (Vetted.all validated52)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H1_R1.H4 := by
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
