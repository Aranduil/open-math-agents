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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,15,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,31,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,3,5,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,3,5,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,3,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,7,31],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,2],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,5,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,3,31],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,5,5],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,5,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,15],true⟩ [⟨[],[0]⟩],.reserve,.reserve],.reserve,.reserve],.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,3,5,15,31,63,191,0,0,0,0] [0,0,1,5,7,15,13,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,63],⟨[],[0]⟩⟩,[(6742,.height 7),(6742,.height 8),(84163,.vote 1 2),(2353,.vote 7 8)],0x10000000e50e9c6010000000b4d5a3e010000000b4d5a3e0100000009cb927a0100000009cb927a010000000849cab6010000000849cab60100000006c802f2010000000849cab60100000006c802f20100000005463b2e0100000005ab36028100000004296e3e810000000242aba6010000000181c7c4010000000181c7c401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,95],⟨[],[0]⟩⟩,[(44935,.height 8),(54978,.vote 6 7),(87,.gap 6 7)],0x100000032308a13010000002d2af04e010000002d2af04e0100000028255689010000002825568901000000231fbcc401000000231fbcc4010000001e1a22ff01000000232239f9010000001e1ca034010000001917066f01000000140eef75010000000f0bd2e5010000000a15285e010000000a0b338a010000000004fa6a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,31,127],⟨[],[0]⟩⟩,[(57218,.height 8),(42782,.vote 6 7)],0x10000003f2a0dcc2100000038e4f6dc0100000038892a0141000000322424db4100000032e8dbd4910000002c1aec90010000002b261f9e0100000024c11a78010000002cc3240a01000000265e1ee4010000001ff919be010000001994149801000000132f0f7201000000132f0f72010000000cca0a4c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,47],⟨[],[0]⟩⟩,[(45238,.height 7),(54748,.vote 5 6),(15,.wait 5 6 5)],0x10000002d7ebfec2100000028707aea210000002870e8c7210000002362a3c52100000023624036410000001e546911410000001e54cca021000000194691ec410000001945a196010000001437ca71010000000f29f34c010000000a1e6ab0810000000a1c8a04010000000000f05641000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,63],⟨[],[0]⟩⟩,[(15196,.height 7),(84804,.vote 1 2)],0x10000000f48d974010000000be353cc010000000be353cc010000000a3090f8010000000a3090f801000000087dce2401000000087dce240100000006cb0b5001000000087dce240100000006cb0b50010000000518487c010000000518487c01000000036585a801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,21],⟨[],[0]⟩⟩,[(50656,.height 6),(24016,.vote 4 5),(25328,.gap 4 5)],0x100000024cc5190010000001f2309f0010000001f2309f0010000001979c250010000001c4e66200100000016a51e80010000000e273310010000000b528f40010000001979c25001000000153acc98010000000b528f4001000000087deb700100000005a947a001000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,3,5,23],⟨[],[0]⟩⟩,[(48670,.height 6),(26556,.vote 4 5),(878,.successor 3),(23896,.both 4 5)],0x10000002423f7c0010000001ed93005010000001ea6f2b1010000001981db90810000001bfb51970100000016a3fa87010000000e0a32e9810000000b2c4ca9010000001cadd44e4100000014c3f2fbc10000000ae0eb740100000005bbd6ef01000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,3,5,31],⟨[],[0]⟩⟩,[(23026,.height 6),(30884,.vote 1 2),(46091,.vote 4 5)],0x100000017290326010000001203743a010000001203743a010000000f70acc4010000000f70acc4010000000cdde54e010000000a4b1dd80100000007b85662010000000a4b1dd80100000007b856620100000005258eec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,0],⟨[],[0]⟩⟩,[(47047,.height 6),(8261,.gap 4 5),(44693,.nested 5 6)],0x1000000236e90d1c10000001cecdef9010000001cecdef901000000166b2d2041000000166b2d20410000000fe97b47810000001146bbd9410000000bb1635f8100000002e61796010000000086b26c0100000021106debc10000001ad21549010000001ad21549010000001493bca6410000001493bca6410000000e556403810000000ff5fdcb410000000aa3fe878100000001d8b2be01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,0],⟨[0],[]⟩⟩,[(15028,.height 5),(19871,.vote 0 1),(15184,.vote 3 4),(29941,.vote 4 5),(5151,.nested 0 1),(204,.successor 2),(5560,.both 3 4),(9059,.nested 4 5)],0x10000000a18d08c810000000ca44fff010000000956a9bdc100000008abfe4941000000080134e00100000005561b764100000004009ced810000000355d9154100000001558c86010000000788a5ef8100000004c29e7481000000074e1de70100000004ab3de8c1000000040092744100000004008f4e0100000002003c2741000000015583e1810000000155878b01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,1],⟨[],[0]⟩⟩,[(26623,.height 6),(8564,.vote 4 5),(38552,.vote 5 6),(362,.successor 3),(9850,.both 4 5),(16049,.nested 5 6)],0x100000015ca21e0710000001397cf63410000001254be29c10000000fecea00a1000000107969f5810000000d40b72801000000097421a66100000007171a61c100000005e89efcd1000000025d0c94010000000a7929cec1000000084590022100000009213b2d4100000007170ea9c1000000038b823461000000025d0139c1000000025d0c3641000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,2],⟨[],[0]⟩⟩,[(24643,.height 6),(21890,.vote 1 2),(14751,.vote 5 6),(14908,.nested 1 2),(8900,.wait 4 5 4),(14908,.nested 5 6)],0x100000011388ae3c10000000bf7b79781000000150600c6010000000dc7e9758100000009caad72c10000000ae131664100000008b42a280100000006871f9e010000000570970d41000000022d0a8a010000000d685be3010000000740c9d7810000000570970d4100000003438fcf01000000022d0a8a01000000022d07e701000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,3,7,3],⟨[],[0]⟩⟩,[(17800,.height 6),(40891,.vote 1 2),(358,.vote 4 5),(12904,.vote 5 6),(10488,.nested 1 2),(242,.successor 3),(6586,.both 4 5),(10730,.nested 5 6)],0x10000000c9473c3a100000008d8ea50810000000e96233bc10000000a0c3c3e61000000072bc639a100000007f60281610000000652115fa100000004bd906d4100000003f3606ed100000001948c7401000000054e96e2610000000402a35f61000000025eb23da1000000019477854100000001948d7e41000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,3,7,5],⟨[],[0]⟩⟩,[(7656,.height 6),(50050,.vote 1 2),(17702,.vote 4 5),(23864,.vote 5 6),(1,.both 4 5),(728,.nested 5 6)],0x10000000869de3ca100000006b3c9cca100000006b3c9cca100000005d8c01e7100000005ed9c0341000000050d5ddce10000000422aa9ad1000000034cdd41a1000000018c8bd341000000018c6c6001000000008220b341000000006818bce100000000340481a100000000000fb9a1000000000000000,0x2a07ff810006480000000000,16⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,3,7,7],⟨[],[0]⟩⟩,[(10400,.height 6),(61310,.vote 1 2),(11238,.vote 4 5),(6938,.vote 5 6),(3890,.both 4 5),(6224,.nested 5 6)],0x1000000092a51ef4100000006d73a2f4100000006d73a2f4100000005b5dc69e100000006865eb2810000000599b383c100000003526874a100000002ccda6141000000025560219100000000eef3e00100000002ccd7e3c100000000eef2a14100000000eef2a141000000000000000,0x40020,5⟩,
  ⟨⟨[0,0,1,3,7,11],⟨[],[0]⟩⟩,[(7549,.height 5),(9699,.height 6),(73054,.vote 1 2),(8624,.nested 1 2),(1075,.slope 5 6)],0x10000000b86ad890100000007c3c671510000000c63c85181000000080d7a09810000000639a331010000000639a33101000000060660a2010000000484c8798100000002e434300100000001ed78200100000002e434300100000001ed782001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,15],⟨[],[0]⟩⟩,[(5710,.height 5),(7034,.height 6),(87255,.vote 1 2)],0x10000000a7e6c9c0100000007b13dfa0100000007b8769c01000000064bdac401000000063899140100000004cbfd3c0100000004fc217401000000038f859c01000000025bbbaa0100000001927d1c010000000146ba9401000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,3,7,23],⟨[],[0]⟩⟩,[(29832,.height 6),(23855,.vote 1 2),(17558,.vote 4 5),(13570,.nested 1 2),(538,.successor 3),(14647,.both 4 5)],0x1000000172e6d05c10000000fe0076c61000000169453fb610000000fa26b1e110000000de0a722c10000000de0a09c21000000089b083ab100000006d93599610000000cba631db100000006ab0030010000000383b58161000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,31],⟨[],[0]⟩⟩,[(15778,.height 6),(84222,.vote 1 2)],0x10000000e1b4c30010000000a947924010000000a9479240100000008d10f9e0100000008d10f9e01000000070da61801000000070da61801000000054a3c9201000000054a3c92010000000386d30c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,11],⟨[],[0]⟩⟩,[(17888,.height 5),(73085,.vote 1 2),(166,.successor 2),(4526,.both 3 4),(4334,.slope 3 4)],0x10000000b2c07e2c1000000087aeb6b01000000086fde4b410000000687df74010000000514ed1161000000040de70ac10000000790f5b67100000003ff8f4001000000020e021ec1000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,3,15],⟨[],[0]⟩⟩,[(17608,.height 5),(79002,.vote 1 2),(3390,.vote 3 4)],0x10000000dc661e8010000000a37d552010000000a6853df0100000008708f070100000007df13600100000005e74e880100000005e74e880100000003ef89b001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,0],⟨[],[0]⟩⟩,[(40353,.height 5),(20662,.vote 4 5),(14574,.wait 2 3 2),(24412,.nested 4 5)],0x10000001d345d6ba100000018bcea7dc10000001371b8e0010000000fe192220100000015e32c60210000000df2628e0100000008e8619c21000000039026be010000000fe192bc810000000e0c7643c100000008c144a60100000006f93147010000000cfacb852100000006d21512010000000390275881000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,0],⟨[0],[]⟩⟩,[(22345,.height 4),(19982,.vote 1 2),(36085,.vote 3 4),(8070,.wait 1 2 1),(13518,.nested 3 4)],0x10000000eb68c90010000000ac45de20100000008cb4476810000000c1eab6f6100000007b90d7d0100000004eeb5c5a100000001f915c20100000008cb4ef38100000007cec0690100000004d91c9c0100000003dc8e1181000000072ff50a6100000003c6e1f90100000001f9154281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,1],⟨[],[0]⟩⟩,[(30813,.height 5),(16177,.vote 2 3),(16983,.vote 4 5),(13380,.both 2 3),(6198,.successor 3),(16449,.nested 4 5)],0x100000014a29d894100000016793294410000000d873584c10000000cd78fcbc1000000100d7a9c8100000009a1b37b810000000806bef4210000000335ea28010000000b3c7f084100000004d0c667c10000000806b138810000000335df2b810000000335e1ce81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,2],⟨[],[0]⟩⟩,[(3559,.height 4),(3559,.height 5),(44082,.vote 1 2),(38701,.vote 2 3),(10099,.vote 4 5)],0x1000000065d2e500100000004c5e2bc0100000003fa3cf201000000032e97280100000002c8c443010000000262f15e01000000013178af0100000000cba5ca0100000001974b9401000000013178af0100000000cba5ca01000000000000000,0x420,7⟩,
  ⟨⟨[0,0,1,5,3,0],⟨[],[0]⟩⟩,[(37977,.height 6),(23516,.vote 4 6),(529,.successor 2),(529,.successor 3),(14403,.both 4 5),(23045,.nested 5 6)],0x10000001ef93d8d010000001a25037bb100000019ca34132100000015236627d10000001523667e6100000010b02fa5110000000b201a560100000008581a1c710000000d59ae6b710000000a03487ee100000003566a7801000000119f93ad010000000e768f1d610000000e1bbf6f210000000b2026bfd10000000b2027f85100000008582579110000000501a9bdb100000003567738610000000501a43f710000000356738ee1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,3,0],⟨[0],[]⟩⟩,[(10869,.height 5),(34410,.vote 1 2),(37905,.vote 3 4),(7252,.vote 4 5),(2,.successor 2),(51,.both 3 4),(9509,.nested 4 5)],0x10000000aa89081e1000000092d4eacb100000007b27e586100000007b08a8011000000063757f7a100000004ba7c05b10000000341129461000000005564f3710000000053db3dc1000000004dd1e0010000000a9e2a2a31000000094a6011e100000007f6072cb100000006a21fc86100000006a02bf011000000054de257a100000003f7ef55b100000002a56ed46100000000048ab571000000000304aee1000000000000000,0x210600,6⟩,
  ⟨⟨[0,0,1,5,3,1],⟨[],[0]⟩⟩,[(27082,.height 6),(18242,.vote 4 5),(26193,.vote 5 6),(727,.both 2 3),(727,.successor 3),(10619,.both 4 5),(16409,.nested 5 6)],0x100000016c3a033710000001446f83131000000143444f46100000011e4458bc100000010b2ecf0510000000e5039d6a1000000098ad49d910000000728209b6100000007f3a7ff3100000005f6bfb6d10000000262b6c6010000000abc1d1931000000098ac5d6c100000008596d3b5100000007281584a100000003940bae910000000262b30f6100000003940630510000000262af65e1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,5,3,2],⟨[],[0]⟩⟩,[(18302,.height 6),(13106,.vote 2 3),(29663,.vote 4 5),(20626,.vote 5 6),(258,.successor 3),(7019,.both 4 5),(11025,.nested 5 6)],0x100000011b6cc261100000010336a0c510000000e77735e310000000c331c536100000009ec718f9100000009c27c26a100000005c67013b100000004e13ed561000000056bf941410000000410f9cdd100000001a064ae0100000007f5e0a6310000000681bbf26100000004e14e1ca100000001a075796100000002709642f100000001a06329e1000000000000000,0x120000,4⟩,
  ⟨⟨[0,0,1,5,3,3],⟨[],[0]⟩⟩,[(16158,.height 6),(18515,.vote 2 3),(31571,.vote 4 5),(17597,.vote 5 6),(228,.successor 3),(6197,.both 4 5),(9733,.nested 5 6)],0x10000000fd6f06f510000000e6edf29210000000c3a5efb510000000ac541dd2100000008c2d532f1000000089dc9b76100000005193f86d1000000044ee8aba100000004c9739ec1000000039710ff21000000016fa4360100000005be832021000000044edd1561000000016fa03fa10000000227728111000000016f9c9621000000000000000,0x6b0000,5⟩,
  ⟨⟨[0,0,1,5,3,5],⟨[],[0]⟩⟩,[(8330,.height 4),(5973,.height 5),(10364,.height 6),(32637,.vote 2 3),(24414,.vote 4 5),(7920,.vote 5 6),(8168,.wait 2 3 2),(2195,.both 5 6)],0x1000000139ceeb5f100000011c9820f610000000deda2adf10000000c1a3607610000000ff3239aa10000000b2bdbf66100000009688fa3a10000000595f06aa100000004a7b0032100000004a7a3cc9100000001dcaa5ae1000000096ecf5c910000000595dce5c100000004c0e5c07100000001dc9bb4e100000001dca57c01000000000000000,0x40400,5⟩,
  ⟨⟨[0,0,1,5,3,7],⟨[],[0]⟩⟩,[(13945,.height 6),(40798,.vote 2 3),(23205,.vote 4 5),(7791,.vote 5 6),(4981,.both 4 5),(9280,.both 5 6)],0x10000000d49ad60510000000bd8b245610000000a2bbcea5100000008bac1cf610000000797bd6431000000072bc994610000000464da16110000000395e49e2100000003f2e4a31100000002fce859210000000131f65e010000000395e67a610000000131f7e2210000000131f6b621000000000000000,0x484100,5⟩,
  ⟨⟨[0,0,1,5,3,13],⟨[],[0]⟩⟩,[(5681,.height 5),(5681,.height 6),(9874,.vote 1 2),(36650,.vote 2 3),(32929,.vote 4 5),(9184,.vote 5 6)],0x10000000cb2b1bc010000000a288e300100000008e37c6a01000000079e6aa401000000079e6aa401000000065958de01000000051447180100000003cf355201000000028a238c0100000001e79aa901000000014511c60100000001e79aa901000000014511c601000000000000000,0x40804000,5⟩,
  ⟨⟨[0,0,1,5,3,15],⟨[],[0]⟩⟩,[(7719,.height 6),(14493,.vote 1 2),(36638,.vote 2 3),(28283,.vote 4 5),(9927,.vote 5 6),(2941,.both 5 6)],0x1000000090ca418110000000752f4ce11000000066fedee810000000599458411000000057a595f4100000004b63ea48100000003c0aa154100000002f030e5610000000228fbb29100000001a0489491000000011dc4b12100000000b4a78321000000000000000,0x4420100000,5⟩,
  ⟨⟨[0,0,1,5,3,19],⟨[],[0]⟩⟩,[(16317,.height 4),(45496,.height 6),(22525,.vote 4 5),(536,.successor 2),(536,.successor 3),(14590,.both 4 5)],0x10000002b9e4eaec100000024b5d2bfc100000027dd6f7de100000021324d5b410000001daeaded210000001a2b25dc410000000fa05996610000000c1ccc2cc10000001bbd450961000000157f21d9710000000a2b4d50010000000a8ac8e7610000000707342ac1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,23],⟨[],[0]⟩⟩,[(16330,.height 4),(46175,.height 6),(21475,.vote 4 5),(14923,.both 4 5),(1097,.slope 2 3)],0x10000002b949416e100000024984bcbe10000002855356fb10000002197b14fa10000001e77b502d10000001ada2e5aa100000010019c16f10000000c6417c4e10000001e399d8be100000015f088c5d10000000a52279a01000000073b129de1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,31],⟨[],[0]⟩⟩,[(49979,.height 6),(50021,.vote 4 5)],0x10000002caf49080100000027195fe70100000027195fe701000000218376c601000000218376c6010000001bed8da5010000001657a4840100000010c1bb63010000001657a4840100000010c1bb63010000000b2bd24201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,5],⟨[],[0]⟩⟩,[(17811,.height 5),(15422,.vote 1 2),(35022,.vote 2 3),(11393,.vote 4 5),(1130,.successor 1),(9046,.wait 2 3 2),(2261,.successor 3),(7916,.nested 4 5)],0x10000000f0cd1aea10000000ace619381000000077d0747010000000661f575010000000a6d3a6a21000000062136c001000000058774d6a10000000236324a01000000058774d6a10000000236324a0100000002362b2e81000000000000000,0x440,4⟩,
  ⟨⟨[0,0,1,5,7,0],⟨[],[0]⟩⟩,[(6725,.height 4),(37946,.height 6),(24169,.vote 5 6),(650,.wait 2 3 2),(9666,.both 4 5),(20845,.nested 5 6)],0x1000000236dbfcc710000001dcce002c10000001de27d3ac10000001861f176010000001835614de1000000131ca56e810000000f4a1cc0610000000b779068c1000000098e59951100000003d286ee010000001423a41471000000106c07c1c10000001081a4f9c10000000cea5cac010000000cbdcc83e1000000098e541b8100000005bbcb6d6100000003d2828cc100000003d28d8941000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,5,7,0],⟨[0],[]⟩⟩,[(11925,.height 5),(43555,.vote 1 2),(31937,.vote 3 4),(1362,.vote 4 5),(61,.both 3 4),(11161,.nested 4 5)],0x10000000babc92c810000000a06c776c10000000861c5c101000000085fe6237100000006bd05b8610000000515a10ad100000003727ef2a1000000003335de41000000002bb768010000000c7635da410000000ae70fd8810000000957e9d6c100000007c8c3d50100000007c6e437710000000639df806100000004a85686d1000000031b1022a10000000003bf3b21000000000000000,0x2080,5⟩,
  ⟨⟨[0,0,1,5,7,1],⟨[],[0]⟩⟩,[(32687,.height 6),(24197,.vote 5 6),(11328,.wait 2 3 2),(12226,.both 4 5),(19562,.nested 5 6)],0x10000001984e503a10000001773ccf51100000011f9ba99a100000010228fb42100000015939985e10000000eab129ee10000000e4da8992100000008cd0fda41000000075584bb9100000002ef04be010000000d097d55210000000755817a210000000cc68b4be1000000075586c3e100000006f81cbe2100000002ef065e4100000002eeff0b41000000000000000,0x8,3⟩,
  ⟨⟨[0,0,1,5,7,2],⟨[],[0]⟩⟩,[(17621,.height 6),(25116,.vote 2 3),(18542,.vote 4 5),(21585,.vote 5 6),(6591,.both 4 5),(10545,.nested 5 6)],0x100000011b32616e10000000f954bcb810000000de89435410000000ba503ad8100000009ace3bb51000000097d2b6a2100000005a0e358f100000004be99d1e100000003f43093f10000000194e45801000000079502d541000000061be4798100000004be7e62210000000194d121e10000000194dc1e61000000000000000,0x200,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,5,7,3],⟨[],[0]⟩⟩,[(17111,.height 6),(31649,.vote 2 3),(18693,.vote 4 5),(15907,.vote 5 6),(6400,.both 4 5),(10240,.nested 5 6)],0x100000010c22652010000000f21d79d010000000cef0ce8010000000b4ebe3301000000096535e3010000000936de1e01000000057731d901000000049b73740100000003d6dc8c810000000189296a0100000005eead4001000000049b61e001000000018920a001000000018920a001000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,5,7,5],⟨[],[0]⟩⟩,[(11941,.height 4),(21494,.height 6),(20427,.vote 2 3),(5518,.vote 4 5),(9575,.vote 5 6),(21494,.wait 2 3 2),(9553,.nested 5 6)],0x10000001631b208a100000014dc0f89a10000000e452a44210000000cef87c52100000017a6bdf1010000000e452c18e10000000fee5c3cc10000000801d2a38100000006ac2c7b0100000002ab44fe010000000fa4eef7010000000798ff9de100000009422fc1c100000002ab48a78100000002ab44fe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,7],⟨[],[0]⟩⟩,[(7834,.height 4),(14101,.height 6),(25395,.vote 2 3),(21540,.vote 4 5),(10761,.vote 5 6),(14101,.gap 2 3),(6267,.nested 5 6)],0x10000000f68b323c10000000e889135c10000000a8191a9c100000009a16fbbc1000000103267cc210000000a818fd50100000009ce411f410000000540c7ea810000000460a9a60100000001c043dc010000000540c4410100000001c040328100000001c043dc01000000000000000,0x4200,5⟩,
  ⟨⟨[0,0,1,5,7,13],⟨[],[0]⟩⟩,[(12142,.height 5),(16167,.height 6),(69679,.vote 2 3),(2012,.slope 5 6)],0x100000016d388d30100000013a99b8401000000107fae35010000000d55c0e6010000000d1ccf43010000000a2bd3970100000009cbde29010000000758e8738100000004beeef3010000000329f4a20100000004bed8fa010000000329e5fc01000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,5,7,15],⟨[],[0]⟩⟩,[(8770,.height 5),(8770,.height 6),(22195,.vote 1 2),(60265,.vote 2 3)],0x10000001055dca4010000000c6a370c010000000a74644001000000087e91740100000008a005e8010000000688bea80100000006dc61ca0100000004e68efe0100000002f0bc320100000001f5d2cc0100000001f5d2cc01000000000000000,0x40,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,3,5,15,31,63,191,0,0,0,0] [0,0,1,5,7,15,13,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.all validated2)) (Vetted.join (Vetted.all validated3) (Vetted.all validated4)))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,15,31,63,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,255],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]],.leaf ⟨[0,0,1,3,5,15,31,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,31,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,21],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,23],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,47,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,21],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,23],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,31],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,63,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,127],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,63,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,63,127,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,127,255],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]]]],.leaf ⟨[0,0,1,3,5,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,23],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,31,63],false⟩ [⟨[0,1,2],[]⟩]]],.split [.leaf ⟨[0,0,1,3,7,3],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,3,7,5,3],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,7,5,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,101],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,103],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,119],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,5,127],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,7,5,7],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,7,5,11,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,75],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,11,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,7,5,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,15,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,7,5,23,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,119],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,23,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,7,5,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,31,127],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,7,5,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,5,63],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,7,7,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,7,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,11],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,39],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,55],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,7,63],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,3,7,11,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,11,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,11],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,43],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,11,63],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,3,7,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,7,15,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,15,11],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,15,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,15,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,15,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,15,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,15,63],false⟩ [⟨[0,1,2],[5]⟩]],.leaf ⟨[0,0,1,3,7,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,7,31],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,3,11,3],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,3,11,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,27],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,11,5,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,11,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,11,11],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,11,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,11,27],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,11,31],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,3,15,3],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,3,15,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,15,5,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,15,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,15,11],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,15,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,3,15,31],false⟩ [⟨[0,1,2],[5]⟩]]],.split [.split [.split [.leaf ⟨[0,0,1,5,3,3,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,13],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,35],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,51],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,3,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,5,3,5],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,5,3,7,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,13],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,7,63],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,5,3,13,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,7],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,5,3,13,13,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,13],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,45],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,77],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,109],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,13,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,5,3,13,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,13],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,45],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,15,127],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,5,3,13,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,45],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,13,63],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,5,3,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,7],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,5,3,15,13,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,13],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,77],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,13,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,5,3,15,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,13],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,15,127],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,5,3,15,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,15,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,5,3,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,3,31],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,5,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,5,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,5,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,5,13],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,5,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,5,21],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,5,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,5,29],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,5,31],false⟩ [⟨[0,1,2],[3]⟩]],.split [.split [.leaf ⟨[0,0,1,5,7,3,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,13],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,35],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,3,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,5,7,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,7],false⟩ [⟨[0,1,2],[3]⟩],.split [.leaf ⟨[0,0,1,5,7,13,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,13,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,13],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,31],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,45],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,47],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,13,63],false⟩ [⟨[0,1,2],[3]⟩]],.split [.leaf ⟨[0,0,1,5,7,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,7,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,15,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,15,13],false⟩ [⟨[0,1,2],[3]⟩],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,3,5,15,31,63,191,0,0,0,0] [0,0,1,5,7,15,13,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,63,191],⟨[0,1,2],[]⟩⟩,[(2593,.height 8),(64016,.vote 0 1),(26504,.vote 3 4),(4412,.vote 6 7),(382,.successor 5),(1435,.both 6 7),(658,.successor 7)],0x1000000029184cae10000000299c1c3c1000000024f9210c100000001fd2564e100000001bde38be100000001f2378ae100000001a807d7e1000000016bca7fd10000000166151dc1000000013faf9ca100000000bb8663f1000000008f733ae100000000f895cd51000000006eb8ba0100000000582583e1000000000000000,0x200a6001200000d0034c0005300100014c0000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,255],⟨[0,1,2],[3]⟩⟩,[(60385,.vote 0 1),(23232,.vote 6 7),(2313,.successor 1),(1156,.successor 3),(12914,.late 3 9)],0x10000000c57ccb1010000000c57d6a9710000000b076a30810000000b077c800100000009b71656010000000b0773424100000009b707b0010000000866b02c0100000008a8d5c40100000007375cce0100000005c5e3d80100000004546ae20100000004546ae20100000002e2f1ec01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,255],⟨[0,1,2,3],[5]⟩⟩,[(71947,.vote 0 1),(16272,.vote 6 7),(1663,.successor 2),(832,.successor 4),(9286,.late 5 9)],0x100000008d957749100000007e97edb0100000007ee3cc8c100000006fc5e440100000007e247b00100000006f068be0100000005fe89cc010000000651d9ec010000000500c3fa010000000426b2c801000000031d061601000000031d0616010000000213596401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,255],⟨[0,1,2,3,5],[]⟩⟩,[(2909,.height 8),(85183,.vote 0 1),(7137,.vote 3 4),(4771,.vote 6 7)],0x100000002ed0b5f010000000299d1380100000002469711010000000299d13801000000024697110100000001f35cea0100000001f35cea0100000001a022c301000000014ce89c0100000000f9ae750100000000f9ae750100000000a6744e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,95],⟨[0,1,2],[3]⟩⟩,[(53816,.vote 0 1),(18328,.vote 5 6),(2030,.successor 4),(7932,.both 5 6),(3476,.successor 6),(14418,.late 3 8)],0x10000000aedc40e810000000aa156cac100000009a861b781000000093439638100000007e27b004100000008512a244100000007cc5d650100000006eec006810000000413f56ec10000000320491381000000056fac58e100000002721b340100000001e73b7981000000000000000,0x1200090000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,95],⟨[0,1,2,3],[5]⟩⟩,[(65674,.vote 0 1),(12977,.vote 5 6),(2056,.successor 4),(5746,.both 5 6),(3690,.successor 6),(9858,.late 5 8)],0x1000000082169c34100000006cc8d054100000005bf6006810000000583c585e100000006100744810000000530cfb68100000004d35503c100000002c1e18ca100000002116c314100000003725cf7910000000160ef90010000000160f46941000000000000000,0x4800000,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,95],⟨[0,1,2,3,5],[]⟩⟩,[(3696,.height 7),(81533,.vote 0 1),(5031,.vote 3 4),(5431,.vote 5 6),(771,.successor 4),(2154,.both 5 6),(1383,.successor 6)],0x1000000028c9e1a41000000026080284100000002115861610000000245daa88100000001f22b518100000001cf1c7fc10000000108aeaf2100000000c67cc741000000014ad41ed1000000008459d60100000000844fdc41000000000000000,0x8301887118,9⟩,
  ⟨⟨[0,0,1,3,5,15,31,127],⟨[0,1,2],[3]⟩⟩,[(58885,.vote 0 1),(29814,.vote 3 4),(3829,.vote 5 6),(1055,.successor 1),(527,.successor 3),(5889,.late 3 8)],0x1000000050780d48100000005078c15a1000000046e1c080100000004292d8c01000000038fc51601000000045ae6162100000003c176088100000003281c388100000002a1f14c0100000001f974f90100000001f974f9010000000150f8a601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,127],⟨[0,1,2,3],[5]⟩⟩,[(70410,.vote 0 1),(23766,.vote 3 4),(2495,.vote 5 6),(3329,.late 5 8)],0x100000002f9f29801000000029ab44501000000024fac0fa10000000223998c01000000029ab44501000000023b75f20100000001dc379f01000000017cf94c01000000011dbaf901000000011dbaf90100000000be7ca601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,31,127],⟨[0,1,2,3,5],[]⟩⟩,[(3008,.height 7),(82939,.vote 0 1),(6310,.vote 3 4),(7744,.vote 5 6)],0x1000000025a6ac001000000025a6ac00100000002045b8001000000025a6ac00100000002045b800100000001ae4c400100000001583d000100000001022dc00100000001022dc00100000000ac1e8001000000000000000,0x1e0,9⟩,
  ⟨⟨[0,0,1,3,5,15,47,3],⟨[0,1,2],[]⟩⟩,[(27082,.height 7),(17847,.vote 4 5),(28906,.vote 6 7),(9781,.wait 4 5 4),(16384,.nested 6 7)],0x1000000179af38a6100000014c89d04c1000000143930b5c10000001536c73b6100000011d50466c10000000e8678b6010000000d0cac67010000000aa88018010000000eb06b12f1000000095c29f80100000005fa64d7f1000000026424fc010000000cd84d1c610000000aa89cc5c10000000ba6334b61000000097682f4c100000005e03d730100000004ae23a20100000008b60e9cf10000000493e0000100000002642bb0c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,47,5],⟨[0,1,2],[]⟩⟩,[(17957,.height 7),(19939,.vote 4 5),(47339,.vote 6 7),(5519,.wait 4 5 4),(9245,.nested 6 7)],0x10000000f7e8530e10000000f73aea5810000000dcdb3e9c10000000dd88a75210000000c27b92e010000000ace4d37c10000000928527c01000000078257c04100000009c89b2db1000000067a436181000000041ee86fd100000001f281300100000006b0694d810000000603af29c10000000556f5060100000003fd890fc10000000350ceec0100000002a414c84100000004ea5835b1000000029541018100000001596bf641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,47,7],⟨[0,1,2],[]⟩⟩,[(9007,.height 7),(28477,.vote 0 1),(13871,.vote 3 4),(14664,.vote 4 5),(21561,.vote 6 7),(1318,.successor 3),(3682,.both 4 5),(2365,.successor 5),(5054,.nested 6 7)],0x100000008e2d05a8100000009957d16a100000008d5e930810000000694033c81000000062f53824100000004b978f421000000046afaf5a10000000388c34ac1000000046ae661d100000002a68c7f010000000235745a9100000000e231460100000004dc0b75810000000317a70d4100000001c46723a10000000153481bc100000002356b32d100000000e229f30100000000e22bcf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,47,11],⟨[0,1,2],[]⟩⟩,[(8444,.height 7),(68349,.vote 0 1),(13216,.vote 6 7),(2781,.both 4 5),(1752,.successor 5),(4531,.nested 6 7),(927,.slope 4 5)],0x100000006893fdba1000000062502c031000000059d8340310000000605aad56100000005317ed841000000043625271100000003aea5a711000000037f87c9e1000000045f62de81000000029fa3b281000000022fb76ae100000000dfe7560100000002f60128610000000291c8d641000000014fc572e1000000022fa0878100000000dfd5068100000000dfde9921000000000000000,0x1000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,3,5,15,47,15],⟨[0,1,2],[]⟩⟩,[(5709,.height 7),(74518,.vote 0 1),(3310,.vote 3 4),(9557,.vote 6 7),(751,.both 4 5),(1252,.successor 5),(3094,.nested 6 7),(1809,.slope 4 5)],0x1000000041f05a0910000000422f85791000000037e0e1761000000036d63c7a1000000030729978100000002cf2e57310000000275166031000000025685e6e100000002ec351c3100000001c0ec5101000000017617cb710000000095a1aa01000000014644998100000000e071bde1000000017620f3310000000095a8fd010000000095a49261000000000000000,0x100011000202000,6⟩,
  ⟨⟨[0,0,1,3,5,15,47,21],⟨[0,1,2],[3]⟩⟩,[(34512,.vote 0 1),(22023,.vote 3 4),(22007,.vote 4 5),(12378,.vote 6 7),(2318,.wait 6 7 7),(5330,.late 3 8),(1432,.slope 1 2)],0x100000004eb831f41000000058f66f28100000004f6e62941000000040c77834100000003c5e9fd4100000003d25dad010000000333a465810000000294edd1410000000239ba4e4100000001f6373d010000000108be224100000000b8ca1481000000014b9a6541000000010946280100000000c6f49e010000000084a31401000000000000000,0x4000000000400000000200,6⟩,
  ⟨⟨[0,0,1,3,5,15,47,21],⟨[0,1,2,3],[5]⟩⟩,[(43111,.vote 0 1),(15357,.vote 3 4),(20124,.vote 4 5),(12707,.vote 6 7),(2901,.wait 6 7 7),(5801,.late 5 8)],0x100000005fc9beae10000000556a41fe10000000457810e81000000040ab489e1000000041a4694a1000000036c85c44100000002bec4f3e1000000024ca14f6100000002110423810000000100b1b96100000000b58282c1000000019efdcb01000000014bfe3c0100000000f8fead0100000000a5ff1e01000000000000000,0x2020000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,47,21],⟨[0,1,2,3,5],[]⟩⟩,[(1250,.height 6),(1250,.height 7),(63718,.vote 0 1),(18388,.vote 3 4),(10338,.vote 4 5),(5057,.vote 6 7)],0x1000000023c34600100000001f4add40100000001ad27480100000001ad2748010000000165a0bc01000000011e1a300100000000fa56ea0100000000d693a401000000006b49d2010000000047868c0100000000b2d05e01000000008f0d1801000000006b49d2010000000047868c01000000000000000,0xf8200000400,10⟩,
  ⟨⟨[0,0,1,3,5,15,47,23],⟨[0,1,2],[3]⟩⟩,[(35018,.vote 0 1),(21347,.vote 3 4),(24789,.vote 4 5),(11123,.vote 6 7),(474,.wait 6 7 7),(3150,.late 3 7),(4099,.late 3 8)],0x10000000750f2e5c100000006e185a86100000006818da2c100000005b2285fc100000004e2c31cc1000000047355df610000000414a37e810000000343f896c100000002d7330bc100000002734daf0100000001386885c100000000d1f7df81000000019ebbe00100000001370ce80100000000cf5df001000000000000000,0x820000400000,6⟩,
  ⟨⟨[0,0,1,3,5,15,47,23],⟨[0,1,2,3],[5]⟩⟩,[(72769,.vote 0 1),(5011,.vote 3 4),(6347,.vote 4 5),(9481,.vote 6 7),(3196,.late 5 7),(3196,.late 5 8)],0x1000000066de3a80100000005ae4edb41000000049de1f30100000004494270010000000449427001000000039262080100000002db81a0010000000280116c010000000224a138010000000112509c0100000000b6e06801000000016dc0d0010000000112509c0100000000b6e06801000000000000000,0x100000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,47,23],⟨[0,1,2,3,5],[]⟩⟩,[(1470,.height 6),(1470,.height 7),(77227,.vote 0 1),(12000,.vote 3 4),(3767,.vote 4 5),(4067,.vote 6 7)],0x100000002a0e9a001000000024ccc6c0100000001f8af380100000001f8af380100000001a4920401000000015074d001000000012666360100000000fc579c01000000007e2bce0100000000541d340100000000a83a6801000000007e2bce0100000000541d3401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,47,31],⟨[0,1,2],[3]⟩⟩,[(46299,.vote 0 1),(13886,.vote 4 5),(30359,.vote 6 7),(4,.late 3 7),(9453,.late 3 8)],0x10000000982dfa301000000086023f04100000008744e800100000008744e80010000000765bd5d0100000006d45f83a100000006572c3a0100000005489b170100000005487dcb01000000043a09f401000000032b5b8501000000021ce7ae01000000000057e40100000000003a9801000000000000000,0x2000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,47,31],⟨[0,1,2,3],[5]⟩⟩,[(78714,.vote 0 1),(4049,.vote 4 5),(9071,.vote 6 7),(4083,.late 5 7),(4083,.late 5 8)],0x100000006d710f301000000060a58de4100000005bd02fec10000000550e71d010000000579c96c01000000049027da0100000003a68648010000000331b57f0100000002bce4b601000000015e725b0100000000e9a19201000000015e725b0100000000e9a19201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,47,31],⟨[0,1,2,3,5],[]⟩⟩,[(1517,.height 6),(1517,.height 7),(80978,.vote 0 1),(10845,.vote 3 4),(2012,.vote 4 5),(3130,.vote 6 7)],0x1000000028a1c3901000000025f9fc2010000000208d214010000000208d2140100000001b2046601000000015b36b801000000012fcfe1010000000104690a0100000000823485010000000056cdae0100000000823485010000000056cdae01000000000000000,0x28,9⟩,
  ⟨⟨[0,0,1,3,5,15,47,47],⟨[0,1,2],[]⟩⟩,[(7,.height 6),(3074,.height 7),(52092,.vote 0 1),(21569,.vote 3 4),(16420,.vote 4 5),(6832,.vote 6 7),(6,.both 4 5)],0x10000000370c9ab810000000370d9d1e10000000318b0ac0100000002c07dd58100000002685e60410000000267f655e1000000020ffc5ce100000001b8059ec100000001614c2f41000000016031220100000000b0a1ff8100000000afe54c010000000000f61cb10000000000668a0100000000005e59c1000000000000000,0xc20000908000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,47,63],⟨[0,1,2],[3]⟩⟩,[(39420,.vote 0 1),(25086,.vote 3 4),(25891,.vote 4 5),(3293,.vote 6 7),(3155,.late 3 7),(3155,.late 3 8)],0x10000000658c6620100000005f7c829c100000005a43e900100000004efb6be01000000043b2eec0100000003da30b3c10000000386a71a0100000002d21f48010000000277db5f01000000021d977601000000010ecbbb0100000000b487d20100000000b487d201000000000000000,0x44012100000,5⟩,
  ⟨⟨[0,0,1,3,5,15,47,63],⟨[0,1,2,3],[5]⟩⟩,[(85075,.vote 0 1),(2106,.vote 4 5),(4262,.vote 6 7),(4279,.late 5 7),(4279,.late 5 8)],0x100000006e1be590100000005f76a11010000000573ddd5c1000000050291670100000005bd13fc0100000004c83b520100000003d362a8010000000358f6530100000002de89fe01000000016f44ff0100000000f4d8aa0100000000f4d8aa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,47,63],⟨[0,1,2,3,5],[]⟩⟩,[(1506,.height 6),(1506,.height 7),(81675,.vote 0 1),(11746,.vote 3 4),(2120,.vote 4 5),(1448,.vote 6 7)],0x1000000028feb0a01000000025b37d40100000002050b480100000002050b480100000001aedebc010000000158b23001000000012d9bea01000000010285a401000000008142d20100000000562c8c0100000000562c8c01000000000000000,0x8,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,3,5,15,47,111],⟨[0,1,2],[]⟩⟩,[(3942,.height 7),(59441,.vote 0 1),(21138,.vote 3 4),(11381,.vote 4 5),(495,.successor 3),(2119,.wait 4 5 4),(989,.successor 5),(495,.slope 1 2)],0x10000000358ed422100000003e0f0f3a1000000035c4f9d8100000002775d1e2100000002530cf14100000001ce835201000000018c31c8010000000149d8eb01000000022271cb610000000119c0e80100000001bfbbab5100000000e190240100000000849f9841000000000000000,0x8200244418000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,47,127],⟨[0,1,2],[]⟩⟩,[(4072,.height 7),(55531,.vote 0 1),(21202,.vote 3 4),(19194,.vote 4 5)],0x1000000041881f801000000041881f80100000003a401c001000000032f81880100000002bb01500100000002bb015001000000024681180100000001d200e00100000001d200e001000000015d80a801000000015d80a80100000000e9007001000000000000000,0x42000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,3],⟨[0,1,2],[]⟩⟩,[(17936,.height 7),(16080,.vote 0 1),(58013,.vote 6 7),(7971,.nested 6 7)],0x10000000f9732d3810000000f16eb51710000000d5d084d410000000d5d084d410000000b22ddc7010000000ceb01a0c10000000b22ddc70100000008e8b340c100000008e8b340c100000006ae88ba81000000023a33ae0100000006ae641b810000000591536c410000000591536c41000000047442bd01000000047442bd010000000357320dc10000000357320dc1000000023a215e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,5],⟨[0,1,2],[]⟩⟩,[(7446,.height 7),(57251,.vote 0 1),(8369,.vote 4 5),(23625,.vote 6 7),(3309,.nested 6 7)],0x1000000072e64a981000000072c7f6ec10000000678eb24810000000649953901000000058c380cc1000000058c380cc1000000049f84f50100000003b2d1dd4100000003b2d1dd4100000002c61ec58100000000ecb89601000000033c5f994100000002c608cc81000000024fb1ffc1000000024fb1ffc100000001d95b33010000000163046641000000016304664100000000ecad9981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,7],⟨[0,1,2],[]⟩⟩,[(7886,.height 7),(69179,.vote 0 1),(19429,.vote 6 7),(3505,.nested 6 7)],0x1000000069ea7c98100000006a26a76d100000005e021fbc100000005adfe4a4100000004e571590100000005adfe4a4100000004e571590100000003eac0b64100000003eac0b64100000002f010138100000000faaece010000000272be2ac100000001f564ef0100000001f564ef0100000001780bb34100000001780bb34100000000fab27781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,11],⟨[0,1,2],[]⟩⟩,[(8409,.height 7),(66734,.vote 0 1),(5766,.vote 4 5),(15354,.vote 6 7),(3737,.nested 6 7)],0x100000007ca53da01000000076d61d86100000006aa7ecb01000000073b58b3c1000000063008b20100000005f3b594810000000503203981000000042d458541000000042d4585410000000321f58381000000010b5580010000000321df8a81000000029c3a48c10000000190efc5410000000190efc541000000010b4a8381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,15],⟨[0,1,2],[]⟩⟩,[(6890,.height 7),(79427,.vote 0 1),(611,.vote 4 5),(10009,.vote 6 7),(3062,.nested 6 7)],0x100000005cc16450100000005bda6780100000005008bd301000000051096450100000004615d178100000004e076ef01000000041b571101000000036c1de381000000036c1de381000000029117550100000000db0a380100000001d03e6f810000000148845781000000014884578100000000db02e501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,21],⟨[0,1,2],[3]⟩⟩,[(52109,.vote 0 1),(33169,.vote 3 4),(4023,.vote 6 7),(839,.successor 1),(839,.gap 3 4),(2776,.nested 6 7),(6246,.late 3 8)],0x1000000052d487601000000052d4a29c10000000492966901000000040dd25f81000000037320528100000004a7562bc100000003e0c66401000000031a38500100000002c28042010000000253aa3c0100000000c68e140100000001f064e5c1000000018d1c28010000000129d51e0100000000c68e1401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,21],⟨[0,1,2,3],[5]⟩⟩,[(63406,.vote 0 1),(23122,.vote 3 4),(5141,.vote 6 7),(2563,.nested 6 7),(5767,.late 5 8)],0x1000000054ca1f94100000004a7a3344100000003b32972c10000000366d02961000000044bf868410000000394a4a50100000002dd50e1c100000002b8a6e5410000000225fd1e8100000000b755980100000001ca4cd441000000016ea3dd010000000112fae5c100000000b751ee81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,21],⟨[0,1,2,3,5],[]⟩⟩,[(2507,.height 7),(71934,.vote 0 1),(22884,.vote 3 4),(1560,.vote 6 7),(1114,.nested 6 7)],0x1000000020607f78100000001c24a0c41000000017a903b4100000001de2d5481000000018e7bb801000000013eca1b81000000012eda848100000000ef187f01000000004fb5460100000000c732df81000000009f5be601000000007784ec81000000004fadf301000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,23],⟨[0,1,2],[3]⟩⟩,[(58975,.vote 0 1),(21899,.vote 3 4),(7737,.vote 6 7),(3505,.nested 6 7),(7886,.late 3 8)],0x1000000073f182cc100000006c5e04d81000000065d7962c1000000058863852100000004a6c4bb210000000534c66b0100000004e571590100000003eac0b64100000003b89d04c100000002f010138100000000faaece0100000001f564ef0100000001780bb34100000000fab27781000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,23],⟨[0,1,2,3],[5]⟩⟩,[(79816,.vote 0 1),(10295,.vote 6 7),(3043,.nested 6 7),(6846,.late 5 8)],0x100000005a1c6641100000004d877d08100000004645a74210000000409b8436100000004ee3bb6c1000000044022030100000003668082c1000000033af8b641000000028cdf028100000000d99c020100000001b34dfd0100000001467a7dc100000000d9a6fe81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,23],⟨[0,1,2,3,5],[]⟩⟩,[(2978,.height 7),(82526,.vote 0 1),(8946,.vote 3 4),(4226,.vote 6 7),(1324,.nested 6 7)],0x1000000026751f9010000000216da9b8100000001c1a7158100000002250f150100000001d953e001000000017aa809010000000167b76701000000011bfc3201000000005ea4840100000000bd665401000000008e0cbf01000000005eb32a01000000000000000,0x78,10⟩,
  ⟨⟨[0,0,1,3,5,15,63,31],⟨[0,1,2],[5]⟩⟩,[(78821,.vote 0 1),(10400,.vote 6 7),(3316,.nested 6 7),(7462,.late 5 8)],0x1000000058a7b19410000000617adf441000000054036a70100000004c98f48410000000466c55e8100000005481e94010000000472a1420100000003b4dbb70100000003856c290100000002c7a69e0100000000ed3c6c010000000163c4a90100000000ed2dc601000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,3,5,15,63,31],⟨[0,1,2,5],[]⟩⟩,[(3064,.height 7),(82981,.vote 0 1),(8359,.vote 3 4),(4234,.vote 6 7),(1362,.nested 6 7)],0x100000002d0c36181000000027919f98100000002264f844100000001cea61c41000000022b2e770100000001d3850f010000000185998c8100000001721dc1810000000124323f01000000006163a401000000009220728100000000616af701000000000000000,0x18,9⟩,
  ⟨⟨[0,0,1,3,5,15,63,47],⟨[0,1,2],[3]⟩⟩,[(37805,.vote 0 1),(24328,.vote 3 4),(24851,.vote 4 5),(4100,.vote 6 7),(2639,.nested 6 7),(6277,.late 3 8)],0x1000000067fbc2341000000061f3fc66100000005cc26044100000005188fe5410000000464f9c64100000004047d696100000003b163a74100000002fdcd884100000003238dd6c1000000025d17908100000000d02b0401000000011b224cc100000000bcc18881000000000000000,0x100000,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,47],⟨[0,1,2,3],[5]⟩⟩,[(69613,.vote 0 1),(8765,.vote 4 5),(7087,.vote 6 7),(4472,.nested 6 7),(10063,.late 5 8)],0x100000008e36845c10000000804dc3a010000000784a7136100000006ff6df50100000006ff6df50100000005df86580100000004bf9ebb0100000004ff97af0100000003bfb39801000000013feb6a0100000001dfcb2601000000013fdcc401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,47],⟨[0,1,2,3,5],[]⟩⟩,[(1686,.height 6),(1686,.height 7),(84754,.vote 0 1),(9596,.vote 3 4),(2279,.vote 6 7)],0x100000002a350dc010000000242d7980100000001e25e54010000000242d7980100000001e25e54010000000181e510010000000181e5100100000001216bcc0100000000607944010000000090b5e6010000000060794401000000000000000,0x28,8⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,3],⟨[0,1,2],[]⟩⟩,[(23053,.height 8),(16192,.vote 6 7),(39592,.vote 7 8),(7558,.nested 6 7),(13605,.nested 7 8)],0x100000018491a5e81000000176e277f1100000015543da7c100000015543da7c1000000125f60f10100000014919ea841000000125f60f1010000000f6a843a410000000f6a843a410000000cabb6a0010000000655def981000000054782f041000000021c9e70010000000dba022e810000000bd374afc10000000bd374afc100000009ece7310100000009ece73101000000080659b241000000080659b2410000000655db5001000000021ca21981000000021c971d01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,5],⟨[0,1,2],[]⟩⟩,[(17732,.height 8),(4048,.vote 4 5),(15206,.vote 6 7),(46736,.vote 7 8),(5814,.nested 6 7),(10465,.nested 7 8)],0x10000001285678f810000001304ee888100000010dbb79bc1000000107febda410000000ecf74cb010000001067e72bc10000000e21bc23010000000bdb911a410000000bdb911a4100000009befbd20100000004df7a3f81000000040f96a4c1000000019fd232010000000ae5d38e81000000098c85bac100000008502c03010000000918b54ac100000007a2735b01000000062c316b41000000062c316b4100000004df853c01000000019fd5db81000000019fd98501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,7],⟨[0,1,2],[]⟩⟩,[(10719,.height 8),(45812,.vote 0 1),(8818,.vote 6 7),(24810,.vote 7 8),(3514,.nested 6 7),(6326,.nested 7 8)],0x10000000ade32eb810000000ae4fc686100000009eadf2c01000000099060ab01000000088af39e81000000099060ab01000000088af39e81000000072b081101000000072b08110100000005e43ed70100000002f22315010000000274634f4100000000fb5e9601000000057fb58901000000049d794681000000049d79468100000003bb3d040100000003bb3d040100000002f223150100000000fb65e90100000000fb574301000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,11],⟨[0,1,2],[]⟩⟩,[(10129,.height 8),(31292,.vote 0 1),(23921,.vote 4 5),(7806,.vote 6 7),(17553,.vote 7 8),(3321,.nested 6 7),(5978,.nested 7 8)],0x10000000b226a6bc10000000b226a6bc10000000a009f68c10000000aaba796c1000000095f1a884100000008ded465c100000007bd0962c100000006c6006b4100000006c6006b410000000591344b8100000002c89851010000000251d2bce100000000ed85aa0100000006080b44c10000000532410b410000000386ac98410000000386ac984100000002c8a34d8100000000ed8cfd0100000000ed895381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,15],⟨[0,1,2],[]⟩⟩,[(8576,.height 8),(45895,.vote 0 1),(17345,.vote 4 5),(6767,.vote 6 7),(13544,.vote 7 8),(2812,.nested 6 7),(5061,.nested 7 8)],0x1000000096d632601000000096d632601000000087806a60100000008c06c958100000007ef430d410000000782aa2601000000068d4da60100000005bc241dc100000005bc241dc100000004b6b19301000000025b58c98100000001f6d3250100000000c921420100000004662d644100000002fc2fb6c100000002fc2fb6c1000000025b4dcd0100000000c916458100000000c9214201000000000000000,0x40010000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,21],⟨[0,1,2],[]⟩⟩,[(2425,.height 8),(62622,.vote 0 1),(25053,.vote 3 4),(3686,.vote 6 7),(4410,.vote 7 8),(644,.nested 6 7),(1160,.nested 7 8)],0x100000002b173060100000002b1730601000000026c11cb01000000022ad6930100000001e57558010000000247e0a80100000001fa33670100000001ac862601000000019bee1a01000000016374180100000000bee3300100000000940ed50100000000486246010000000102266d0100000000d8aa4f0100000000af2e3101000000008a4d4601000000002e1ea401000000002e0ffe01000000000000000,0x88040040000044006206008988180000620100020000,8⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,23],⟨[0,1,2],[]⟩⟩,[(2503,.height 8),(63239,.vote 0 1),(24638,.vote 3 4),(3737,.vote 6 7),(3931,.vote 7 8),(698,.nested 6 7),(1256,.nested 7 8)],0x100000002c3dc288100000002c3dc2881000000027c3fa381000000023921058100000001f184808100000002469aba810000000207fa038100000001b761b08100000001a56a1481000000016bc7710100000000c09aa401000000009799344100000000475a9a0100000000ea8f9b8100000000bda495810000000095b7a3010000000031e570010000000031ecc301000000000000000,0x88200000c40620c002c40c0003102000,8⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,31],⟨[0,1,2],[]⟩⟩,[(4584,.height 8),(68611,.vote 0 1),(10695,.vote 6 7),(14339,.vote 7 8),(633,.nested 6 7),(1139,.nested 7 8)],0x100000004dbf4454100000004dd2d1b3100000004595917010000000457fd7ea100000003d4d746a1000000045c1047c100000003d8ea0fc1000000035de96a01000000034d9e458100000002d724ae8100000001b77efc81000000011fad050100000000c51fde0100000000abf9e1010000000087c51481000000002d3f4081000000002d469381000000000000000,0x20001000000001802010000040000000030000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,47],⟨[0,1,2],[]⟩⟩,[(4402,.height 8),(67136,.vote 0 1),(2227,.vote 4 5),(10966,.vote 6 7),(15243,.vote 7 8),(9,.nested 6 7),(17,.nested 7 8)],0x10000000536dece81000000051a2e2bf100000004ac2d504100000004cc0e04e1000000044e1ccee1000000046c6be70100000003ee7ab1010000000370897b010000000370c7bc8100000002f2c7e08100000001f6863d8100000000fc32fd0100000000fae96601000000000296d78100000000020bae810000000000b371810000000000a4cb81000000000000000,0x4000201000000080202000002000000100000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,63],⟨[0,1,2],[3]⟩⟩,[(34229,.vote 0 1),(15056,.vote 6 7),(14886,.vote 7 8),(6125,.nested 6 7),(11024,.nested 7 8),(18680,.late 3 9)],0x1000000122379dbc100000010e0729a21000000100d0973c1000000100d0973c10000000df6990bc10000000eede68ec10000000df6990bc10000000be028a3c10000000be028a3c10000000a4460fd8100000005222eaa01000000044737abe100000001b6147001000000052223ad8100000001b605ca0100000001b6181981000000000000000,0x800000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,3,5,15,63,63,63],⟨[0,1,2,3],[5]⟩⟩,[(54692,.vote 0 1),(10372,.vote 6 7),(10255,.vote 7 8),(4219,.nested 6 7),(7594,.nested 7 8),(12868,.late 5 9)],0x10000000c7ebec8c10000000b0e96bcc10000000a48ca6741000000099e6eb0c10000000b0e96bcc1000000099e6eb0c1000000082e46a4c1000000082e46a4c100000007129cd881000000038950410100000002f26f1221000000012dc7dc010000000389454481000000012dc08901000000012dc43281000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,63],⟨[0,1,2,3,5],[]⟩⟩,[(4021,.height 8),(80074,.vote 0 1),(1355,.vote 3 4),(6319,.vote 6 7),(4540,.vote 7 8),(1318,.nested 6 7),(2373,.nested 7 8)],0x1000000039b49b1c100000003748560c100000003017ab1c100000003748560c100000003017ab1c1000000028e7002c1000000028e7002c10000000235cbc001000000011ae9898100000000ebb66841000000005e4ca001000000011ae5e001000000005e504981000000005e454d01000000000000000,0x1004081818188860,8⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,127],⟨[0,1,2],[5]⟩⟩,[(88109,.vote 0 1),(4979,.vote 4 5),(3456,.late 5 8),(3456,.late 5 9)],0x100000005d5a3cac100000006150876c10000000572e44901000000053ff2e00100000004e471000100000004e4710001000000041eb000010000000358ef00010000000358ef000100000002932e000100000001ee6280010000000128a1800100000000c5c1000100000000c5c10001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,127],⟨[0,1,2,5],[]⟩⟩,[(1260,.height 7),(1260,.height 8),(87098,.vote 0 1),(10382,.vote 3 4)],0x10000000258d098010000000210b7900100000001c89e8801000000018085800100000001c89e8801000000018085800100000001386c780100000001386c780100000000f053700100000000b43e9401000000006c258c0100000000481908010000000048190801000000000000000,0xb8,9⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,191],⟨[0,1,2],[]⟩⟩,[(14971,.height 8),(41899,.vote 0 1),(30298,.vote 6 7),(8555,.nested 6 7),(4277,.successor 7)],0x10000000e575091410000000e575091410000000caafdb0410000000caafdb0410000000afeaacf410000000caafdb0410000000afeaacf41000000095257ee41000000095257ee41000000085d9368810000000395d0f00100000005f9c566210000000263ea64010000000263e6ba81000000000000000,0x3000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,63,255],⟨[0,1,2],[]⟩⟩,[(8825,.height 8),(63721,.vote 0 1),(27454,.vote 6 7)],0x100000008e05e130100000008e05e130100000007e3e1d80100000007e3e1d80100000006e7659d0100000007e3e1d80100000006e7659d0100000005eae9620100000005eae9620100000004ee6d270100000002f574b10100000002f574b10100000001f8f87601000000000000000,0x100000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,3],⟨[0,1,2],[]⟩⟩,[(51469,.height 8),(48531,.nested 7 8)],0x10000003269bd04c10000002f5cb775b10000002b4e13e3810000002b4e13e38100000024326ac2410000002897d60f0100000024326ac2410000001d16c1a1010000001d16c1a10100000015fb187fc10000000edf6f5e8100000000a81d1c010000002f753a06c100000028ad9f738100000028ad9f738100000021e604e04100000021e604e0410000001b1e6a4d010000001b1e6a4d010000001456cfb9c10000000d8f352681000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,5],⟨[0,1,2],[]⟩⟩,[(25433,.height 8),(63263,.vote 7 8),(11304,.nested 7 8)],0x10000001881e5ad010000001943f17501000000161b725c010000001579bde00100000012f2f34301000000161b725c0100000012f2f343010000000fca742a010000000fca742a010000000ca1f51101000000097975f801000000032877c6010000000b0dd67a01000000097993440100000007e5500e01000000097993440100000007e5500e0100000006510cd80100000006510cd80100000004bcc9a2010000000328866c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,7],⟨[0,1,2],[]⟩⟩,[(17431,.height 8),(17984,.vote 0 1),(56838,.vote 7 8),(7747,.nested 7 8)],0x100000010cbf27fc100000010d44246b10000000f26d14b810000000eb7feef010000000cfcb3a8410000000eb7feef010000000cfcb3a8410000000ad29605010000000ad296050100000008a87861c1000000067e5abe81000000022a1f7801000000067e536b81000000056945844100000005694584410000000454379d010000000454379d01000000033f29b5c1000000022a1bce81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,11],⟨[0,1,2],[]⟩⟩,[(13745,.height 8),(46865,.vote 4 5),(33281,.vote 7 8),(6109,.nested 7 8)],0x10000000e82004d410000000e82004d410000000cf8c0ea410000000da78891410000000bf29744810000000b6f81874100000009e64224410000000888b4ab010000000888b4ab0100000006d3c35e41000000051ed2118100000001b4ef780100000005f952f541000000051ed964810000000369e643010000000369e64301000000028f6cb24100000001b4f32181000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,15],⟨[0,1,2],[]⟩⟩,[(4714,.height 8),(88300,.vote 0 1),(2600,.vote 4 5),(4386,.nested 7 8)],0x1000000049352a481000000046870014100000003f964e18100000004290b5e0100000003c18c0181000000039a17e8810000000313398a8100000002abba2e0100000002abba2e0100000002057cce81000000015f3f6f010000000012c4b001000000037fdb998100000002736c1e0100000002736c1e0100000001d69116810000000139b60f01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,21],⟨[0,1,2],[]⟩⟩,[(3607,.height 8),(70865,.vote 0 1),(17090,.vote 3 4),(6835,.vote 7 8),(1603,.nested 7 8)],0x100000003c32d7c8100000003c32d7c81000000035bfb078100000002fa8429a1000000029351b4a10000000322a54b8100000002affba841000000023d520501000000022663a88100000001caa861c10000000157febe810000000072ab78010000000157f76b81000000011ea3844100000000e54f9d0100000000abfbb5c10000000072a7ce81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,23],⟨[0,1,2],[]⟩⟩,[(5282,.height 8),(79404,.vote 0 1),(12967,.vote 7 8),(2347,.nested 7 8)],0x100000004f8c7c981000000050055a7d1000000046504c2c1000000045ca004a100000003c5817ea10000000475ce3f0100000003ef79354100000003479133010000000325fe3a81000000029fa930c100000001f7c12e8100000000a7f12a0100000001a3ad2241000000014fbdb50100000000fbce47c100000000a7deda81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,31],⟨[0,1,2],[]⟩⟩,[(5473,.height 8),(80868,.vote 0 1),(11226,.vote 7 8),(2433,.nested 7 8)],0x100000005234847c10000000525e486110000000487dbd4010000000484f555e100000003e85fe2e1000000048da8d04100000003f1135d410000000365e4df01000000034316f58100000002b7e877410000000209ec0f8100000000adf34001000000015c0b1f01000000010508574100000000ae058f81000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,3,5,15,63,127,47],⟨[0,1,2],[]⟩⟩,[(6538,.height 8),(72945,.vote 0 1),(7949,.vote 4 5),(9663,.vote 7 8),(2906,.nested 7 8)],0x100000006d1d3270100000006c688d5210000000616c569010000000616c56901000000055bb7ab01000000055bb7ab0100000004a0a9ed0100000003e59c2f01000000040f2e4601000000033f577c81000000026f80b30100000000cfd32001000000019fb4e6010000000137c7ac8100000000cfda7301000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,63],⟨[0,1,2],[3]⟩⟩,[(42458,.vote 7 8),(17705,.nested 7 8),(39837,.late 3 9)],0x10000002519e52e8100000022690122e100000020a626478100000020a62647810000001c326760810000001e41cd59a10000001c3267608100000017bea8798100000017bea8798100000013c98c65410000000ed72aab8100000004f2673801000000076b8a594100000004f25c3b81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,63],⟨[0,1,2,3],[5]⟩⟩,[(43412,.vote 0 1),(25722,.vote 7 8),(9497,.nested 7 8),(21369,.late 5 9)],0x100000013e6c7ea81000000118368af81000000103af06b210000000f20097481000000118368af810000000f200974810000000cbcaa39810000000cbcaa39810000000a9d38854100000007f5ebc38100000002a752400100000003faeae54100000002a7474381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,63],⟨[0,1,2,3,5],[]⟩⟩,[(5084,.height 8),(86536,.vote 0 1),(6120,.vote 7 8),(2260,.nested 7 8)],0x1000000042aa58601000000042aa586010000000399313201000000042aa5860100000003993132010000000307bcde010000000307bcde01000000028672b90100000001e4d4360100000000a197300100000000f278c10100000000a1a5d601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,127],⟨[0,1,2],[3]⟩⟩,[(73170,.vote 0 1),(8945,.vote 4 5),(4471,.vote 7 8),(6707,.late 3 8),(6707,.late 3 9)],0x10000000d314f10810000000bd62e44710000000b7e58f7810000000bfe34e6810000000a7e6dd48100000009b03cf44100000008fea6c281000000077edfb081000000077edfb08100000005ff189e81000000047f518c81000000017fc71201000000017fc71201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,127],⟨[0,1,2,3],[5]⟩⟩,[(83268,.vote 0 1),(3415,.vote 7 8),(4098,.nested 7 8),(9220,.late 5 9)],0x10000000878e6098100000007711cbd8100000006e3638001000000066953718100000007711cbd81000000066953718100000005618a258100000005618a25810000000459c0d981000000036f4737010000000125154c0100000001251c9f01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,127],⟨[0,1,2,3,5],[]⟩⟩,[(1768,.height 7),(1768,.height 8),(88042,.vote 0 1),(5746,.vote 3 4),(2676,.vote 7 8)],0x1000000032953800100000002c4291001000000025efea00100000002c4291001000000025efea00100000001f9d4300100000001f9d430010000000194a9c001000000012f7f500100000000652a700100000000652a7001000000000000000,0x4,7⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,255],⟨[0,1,2],[3]⟩⟩,[(78139,.vote 0 1),(6259,.vote 4 5),(2203,.successor 1),(1101,.successor 3),(12299,.late 3 9)],0x10000000b44ec87010000000aefaa8d7100000009dea54a010000000a3d7f840100000008fd1eea0100000009211deee100000007e0b4db0100000006a062e70100000006df62d501000000057f824401000000041fa1b30100000002bfc12201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,255],⟨[0,1,2,3],[5]⟩⟩,[(87973,.vote 0 1),(1698,.successor 2),(849,.successor 4),(9480,.late 5 9)],0x100000007f4344f810000000701515b0100000007096f530100000006127ac70100000006f11fd90100000005fa3084010000000503412f0100000005646a3b01000000040c51da01000000032dacc801000000021e733001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127,255],⟨[0,1,2,3,5],[]⟩⟩,[(3194,.height 8),(90444,.vote 0 1),(6361,.vote 3 4)],0x100000002db0c7001000000027faae2010000000224495401000000027faae201000000022449540100000001c8e7c60100000001c8e7c601000000016d863801000000011224aa0100000000b6c31c01000000000000000,0x10,7⟩,
  ⟨⟨[0,0,1,3,5,21],⟨[0,1,2],[]⟩⟩,[(4815,.height 5),(68321,.vote 0 1),(25356,.vote 3 4),(1406,.both 3 4),(103,.slope 1 2)],0x100000002bef439210000000301bb1e41000000027214374100000001ab6b00610000000152bc6bc100000001eb63f46100000001c03f33810000000113843a010000000081873c6100000000565d7cc1000000000000000,0x7fe318e182,13⟩,
  ⟨⟨[0,0,1,3,5,23],⟨[0,1,2],[]⟩⟩,[(5635,.height 5),(68238,.vote 0 1),(26118,.vote 3 4),(10,.both 3 4)],0x100000003c684426100000003c6dda6c10000000325a5adc10000000284098c2100000001e320334100000001e52647610000000143aa728100000001426ff20100000000009d4041000000000000000,0x30c0,6⟩,
  ⟨⟨[0,0,1,3,5,31,3],⟨[0,1,2],[]⟩⟩,[(17158,.height 6),(38997,.vote 3 4),(36219,.vote 5 6),(7626,.nested 5 6)],0x10000000eea1051010000000e7cf912010000000cc89fbf810000000aa72f2e010000000885be9c810000000a3a17ef010000000885be9c8100000006644e0b0100000002216ce80100000006645cb1010000000553a293810000000442e8760100000003322e588100000003322e58810000000221743b01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,31,5],⟨[0,1,2],[]⟩⟩,[(18132,.height 6),(37248,.vote 3 4),(36562,.vote 5 6),(8059,.nested 5 6)],0x10000000edc3b0e810000000fc2ccef810000000d8265bb410000000aceb5968100000009019752c10000000b41fe870100000009019752c100000006c1301e81000000024061b60100000006c146178100000005a10fbe410000000360a30bc10000000480d965010000000360a30bc100000002406cb281000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,3,5,31,7],⟨[0,1,2],[]⟩⟩,[(9219,.height 6),(38285,.vote 0 1),(28432,.vote 3 4),(19966,.vote 5 6),(4097,.nested 5 6)],0x1000000078e3ccb8100000007c8d8750100000006de6450c1000000057eb8d981000000049444b541000000057eb8d981000000049444b541000000036f34e7810000000125154c0100000002dc99c6c100000001b78f774100000001b78f774100000001250a4f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,31,11],⟨[0,1,2],[]⟩⟩,[(4258,.height 6),(60750,.vote 0 1),(25297,.vote 3 4),(7803,.vote 5 6),(1892,.nested 5 6)],0x10000000391ae9681000000038aea6901000000031117e30100000002a4cdb801000000021d72d701000000027c34a7010000000202622101000000019617f6010000000087623401000000010ea71c0100000000cafd55010000000087538e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,31,15],⟨[0,1,2],[]⟩⟩,[(3561,.height 6),(61597,.vote 0 1),(24913,.vote 3 4),(8346,.vote 5 6),(1583,.nested 5 6)],0x100000002eb1cfc8100000002f66f8bc100000002908e00c1000000021f59e68100000001c4caeac1000000021407574100000001ae25cc41000000015396d08100000000712e9c0100000000a9d664c10000000071399881000000000000000,0x200040000,6⟩,
  ⟨⟨[0,0,1,3,5,31,21],⟨[0,1,2],[]⟩⟩,[(5145,.height 5),(5145,.height 6),(45452,.vote 0 1),(39097,.vote 3 4),(5161,.vote 5 6)],0x1000000080ccb7a01000000080ccb7a0100000006e665440100000005bfff0e01000000049998d80100000005bfff0e01000000049998d801000000037332a2010000000126663601000000024ccc6c0100000001b99951010000000126663601000000000000000,0x600,5⟩,
  ⟨⟨[0,0,1,3,5,31,23],⟨[0,1,2],[]⟩⟩,[(4942,.height 5),(4942,.height 6),(46534,.vote 0 1),(38484,.vote 3 4),(5099,.vote 5 6)],0x100000007bb7c0c0100000007bb7c0c0100000006a0b378010000000585eae401000000046b2250010000000585eae401000000046b225001000000035059bc01000000011ac8940100000001a82cde01000000011ac89401000000000000000,0xc00,5⟩,
  ⟨⟨[0,0,1,3,5,31,31],⟨[0,1,2],[]⟩⟩,[(2916,.height 5),(2916,.height 6),(62568,.vote 0 1),(27053,.vote 3 4),(4547,.vote 5 6)],0x1000000048ffbe801000000048ffbe80100000003e92110010000000342463801000000029b6b60010000000342463801000000029b6b600100000001f490880100000000a6dad80100000000a6dad801000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,3,5,31,63],⟨[0,1,2],[]⟩⟩,[(5541,.height 6),(59516,.vote 0 1),(34943,.vote 3 4)],0x10000000455b479010000000455b4790100000003b72cfa010000000318a57b01000000027a1dfc010000000318a57b01000000027a1dfc0100000001db967d01000000013d0efe01000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,3,7,3],⟨[0,1,2],[5]⟩⟩,[(6904,.height 5),(60704,.vote 0 1),(11118,.vote 3 4),(17755,.vote 4 5),(1323,.both 3 4),(2195,.nested 4 5)],0x100000004ce5e281100000004d799fa8100000004275728a1000000031e5a97b10000000271c32c6100000001affc19c1000000010d737e01000000011f49ef1100000000fefcaea1000000007cb9dcb10000000056dc30610000000051444de1000000000000000,0x420c,6⟩,
  ⟨⟨[0,0,1,3,7,5,3],⟨[0,1,2],[]⟩⟩,[(5635,.height 6),(55978,.vote 0 1),(12077,.vote 3 4),(10966,.vote 4 5),(6859,.vote 5 6),(1667,.both 3 4),(2667,.nested 4 5),(4151,.both 5 6)],0x1000000041c1932d100000004ad0ef9a100000003ffc65f4100000002c1313e9100000002663f904100000001ffe549c100000001331e7e21000000027a04967100000001ffebbbc100000000fff1f77100000000fff68b5100000000665f7f61000000024f6b75a100000002664861c1000000015ae300c1000000013321122100000000fff68b5100000000665f7f61000000013329e3a10000000066621361000000006665bce1000000000000000,0x1e7a4d901218c6a00400,9⟩,
  ⟨⟨[0,0,1,3,7,5,5,3],⟨[0,1,2],[]⟩⟩,[(11795,.height 7),(13696,.vote 3 4),(19694,.vote 4 5),(16743,.vote 5 6),(14360,.vote 6 7),(3067,.both 3 4),(4907,.nested 4 5),(6559,.nested 5 6),(9177,.both 6 7)],0x10000000ad38ad5d10000000ca06146610000000b09cf5bc100000007fd21e351000000075be209c10000000641548db1000000046a5997a100000006f164693100000005e321e7e100000003adf876d100000003adfd0ab10000000235325be100000007798e1c2100000006412f40d100000003addca681000000034fb8fb8100000001d6f16461000000048822222100000003adf0c61100000001d6f92a4100000001d6fdbe2100000000bc661ea100000006c7592d61000000075bd0c2a100000004ad565981000000046a498f4100000003adef22810000000235273bc100000003adf0c61100000001d6f92a4100000001d6fdbe2100000000bc661ea1000000046a384821000000023517336100000001d6efd5f100000000bc5afe810000000235274ca100000000bc61366100000000bc64dfe1000000000000000,0x20819614048a00000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,5,5],⟨[0,1,2],[]⟩⟩,[(14261,.height 7),(14071,.vote 3 4),(16462,.vote 4 5),(17104,.vote 5 6),(9494,.vote 6 7),(3914,.both 3 4),(6263,.nested 4 5),(8372,.nested 5 6),(10059,.nested 6 7)],0x10000000d140aa8e1000000104ec0ef010000000e16943bc100000009d38f3ea1000000096462a44100000007fbaf359100000005a29d15010000000915f2161100000007838cb38100000004b236f31100000004b229377100000002d14e8a81000000098e2e602100000007fbc8133100000004b23b86f10000000439f44061000000025919d60100000005cc6b702100000004b23d8131000000025921b0f1000000025913f55100000000f070bc010000000b2454e5010000000964608fc100000005a29fb44100000004b224a39100000002d14ae10100000005cc65f1e100000004b238ed5100000002591d1d1100000002590f617100000000f06d128100000006ea6a11c100000005a2ac45c100000002d1587cc1000000025913f55100000000f070bc0100000003a0df7fc100000002d15a11c100000000f07704c100000000f06c0841000000000000000,0xc1a1018a010000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,3,7,5,5,7],⟨[0,1,2],[]⟩⟩,[(11277,.height 7),(13522,.vote 3 4),(20864,.vote 4 5),(19208,.vote 5 6),(12460,.vote 6 7),(2932,.both 3 4),(4691,.nested 4 5),(6271,.nested 5 6),(8774,.both 6 7)],0x10000000a1011ee410000000c1272dbc10000000a8dbc63c1000000077e76bbc100000007092f264100000005fb0370410000000438bbe54100000006a33bb6f100000005a0dc7ee10000000384929cd100000003849730b1000000021c5ef74100000007258e2bb100000005fae7879100000003848d85b1000000032a82e42100000001c24c97d1000000045517b1b100000003847fdcd100000001c243797100000001c2480d5100000000b41fa7c100000007091e1d010000000438b08741000000038494a521000000021c5cee0100000003847fdcd100000001c243797100000001c2480d5100000000b41fa7c100000004389f7e01000000021c51900100000001c24581c100000000b41d9e81000000021c46a28100000000b416530100000000b419fc81000000000000000,0x20ccc0a0b32000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,5,11],⟨[0,1,2],[]⟩⟩,[(7376,.height 7),(18548,.vote 3 4),(23830,.vote 4 5),(25719,.vote 5 6),(15078,.vote 6 7),(1675,.nested 4 5),(3015,.nested 5 6),(4759,.both 6 7)],0x100000007cd6c69a10000000871a0bcb100000007730bbd8100000006275d89a10000000575e1bf21000000037d89d7f10000000364b3ed61000000042246291100000003990c36a100000002d3eb0cc100000001f82e041100000001cb544621000000047c22ff3100000003b97559b10000000295789b1100000001d395e5010000000169f530d1000000029cea5531000000021623c4f10000000169f530d100000000eaa05ab100000000a9c2c961000000032b70ff7100000002ced699a100000001676b9141000000012b8415510000000077ceb36100000001676a7f810000000077ce2a810000000077ce2a81000000000000000,0x3100201dd0019a81073ba00000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,7,5,5,15],⟨[0,1,2],[]⟩⟩,[(7527,.height 7),(18565,.vote 3 4),(24133,.vote 4 5),(25656,.vote 5 6),(14412,.vote 6 7),(1721,.nested 4 5),(3097,.nested 5 6),(4889,.both 6 7)],0x100000007df8947c1000000089cc8d8510000000798b188810000000630d67dc1000000059082e8e1000000038bd64e110000000373c47ea100000004369b39f100000003aa5641d100000002e084ba3100000001fec021f100000001d21e87e100000004959d9dd100000003cf13335100000002a3da086100000001db00a00100000001702f372100000002a97667d1000000022070e41100000001704186a100000000ecb3c35100000000ab825ea100000002e2796e6100000001713d62c10000000133becda1000000007b19caa100000001712c0e81000000007b09cd81000000007b187381000000000000000,0x60080672003350863ba002100000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,7,5,5,23],⟨[0,1,2],[]⟩⟩,[(8837,.height 7),(9971,.vote 3 4),(26520,.vote 4 5),(30902,.vote 5 6),(15262,.vote 6 7),(2326,.both 3 4),(1997,.nested 5 6),(4186,.both 6 7)],0x1000000094e07e84100000009f1d075a100000008e7ae9581000000074a975a8100000006ac49964100000006ab5ffc1100000004ffc52ac100000003ffbc55e10000000358175881000000023a5e93e1000000042a8416a100000002c655e4c100000004f1041aa1000000042e5064a10000000281c7b9a100000003562d4841000000021537ae3100000002b5ab74a1000000023a62d361000000011cb051e1000000021544b301000000011bbcc84100000002ca4b3f3100000001ac8ed20100000001652c2201000000008edc54410000000165246c91000000008ed62981000000008ee093c1000000000000000,0x10c20019200c98119300040000000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,5,31],⟨[0,1,2],[]⟩⟩,[(6974,.height 7),(14224,.vote 3 4),(29871,.vote 4 5),(29578,.vote 5 6),(13457,.vote 6 7),(1904,.nested 5 6),(3992,.both 6 7)],0x100000007c6a11081000000081eae6e81000000074123fd01000000063792dc8100000005860f1a0100000003f651f78100000003cafa3701000000032a00b40100000002b29ee441000000023b3d1481000000023b3d148100000001ff1b4d010000000429070f81000000038f9e9981000000025ccdad8100000002104b4801000000019481afc1000000020849ef8100000001b2f91d810000000108577981000000010857798100000000bb6bab010000000198b73601000000008843f70100000000882f4801000000000000000,0xc2019c940985999000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,5,37],⟨[0,1,2],[]⟩⟩,[(8279,.height 6),(14448,.height 7),(38603,.vote 4 5),(12450,.vote 5 6),(7712,.both 3 4),(12339,.nested 4 5),(6169,.successor 5)],0x100000012691849010000001506c6636100000011943b95210000000d889288410000000cf3f57a810000000bb83282010000000766db02010000000fdff4ba710000000cf409e0610000000853bdadc10000000853c32c0100000004a05209010000000cb2ff86610000000a2d51ed210000000679e90781000000062b03440100000002c688f9010000000a961b45610000000853b9fcc100000004a04a61a100000004a04ef58100000001d9ba6a010000000a961b45610000000853b9fcc100000004a04a61a100000004a04ef58100000001d9ba6a0100000006391f056100000004a0474e2100000001d9b44a8100000001d9b7f401000000000000000,0x380193ba000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,3,7,5,5,39],⟨[0,1,2],[]⟩⟩,[(8116,.height 6),(14164,.height 7),(39371,.vote 4 5),(12644,.vote 5 6),(7560,.both 3 4),(12096,.nested 4 5),(6048,.successor 5)],0x1000000120c6f0181000000149cf4bb81000000113bc360810000000d447b76810000000cb2ca0d010000000b7d2dbf8100000007419ae0010000000fdf21e0010000000cb2bd99810000000829c6c3810000000829c6c381000000048900cc010000000c73267f8100000009fa2880810000000659628901000000060bf9978100000002b89a14010000000aa2bd4a010000000829bf4b010000000488fa92410000000488fa924100000001d066b8010000000829bf4b010000000488fa92410000000488fa924100000001d066b8010000000488f4588100000001d061bd0100000001d061bd01000000000000000,0x70064ec54000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,5,47],⟨[0,1,2],[]⟩⟩,[(5027,.height 6),(13220,.height 7),(12538,.vote 3 4),(48573,.vote 4 5),(8942,.vote 5 6),(6082,.nested 4 5),(3041,.successor 5),(2576,.slope 6 7)],0x10000000f7b9d0f01000000113b3b83410000000eaead11c10000000bfc58d3810000000a74cd3b01000000070ebc6a01000000055bb058010000000c99026ac10000000a4861290100000006ed6b5c81000000052f52ec0100000003875e35010000000b060522410000000952fcb9c100000005f2a2ec010000000366182401000000028c921b01000000087f26610100000006cc1df881000000043f950541000000028c921b0100000001b30c1201000000043f95054100000001b30c120100000001b304bf01000000000000000,0x1d600069d950c0000000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,5,55],⟨[0,1,2],[]⟩⟩,[(1002,.height 6),(16834,.height 7),(15524,.vote 3 4),(45076,.vote 4 5),(7084,.both 3 4),(5251,.nested 4 5),(2626,.successor 5),(6603,.slope 6 7)],0x10000000b50f36c810000000d0b840a410000000b0cc9b6e1000000073692d50100000006828aa10100000007137ed641000000031c2309010000000a86c0c8410000000835982281000000031c1a990100000004cf37c8e10000000168eb0501000000091e09084100000007a66dbe8100000004400aed0100000005aa93d141000000028cccb301000000076aac654100000005f3186e81000000028cc44301000000043fe172e100000001b3295e01000000043fe172e100000001b3295e0100000001b3249781000000000000000,0x780074e2038cc00200000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,5,63],⟨[0,1,2],[]⟩⟩,[(838,.height 6),(14135,.height 7),(26974,.vote 3 4),(51405,.vote 4 5),(6649,.slope 6 7)],0x10000000a9900cf010000000a0a2bde0100000008c8ebe08100000007ff8c5d0100000006532ad60100000004a6c94f0100000002fa67c80100000007ff8c5d0100000006532ad60100000002fa67c80100000002fa67c801000000014e06410100000006b168d00100000005db3bb601000000042ee182010000000358b468010000000282874e0100000005050e9c01000000042ee182010000000282874e010000000282874e0100000001ac5a340100000001ac68da01000000000000000,0xf38000398e01e3300080000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,5,69],⟨[0,1,2],[]⟩⟩,[(14858,.height 3),(30742,.height 7),(2336,.gap 3 6),(13755,.nested 4 5),(24760,.nested 5 6),(13548,.successor 6)],0x10000001fea15716100000025f39345610000001ebeda5ac100000015b8d4b16100000015233885a100000015233d19810000000ccf94c1010000001ae6ea3b6100000015232636210000000ccf7949c10000000ccf7ec80100000005c3c5da0100000021a0c166710000001ae703dde1000000114b6208c1000000114b678701000000099bb16581000000169414b2e1000000114b4c0fc1000000099b9a8221000000099b9f160100000003d7d93c0100000016942e5561000000114b6208c1000000099bacd1a1000000099bb1658100000003d7e7e2010000000d7371e961000000099b9a822100000003d7d5928100000003d7d93c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,7,5,5,71],⟨[0,1,2],[]⟩⟩,[(14634,.height 3),(30780,.height 7),(2527,.gap 3 6),(13729,.nested 4 5),(24712,.nested 5 6),(13619,.successor 6)],0x10000001fceff3d2100000025e0afe9d10000001eaf883c4100000015a86319210000001518a80de10000001518a37a010000000cc9225d010000001ad99350a10000001518a80de10000000cc927db410000000cc9225d0100000005c0e21b0100000022237ac3410000001ad9bf42a10000001142d7c1410000001142d243010000000996e697010000001703ca57010000001142d7c1410000000996eb2ae10000000996e6970100000003d5f5d6010000001142d7c1410000000996eb2ae10000000996e6970100000003d5f5d6010000000996eb2ae100000003d5f97f8100000003d5f5d601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,7,5,5,79],⟨[0,1,2],[]⟩⟩,[(21884,.height 7),(7078,.gap 3 6),(27856,.nested 4 5),(28803,.nested 5 6),(14379,.successor 6)],0x10000000fd55b9b610000001636a4f1e10000001093e512a10000000afc1b4ac10000000c85259401000000054e65542100000002d4a7798100000010c45d37010000000c0ab93f0100000008cada43010000000297714f0100000000ec93f7010000001af2c2c3810000001484387b410000000fa7a5562100000007a723eac1000000045f9269a100000014a97590010000000f24072f010000000b234ba40100000004192a6d0100000001ad7086010000000b6cda350100000001d237ce8100000007c86a9801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,5,5,87],⟨[0,1,2],[]⟩⟩,[(24848,.height 7),(24477,.gap 3 6),(14437,.nested 4 5),(18119,.nested 5 6),(18119,.successor 6)],0x10000000af4e3c20100000017392c6aa1000000118304e4a10000000567136201000000084bb56f010000000a17abfba100000002c0db1d8100000011a24ded210000000cd7170e6100000004f3972c8100000006638f9d0100000000d5bf3d010000001b7c9422c10000001510853ac10000000a377000810000000ce4ac3aa1000000042ca54da10000001525358e210000000fa4174d61000000064a2b5e81000000087aa87a010000000181095601000000092214e3a100000001d5e14e81000000057895ce01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,3,7,5,5,95],⟨[0,1,2],[]⟩⟩,[(23079,.height 7),(3307,.vote 5 6),(22734,.gap 3 6),(15558,.nested 4 5),(17660,.nested 5 6),(17660,.successor 6)],0x10000000a5920e14100000015c89940c1000000104d73ee410000000530899741000000080d8469c100000008d4ec630100000002376d3b01000000115623f0c10000000c95728d41000000051b50da0100000005d75ef10100000000aec7a70100000018a03e1bc10000001293edb341000000097a1852810000000a557e18010000000355bab00100000013871292c10000000e353619410000000629e9500100000006e5f76701000000013613e2010000000174e7de01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,5,5,101],⟨[0,1,2],[]⟩⟩,[(16944,.height 3),(33425,.height 7),(6076,.gap 3 6),(18416,.nested 4 5),(14733,.nested 5 6),(10405,.successor 6)],0x100000020ced467210000002697583e610000001edf7c8aa1000000158cb1412100000014950552e100000014950552e10000000a4a84f3610000002404ad2a010000001c4cd34b010000001126c887010000001126c8870100000007b7e1320100000024048c34810000001c4cb7d3c10000001126bbb5c10000001126bbb5c100000007b7d635810000001e3aa34f01000000172777a4010000000cdd0994010000000cdd09940100000005253708010000001202409c010000000cdd09940100000005253708010000000525370801000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,3,7,5,5,103],⟨[0,1,2],[]⟩⟩,[(16719,.height 3),(33457,.height 7),(6257,.gap 3 6),(18381,.nested 4 5),(14705,.nested 5 6),(10481,.successor 6)],0x100000020b39d3d6100000026844d0f810000001ed03da601000000157c853d61000000148ad5e6e1000000148ad23d610000000a456993e100000023f2e7e8a10000001c3eda53e1000000111e587e41000000111e53000100000007b40bc00100000023f2f2e5210000001c3ee37ba1000000111e5cc401000000111e5745c100000007b40f69810000001ed0365301000000171c28be410000000cd6c2d3e10000000cd6be40010000000522b280010000000cd6c2d3e10000000522b629810000000522b28001000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,3,7,5,5,111],⟨[0,1,2],[]⟩⟩,[(39421,.height 7),(8018,.vote 4 5),(23892,.nested 4 5),(19113,.nested 5 6),(9557,.successor 6)],0x1000000202ca7fc0100000024b6b41d810000001e09d605c10000001cd63c99a10000001ab36aa36100000010b019d6410000000d59ae73e1000000216066f1810000001ab3835b8100000016404230010000000d59bc2f810000000a034e0e0100000021602072a10000001ab349ade1000000175ce1f5010000000d599c24610000000a03346b810000001ced0d5c01000000164031190100000010b026a7810000000a033f680100000006acd4f00100000006ace39601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,7,5,5,119],⟨[0,1,2],[]⟩⟩,[(25473,.height 7),(25123,.gap 3 6),(12503,.nested 4 5),(18450,.nested 5 6),(18450,.successor 6)],0x10000000b1a77342100000017f9d0e6210000001239174e410000000568e38e21000000084c208ce10000000af33575c1000000034d34120100000010f5b868610000000c5dca3321000000046f44a981000000068e88970100000000dcf4f1010000001c694c7e2100000015e9a863410000000a74d921e10000000de4dc07c100000004b702240100000014a6497d610000000f4f70c52100000005d912bb8100000008c144a6010000000191dbfa01000000059d8cb201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,5,5,127],⟨[0,1,2],[]⟩⟩,[(24624,.height 7),(24290,.gap 3 6),(13502,.nested 4 5),(18792,.nested 5 6),(18792,.successor 6)],0x10000000ae220e6c100000017c03226c100000011ff11ca41000000056121c6c100000008583449410000000a6a633701000000030898980100000010fa87cac10000000c5729ba410000000492d10101000000063af68c0100000000b9f76c010000001acbc22cd10000001468fc6f810000000a1cfd5f410000000c2f2c4d010000000430152001000000135c9d6ec10000000e1bf2d04100000005ba4d89010000000762731401000000014db5b001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,5,7],⟨[0,1,2],[]⟩⟩,[(4126,.height 6),(51835,.vote 0 1),(12524,.vote 3 4),(16078,.vote 4 5),(11879,.vote 5 6),(699,.both 3 4),(1118,.nested 4 5),(1741,.both 5 6)],0x1000000037084a0d100000003bbf06c210000000340d6298100000002817c96f100000002303a5e8100000001cb5df301000000014a8e6b6100000001ba4ce0810000000154aed67100000000e59c06e100000000e5aaace1000000008fcafd210000000101aa35010000000080d96721000000006b625b41000000002af871210000000080c0e1a1000000002ae884e1000000002aefd7e1000000000000000,0xaa199cc0000063a8000030cc8000080,9⟩,
  ⟨⟨[0,0,1,3,7,5,11,3],⟨[0,1,2],[]⟩⟩,[(10390,.height 7),(18358,.vote 0 1),(6417,.vote 3 4),(15908,.vote 4 5),(13317,.vote 5 6),(15294,.vote 6 7),(4756,.nested 0 1),(207,.successor 3),(2688,.nested 4 5),(5634,.both 5 6),(7030,.nested 6 7)],0x10000000ad2d6e5c100000009e6912a9100000009e6941a7100000008c51daec10000000782b8b9410000000541e7bc610000000481a37fc100000004e1b9eca10000000541def62100000003c158b7d1000000030116b6210000000240d10641000000047929d6a100000003c151602100000001e0a8b01100000001e0a6e00100000000c042c00100000007118925c1000000068567ba710000000563f14ec10000000481adb94100000002a0fe1c610000000240db3fc1000000030116b62100000001e0b1d7d100000001206fd62100000000c04b864100000002c2e8f8e10000000240cb268100000000c044334100000000c042c001000000000000000,0x112014840000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,11,5],⟨[0,1,2],[]⟩⟩,[(4045,.height 7),(52388,.vote 0 1),(6924,.vote 3 4),(14483,.vote 4 5),(7239,.vote 5 6),(8895,.vote 6 7),(180,.successor 3),(935,.nested 4 5),(1961,.both 5 6),(2950,.both 6 7)],0x100000004178645a1000000045141a23100000003d1a9c0c10000000325c49fa100000002bde08de100000001f0ee5bf100000001aa0950a10000000248d0210100000001eab28fe10000000162ef7f71000000012005859100000000d9126fe1000000019f3b4a710000000158d040e100000000b186047100000000b16caf51000000004b102fc100000002b4689b91000000025a58d20100000001919fcee100000000ea35b4d100000000c8d8c1610000000144236eb1000000010b8df57100000000a747081100000000645d0e310000000042f2106100000000c8c99dc10000000042f4a0a10000000042e05c81000000000000000,0x40000380001a18a040000000000001c0001a4634444066000e032304800000700c8c12000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,3,7,5,11,7],⟨[0,1,2],[]⟩⟩,[(2693,.height 5),(2833,.height 7),(57826,.vote 0 1),(7035,.vote 3 4),(14150,.vote 4 5),(6172,.vote 5 6),(6597,.vote 6 7),(53,.successor 3),(1197,.nested 4 5),(1443,.both 6 7)],0x1000000052b4fcce1000000055097b35100000004ae7b4a0100000003ec142ae100000003580e7da1000000025739fb810000000201a0ce6100000002ce92c4c1000000025743637100000001ac0a36a100000001566ae8a10000000100d0d8a1000000021540334100000001ac07ff7100000000d602439100000000d606d77100000000559af2e10000000302748ba10000000201a2b221000000012b9ba9710000000100cff5c1000000015671d93100000000d606d771000000008067897100000000559af2e10000000100d1d98100000000559a100100000000559db981000000000000000,0xe0068d01000001c019302400c00030000,7⟩,
  ⟨⟨[0,0,1,3,7,5,11,11],⟨[0,1,2],[]⟩⟩,[(5256,.height 7),(57819,.vote 0 1),(7746,.vote 3 4),(12783,.vote 4 5),(4573,.vote 5 6),(4016,.vote 6 7),(1382,.nested 4 5),(2896,.both 5 6),(3528,.nested 6 7)],0x100000005aee39c8100000005cf76bb8100000005291d1e010000000482236c8100000003dc69e30100000002369cfd01000000025110ba0100000002ea4209410000000275504ac100000001ee4465c1000000014cc2ef01000000012890be01000000024cb2950100000001ee2f734100000000f71c4d8100000000f72818410000000062e0800100000002c5312c810000000250e7e30100000001286f3a0100000000f71325c10000000062cfbe01000000016b5a1381000000012878a9010000000062cfbe010000000062d92d01000000000000000,0x3000952200300944181801800,6⟩,
  ⟨⟨[0,0,1,3,7,5,11,15],⟨[0,1,2],[]⟩⟩,[(4172,.height 7),(53189,.vote 0 1),(8945,.vote 3 4),(14989,.vote 4 5),(7697,.vote 5 6),(5191,.vote 6 7),(959,.nested 4 5),(2009,.both 5 6),(2850,.both 6 7)],0x1000000045914d721000000048131481100000003febf2781000000036a5b8f2100000002f9dae66100000001e1caff7100000001d48aac21000000025436ab4100000001f4087a01000000018684979100000001217e8ed100000000f3d2426100000001bcd4d511000000016e9b964100000000c333fb5100000000c347e9b10000000057a1b741000000019b54096100000000cda5866100000000ab704d7100000000448ed3e100000000cda78dc1000000004487dea1000000004497d081000000000000000,0x880296482000000980296a4a4980100018028d488300080020040,7⟩,
  ⟨⟨[0,0,1,3,7,5,11,23],⟨[0,1,2],[]⟩⟩,[(1472,.height 5),(1472,.height 6),(1472,.height 7),(51532,.vote 0 1),(16157,.vote 3 4),(16053,.vote 4 5),(8555,.vote 5 6),(3287,.vote 6 7)],0x1000000047115c001000000047115c00100000003f2be0001000000037466400100000002f60e8001000000024d99800100000001f95f000100000001cf41c001000000017b0740010000000126ccc0010000000150ea000100000000fcaf800100000001a52480010000000150ea000100000000d2924001000000007e57c00100000000543a80010000000126ccc00100000000fcaf8001000000007e57c00100000000543a800100000000543a8001000000000000000,0x80000902420800800008020100000000000000100,7⟩,
  ⟨⟨[0,0,1,3,7,5,11,31],⟨[0,1,2],[]⟩⟩,[(1688,.height 6),(1442,.height 7),(47278,.vote 0 1),(14039,.vote 3 4),(18430,.vote 4 5),(10739,.vote 5 6),(5540,.vote 6 7),(844,.both 5 6)],0x10000000359ea8381000000035f3d90c10000000303ea690100000002a6d0e781000000024d44198100000001cf253341000000019311168100000001832793c10000000141c069c100000001021f998100000001187ee3c100000000d8de1381000000013d01570100000000fd6086c100000000a7f1c961000000007bc492010000000052830c01000000009b87f2810000000033d7fb810000000033d7fb81000000000000000,0x6000126020242380000800012404092000000500000404004020000008000000000000030000,8⟩,
  ⟨⟨[0,0,1,3,7,5,11,37],⟨[0,1,2],[]⟩⟩,[(17099,.height 7),(10733,.vote 3 4),(56681,.vote 4 5),(3130,.vote 5 6),(5123,.nested 4 5),(831,.successor 5),(6403,.slope 6 7)],0x10000000b883429010000000c902dfae10000000a6a8e3ea10000000880b7614100000006d3ed7b81000000033fdefc010000000288ae030100000008a55f8901000000070cdd97e1000000048ba1b5a100000002347ad601000000017d49dd01000000065b24764100000005658b89810000000288ae0301000000048ba1b5a100000002347ad60100000007280aaf8100000005b9a33f4100000003940298a1000000022592eb01000000016e61f201000000016e6cee81000000000000000,0xf81e65dcc688e000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,11,39],⟨[0,1,2],[]⟩⟩,[(17119,.height 7),(10935,.vote 3 4),(57923,.vote 4 5),(2612,.vote 5 6),(4962,.nested 4 5),(247,.successor 5),(6202,.slope 6 7)],0x10000000b7fe5b2010000000c620c97c10000000a4db68441000000087c0bb38100000006bcd32d01000000034597d401000000029427060100000009b81130c10000000723e6814100000004b6d0b3c100000002628ad40100000001b11a06010000000667b949810000000559f19101000000029427060100000004b6d0b3c100000002628ad401000000058b98bf8100000003773d2dc10000000214526a010000000162e19c010000000162e8ef01000000000000000,0x3e03cc7731a21c0000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,11,47],⟨[0,1,2],[]⟩⟩,[(306,.height 6),(12974,.height 7),(23848,.vote 0 1),(9727,.vote 3 4),(44766,.vote 4 5),(150,.vote 5 6),(3794,.nested 4 5),(4437,.slope 6 7)],0x100000009357ba00100000009e9557ec1000000085240d94100000006be625881000000055d93be010000000375160801000000022f6a7301000000083a3fd44100000006369f18c100000003e198f6410000000308829f01000000018c90ff0100000004fb83fb8100000004226826010000000203a4650100000003b5d2e84100000001e87db60100000002a674b141000000010f658a01000000010f5e3701000000000000000,0x7c0ec774689800000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,3,7,5,11,55],⟨[0,1,2],[]⟩⟩,[(484,.height 6),(7691,.height 7),(41621,.vote 0 1),(8529,.vote 3 4),(36052,.vote 4 5),(2020,.vote 5 6),(3603,.slope 6 7)],0x10000000628cbab0100000006358e4501000000054baac8010000000461c74b010000000377e3ce0100000002190ae90100000001a41cd4010000000461c74b010000000377e3ce0100000001a41cd401000000012f276c0100000000ba39570100000002bdc070010000000248cb0801000000015ee03801000000015ee0380100000000e9ead001000000015eca3f0100000000e9dc2a01000000000000000,0x3c0e6c8c000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,11,63],⟨[0,1,2],[]⟩⟩,[(466,.height 6),(7491,.height 7),(49405,.vote 0 1),(7883,.vote 3 4),(31242,.vote 4 5),(3513,.slope 6 7)],0x10000000555d2e10100000005c7a9f20100000004e403230100000004430d1501000000035f664601000000027bbf7701000000019818a80100000004430d1501000000035f664601000000019818a801000000019818a80100000000b471d90100000002aade740100000002390eb60100000001556f3a0100000001556f3a0100000000e39f7c0100000000e3ae2201000000000000000,0xf019a48000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,11,75],⟨[0,1,2],[]⟩⟩,[(16716,.height 7),(8647,.vote 3 4),(22552,.vote 4 5),(18655,.vote 5 6),(4829,.successor 3),(6439,.nested 4 5),(13496,.both 5 6),(8667,.successor 6)],0x10000001114715a0100000011031c6ba10000000f6495f7e10000000dcfd52b410000000bb1d5568100000007324b7381000000064c17d20100000008dda31fc1000000082564fc8100000005ff446c410000000399298c8100000002b2e7ea010000000ab736008100000008fed02da1000000047f6a60c1000000047f669b2100000001cc914601000000069d5f0fc10000000565aede8100000001cc90a10100000001cc8d9c81000000000000000,0xd61220000,5⟩,
  ⟨⟨[0,0,1,3,7,5,11,79],⟨[0,1,2],[]⟩⟩,[(16560,.height 7),(8706,.vote 3 4),(22800,.vote 4 5),(18813,.vote 5 6),(4784,.successor 3),(6379,.nested 4 5),(13371,.both 5 6),(8586,.successor 6)],0x100000010ef932e2100000010e0685f310000000f45c010010000000daec349a10000000b95d3d7e1000000072106d3d1000000063cfbb7a100000008cb593b410000000814d9df0100000005f0e204f100000003907ceff100000002ac6691e10000000b0269e8a100000008e978c4d10000000474beac510000000474ac062100000001c846a4010000000558e6c64100000001c851e5e100000001c842fa81000000000000000,0xd61220000,5⟩,
  ⟨⟨[0,0,1,3,7,5,11,95],⟨[0,1,2],[]⟩⟩,[(16877,.height 7),(1745,.vote 3 4),(39835,.vote 4 5),(32647,.vote 5 6),(305,.successor 3),(8286,.both 5 6),(305,.slope 1 2)],0x10000000f30e05f810000000f652d5a410000000d682c05e10000000d9c6ad0c10000000bd3bda2c100000008d863142100000007d9c951410000000759702781000000065aebe781000000055080f57100000004de606b6100000003dfd4ffc10000000d4e0cdb810000000aa101eae100000007335bcc7100000005a890850100000003c5b5ae0100000001fcfa28c1000000000000000,0x44600000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,11,111],⟨[0,1,2],[]⟩⟩,[(20138,.height 7),(15031,.vote 3 4),(36117,.vote 4 5),(11453,.vote 5 6),(11507,.nested 4 5),(5754,.successor 5)],0x100000013caba8501000000169d5390e100000013663ef2a10000000fc11750410000000e77ddb28100000009516810010000000809b4760100000011bcad06610000000e859fbb210000000ab78241c1000000066e1e400100000004d296b0010000000c8a0830410000000b40ce928100000004d2a556010000000809a13c2100000003370f200100000003370b7681000000000000000,0x880000,4⟩,
  ⟨⟨[0,0,1,3,7,5,11,127],⟨[0,1,2],[]⟩⟩,[(16844,.height 7),(50990,.vote 4 5),(32166,.vote 5 6)],0x100000010f132440100000010f13244010000000f0f4920010000000f0f4920010000000d2d5ffc010000000b4b76d80100000009698db4010000000b4b76d80100000009698db4010000000787a490010000000787a4900100000005a5bb6c010000000b4b76d80100000009698db40100000005a5bb6c0100000005a5bb6c0100000003c3d24801000000000000000,0x2000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,15,3],⟨[0,1,2],[]⟩⟩,[(9894,.height 7),(9595,.vote 0 1),(8175,.vote 3 4),(26401,.vote 4 5),(14972,.vote 5 6),(16147,.vote 6 7),(197,.successor 3),(2560,.nested 4 5),(5365,.both 5 6),(6694,.nested 6 7)],0x10000000a85daec310000000ac950862100000009c62b0391000000084362f7010000000726f2b7a10000000501a33cb1000000044a93186100000005a95159110000000501b46991000000039383d76100000002dc63699100000002254e792100000003936e5f5100000001c9b72fa100000001c9c3800100000000b71b000100000006f253ec31000000066fc68ac1000000050b697701000000044a86b7a10000000280c4bcb1000000022542186100000002dc63699100000001c9c0576100000001129fe99100000000b718792100000002253d4c4100000000b711262100000000b71b0001000000000000000,0x7069202000000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,15,5],⟨[0,1,2],[]⟩⟩,[(5064,.height 7),(43609,.vote 0 1),(7013,.vote 3 4),(17855,.vote 4 5),(9391,.vote 5 6),(9624,.vote 6 7),(1290,.nested 4 5),(2703,.both 5 6),(3452,.nested 6 7)],0x10000000541d9940100000005e5f08df1000000052d74be41000000042015e40100000003bc7d1ee1000000028b573f9100000002402749210000000315cfccf1000000028b70377100000001db7153b10000000176a43b310000000120160e6100000001cd2f7eb100000000e6932b7100000000e6a25bc1000000005c3d480100000003ea9f81f10000000360425641000000024b87fee1000000014880c391000000012b6f712100000001d2f77c310000000176b68ab100000000f4d81fb100000000900b073100000000679b7e610000000114b583c1000000005c387461000000005c449b01000000000000000,0x1c01a0c50200000000010000000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,15,7],⟨[0,1,2],[]⟩⟩,[(5556,.height 7),(44962,.vote 0 1),(7115,.vote 3 4),(17297,.vote 4 5),(8544,.vote 5 6),(8205,.vote 6 7),(111,.successor 3),(1438,.nested 4 5),(3013,.both 5 6),(3759,.nested 6 7)],0x100000005b249fa410000000630e20411000000059f5d88c1000000046e054841000000040414e12100000002cfb193710000000268d43361000000032df0345100000002cfd15b1100000002021ad181000000019b437cd100000001346e16a10000000202156d1100000001010622a100000001011942c10000000066d33e01000000039d3d52c10000000268c7e9210000000167ce3a7100000001345a7961000000019b55cc5100000001010ab681000000009a3361d10000000066c79aa100000001347119410000000066cb44210000000066da9101000000000000000,0x701a48080000010000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,3,7,5,15,11],⟨[0,1,2],[]⟩⟩,[(4492,.height 7),(54486,.vote 0 1),(8874,.vote 3 4),(14857,.vote 4 5),(6398,.vote 5 6),(4221,.vote 6 7),(1181,.nested 4 5),(2475,.both 5 6),(3016,.nested 6 7)],0x100000004d1008f4100000004f73dd5f10000000469129a4100000003cff7c741000000034cbc22e100000001e4387ad100000001fad803a1000000027db572d10000000219c41f1100000001a65ec131000000011c5ac4f100000000fd6ca5e100000001a64ad79100000000d32321d100000000d3294fe100000000547518010000000253e8db4100000001fae7c2e100000000fd78bba100000000d33a053100000000548275e100000000fd606141000000005473cfe1000000005478c181000000000000000,0x600a3521000018051a91060040060250400000020,7⟩,
  ⟨⟨[0,0,1,3,7,5,15,15],⟨[0,1,2],[]⟩⟩,[(3809,.height 7),(52996,.vote 0 1),(9322,.vote 3 4),(15491,.vote 4 5),(7788,.vote 5 6),(5281,.vote 6 7),(941,.nested 4 5),(1971,.both 5 6),(2402,.nested 6 7)],0x100000003fc7605c1000000043d498c7100000003c56f87410000000322821fc100000002d5bb7ce100000001affd26d100000001bb60f6a100000002270c115100000001d0cf0a9100000001718b9c3100000001039755f100000000e454a9e10000000160d5b09100000000b8ab6c9100000000b8c4b8610000000050825a010000000193b214e100000000c9d9e8a100000000a845bb3100000000434ff5e100000000c9c23341000000004339fce100000000434e3981000000000000000,0x13005265040000000300296a4406001000018021a081800400080040,8⟩,
  ⟨⟨[0,0,1,3,7,5,15,23],⟨[0,1,2],[]⟩⟩,[(1284,.height 5),(1284,.height 6),(1284,.height 7),(50145,.vote 0 1),(15304,.vote 3 4),(18288,.vote 4 5),(8966,.vote 5 6),(3445,.vote 6 7)],0x100000003dfdc040100000003dfdc04010000000371a720010000000303723c0100000002953d580100000002024c280100000001b8d390010000000194174401000000014a9eac0100000001012614010000000125e2600100000000dc69c8010000000125e2600100000000b7ad7c01000000006e34e4010000000049789801000000010126140100000000dc69c801000000006e34e40100000000497898010000000049789801000000000000000,0x800049009202808000440000410080800000000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,15,31],⟨[0,1,2],[]⟩⟩,[(828,.height 6),(1940,.height 7),(46064,.vote 0 1),(13636,.vote 3 4),(18697,.vote 4 5),(11144,.vote 5 6),(7276,.vote 6 7),(414,.both 5 6)],0x10000000327056701000000032b5fbee100000002db4f70810000000288a28701000000023b2ed3c100000001da0d15210000000199507a4100000001b4c6aa6100000001716d7461000000012ef31cc10000000139ec786100000000f77220c100000000e6166de100000000a1de598100000000a682f401000000006f01f801000000004c4a924100000000196e30c100000000196e30c1000000000000000,0x3d2001950c07870c8785c04000003da6000e1203d27097002d2000003da6000f0407a4f4e061d2000001da60000d202900001100003000000,11⟩,
  ⟨⟨[0,0,1,3,7,5,15,37],⟨[0,1,2],[]⟩⟩,[(18774,.height 7),(11071,.vote 3 4),(55950,.vote 4 5),(367,.vote 5 6),(5671,.nested 4 5),(1076,.successor 5),(7089,.slope 6 7)],0x10000000c99c8c8010000000dbcd488610000000b5c5ae1210000000957f37a4100000007862b5d81000000039009720100000002c5380f0100000009805b1b0100000007b7aed76100000004f1d77b21000000025f0d460100000001943be30100000005f088978100000002c5380f0100000004f1d77b21000000025f0d460100000007ec22e181000000065681f04100000003f6125b2100000002607429010000000195a2c60100000001959f1c81000000000000000,0x3e398ee4d0c00000000000000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,15,39],⟨[0,1,2],[]⟩⟩,[(18204,.height 7),(11142,.vote 3 4),(57039,.vote 4 5),(5534,.nested 4 5),(1164,.successor 5),(6917,.slope 6 7)],0x10000000c46fa0d010000000d6f716fc10000000b1dbce9410000000910c2fd810000000750d35c0100000003734fee0100000002ad6a4f010000000a24f1814100000007778388c100000004c2d4dfc100000002433e2201000000017d58830100000005c5081e0100000002ad6a4f0100000004c2d4dfc100000002433e2201000000062f3f478100000003dd8542c10000000251b0dd01000000018bcb3e01000000018bd29101000000000000000,0x7c798ee4d0c00000000000000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,15,47],⟨[0,1,2],[]⟩⟩,[(611,.height 6),(16846,.height 7),(12068,.vote 3 4),(61171,.vote 4 5),(4407,.nested 4 5),(4898,.slope 6 7)],0x10000000c83cd57010000000d5fb7dce10000000b4cbf84a100000009569b3d410000000782adcf810000000511251781000000035cbd1f010000000a9b9b9e21000000080a8d70e100000005380220a10000000458e8c901000000026575e60100000005f00c1481000000030555a20100000004e09aa3a100000002abab880100000003140d0721000000013b3a3e01000000013b369481000000000000000,0xf1d8ee9a4c00000000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,15,55],⟨[0,1,2],[]⟩⟩,[(8442,.height 7),(38936,.vote 0 1),(8612,.vote 3 4),(38719,.vote 4 5),(1069,.vote 5 6),(4221,.slope 6 7)],0x10000000621eddb010000000621eddb01000000053066cd01000000043edfbf01000000034d58b10100000001e30e1c01000000016a4a9501000000043edfbf01000000034d58b101000000016a4a950100000000f1870e010000000078c38701000000025bd1a301000000016a4a9501000000016a4a950100000000f1870e01000000016a4a950100000000f1870e01000000000000000,0x1f1cd9180000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,3,7,5,15,63],⟨[0,1,2],[]⟩⟩,[(8035,.height 7),(43966,.vote 0 1),(8749,.vote 3 4),(35231,.vote 4 5),(4018,.slope 6 7)],0x100000005d62b530100000005d62b530100000004f0493a01000000040a6e740100000003248c5b01000000023eaa42010000000158c82901000000040a6e740100000003248c5b010000000158c829010000000158c829010000000072e61001000000023ea2ef010000000158c829010000000158c8290100000000e5dac60100000000e5e96c01000000000000000,0x3e39b2300000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,15,79],⟨[0,1,2],[]⟩⟩,[(13042,.height 7),(13731,.vote 3 4),(25944,.vote 4 5),(22014,.vote 5 6),(3558,.successor 3),(4961,.nested 4 5),(10398,.both 5 6),(6351,.successor 6)],0x10000000cd0be2bc10000000e6205e3110000000d195593f1000000091ae21bc10000000910764e41000000059973912100000004e7f2594100000007872d1d1100000006efe8235100000004b17a2d2100000002d3bb4a6100000002224503c1000000071138d0c1000000039a2033f1000000039a2025e1000000017edcb201000000042883f5010000000162d6aac10000000162d69f81000000000000000,0x1b2a1000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,15,95],⟨[0,1,2],[]⟩⟩,[(11392,.height 7),(10769,.vote 3 4),(36691,.vote 4 5),(26355,.vote 5 6),(2182,.successor 3),(6546,.both 5 6),(3883,.successor 6),(2182,.slope 1 2)],0x10000000b3d5c5b010000000d67d883210000000bd5b9a88100000008b1815b0100000008b17bf34100000006564c0de1000000058d3c52c1000000059429169100000004cb167a910000000338f1429100000003320e58a10000000268fcb2410000000671bde621000000040fb48211000000028480ad0100000001adab1e010000000192187d41000000000000000,0x14a6000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,15,111],⟨[0,1,2],[]⟩⟩,[(20578,.height 7),(14835,.vote 3 4),(46949,.vote 4 5),(11759,.nested 4 5),(5879,.successor 5)],0x10000001285d37881000000155eb47d010000001215a842c10000000e74a03ac10000000d2430e90100000008369f7c0100000006921874810000001214d86fa10000000ecbc4e2610000000af3971dc100000006922ac40100000004eda013010000000b7fa9e18100000004ed916d010000000836b0e1210000000349156201000000034911b881000000000000000,0x4d23000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,15,127],⟨[0,1,2],[]⟩⟩,[(17450,.height 7),(12502,.vote 3 4),(70049,.vote 4 5)],0x10000001070995e0100000010ffac52010000000f0c6cb4010000000da6bd52010000000bb37db40100000009c03e160100000007ccfe78010000000d192d16010000000b25ed780100000007ccfe780100000007ccfe780100000005d9beda0100000009c03e160100000005d9beda0100000005d9beda0100000003e67f3c01000000000000000,0x18200000000000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,23,3],⟨[0,1,2],[]⟩⟩,[(14871,.height 7),(29892,.vote 3 4),(1499,.vote 4 5),(27774,.vote 6 7),(4192,.nested 0 1),(4838,.both 3 4),(2419,.successor 4),(4838,.both 5 6),(9677,.nested 6 7)],0x10000000c81a2cc810000000aa8fdb6210000000b882d0121000000088feec541000000078539ef4100000008b506852100000005ce0be7c100000007b0ed2761000000082084cce100000004a4e275e100000005ce0be7c1000000037ba84d410000000539580b4100000002e6fa823100000002e6fa8231000000012933fc01000000074838de8100000006e35d1121000000047fb8d34100000004099dfb4100000005396a912100000002e709f1c100000004104edae100000001bde07fe100000002e709f1c1000000012940554100000002e6f30e6100000001292e05c100000001292e05c1000000000000000,0x10020058102080000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,5],⟨[0,1,2],[]⟩⟩,[(10930,.height 7),(27239,.vote 0 1),(23511,.vote 3 4),(4143,.vote 4 5),(18174,.vote 6 7),(3556,.both 3 4),(1778,.successor 4),(3556,.both 5 6),(7112,.nested 6 7)],0x100000008bcb18e010000000a75b9c2410000000947cd5781000000063c51878100000005de0a4401000000066658374100000004443f744100000006bd29d24100000005f925a2c10000000369d101c100000004443f7441000000028f5dea8100000003d6fef18100000002221fba2100000002221fba2100000000da77bc01000000069e9ef44100000005ddee6781000000034ea3100100000003d6f103410000000222141e4100000003534ae24100000002fc8290c10000000147a5abc10000000222141e4100000000da6e72810000000222141e4100000000da6e728100000000da6e7281000000000000000,0x622c1182000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,7],⟨[0,1,2],[]⟩⟩,[(10275,.height 7),(30793,.vote 0 1),(23131,.vote 3 4),(4133,.vote 4 5),(16623,.vote 6 7),(3343,.both 3 4),(1672,.successor 4),(3343,.both 5 6),(6686,.nested 6 7)],0x1000000083d740b41000000097a2632b100000008c047f5e100000005e37412e1000000058ad863c100000006041d3f310000000402be743100000005f62485f1000000059d88d6d100000003357245110000000402be743100000002680c2961000000039c16de21000000020163cdf1000000020163cdf100000000cd5d3e01000000058ad2fde10000000322c0a9c1000000039c058531000000020155593100000002cec27dd10000000134092a11000000020155593100000000cd51ad6100000002015e80f100000000cd59006100000000cd590061000000000000000,0x622c1182000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,11],⟨[0,1,2],[]⟩⟩,[(1669,.height 5),(1669,.height 6),(1669,.height 7),(63359,.vote 0 1),(19195,.vote 3 4),(5879,.vote 4 5),(6558,.vote 6 7)],0x1000000044a42c901000000044a42c90100000003bb026c01000000032bc20f01000000029c81b201000000020d41550100000001dd813601000000029c81b201000000023d017401000000017e00f801000000014e40d901000000011e80ba01000000013e56240100000000eec09b01000000008f405d01000000005f803e0100000001dd813601000000017e00f80100000000eec09b01000000008f405d01000000005f803e01000000005f803e01000000000000000,0x447000080000444000000010000000010,7⟩,
  ⟨⟨[0,0,1,3,7,5,23,15],⟨[0,1,2],[]⟩⟩,[(1540,.height 5),(1540,.height 6),(1540,.height 7),(60568,.vote 0 1),(18323,.vote 3 4),(8896,.vote 4 5),(1764,.vote 5 6),(5830,.vote 6 7)],0x1000000048cc79801000000048cc79801000000040899b40100000003846bd00100000003003dec0100000002305c260100000002044cda010000000268d628010000000210b7900100000001607a600100000001346b140100000001085bc8010000000125bb500100000000dc4c7c0100000000842de40100000000581e980100000001b898f80100000001085bc80100000000842de40100000000581e980100000000581e9801000000000000000,0x44400000084300000002000000002,7⟩,
  ⟨⟨[0,0,1,3,7,5,23,23],⟨[0,1,2],[]⟩⟩,[(2805,.height 5),(5048,.height 7),(57675,.vote 0 1),(21638,.vote 3 4),(5128,.vote 4 5),(2672,.vote 6 7),(2613,.both 3 4),(177,.successor 4),(2244,.nested 6 7)],0x1000000061580b3b1000000066fe250c1000000059f42ece1000000044929359100000003bdcd58a100000004a46a9e310000000315b6bf81000000039da21341000000031d431e6100000001dc4e68210000000315b7c3a100000001d744880100000002d22f263100000001912fdb81000000019130dfa100000000a072380100000002d2451f310000000191422b010000000191432f2100000000a080de010000000191432f2100000000a080de0100000000a081ae21000000000000000,0x7000c5cc2300000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,3,7,5,23,31],⟨[0,1,2],[]⟩⟩,[(1940,.height 5),(1940,.height 6),(1940,.height 7),(62527,.vote 0 1),(22543,.vote 3 4),(5414,.vote 4 5),(3696,.vote 6 7)],0x100000004fc96a40100000004fc96a401000000045613b00100000003af90bc0100000003090dc80100000002628ad401000000022b09d80100000003090dc801000000029a0bd00100000001bc07e001000000018486e401000000014d05e8010000000172069001000000011584ec0100000000a682f401000000006f01f801000000011584ec01000000006f01f801000000006f01f801000000000000000,0x40021000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,37],⟨[0,1,2],[]⟩⟩,[(16399,.height 7),(19843,.vote 3 4),(43010,.vote 4 5),(6514,.both 3 4),(4828,.nested 4 5),(2414,.successor 5),(6992,.slope 6 7)],0x100000009e3b342e10000000c4a27e3810000000a28c664c1000000061df22ba100000005786df24100000005fdd528e1000000025836c9010000000685e8ca2100000004b05a1b3100000001901e0c8100000003e857431100000000c81996010000000535ca38e1000000025836c90100000003e8574311000000019024860100000006d1a0bb810000000578517fc100000002581d934100000003e844f391000000019015e0010000000190214941000000000000000,0x488c3b1802000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,23,39],⟨[0,1,2],[]⟩⟩,[(16061,.height 7),(20346,.vote 3 4),(43272,.vote 4 5),(6380,.both 3 4),(4729,.nested 4 5),(2364,.successor 5),(6849,.slope 6 7)],0x100000009af5d17010000000c092631c100000009f3037f8100000005fd837181000000055b69bd0100000005de1deb41000000024bb61a0100000006add277210000000497a871e10000000187ddc60100000003d3ae476100000000c3e4ed01000000051a2a5841000000024bb61a0100000003d3ae47610000000187d88001000000055bad4481000000024bdd5c0100000003d3c096e10000000187e726010000000187e61f81000000000000000,0x488c3b1802000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,23,47],⟨[0,1,2],[]⟩⟩,[(13945,.height 7),(28998,.vote 3 4),(50379,.vote 4 5),(6678,.slope 6 7)],0x10000000a3a9472010000000a3a94720100000008ab9c3701000000071ca3fc01000000058dabc10100000003feb38601000000026fbb4b0100000004bdc2a801000000032eca6d01000000019fd23201000000026fbb4b0100000000e0c31001000000033fa46401000000026fbb4b01000000026fbb4b01000000019fd23201000000023d2d6601000000017e1e4401000000000000000,0xc61a40100000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,55],⟨[0,1,2],[]⟩⟩,[(2707,.height 6),(9083,.height 7),(26243,.vote 0 1),(18536,.vote 3 4),(34751,.vote 4 5),(5492,.both 3 4),(3188,.slope 6 7)],0x1000000082d1fbdc100000008d5ccdc01000000079b955681000000057365a54100000004cac23981000000069055e9c1000000037d361c010000000665188b01000000052ae10581000000025a0de88100000004ce92c521000000022be5920100000004647057c100000001f9f8cf01000000034b5578210000000151508a01000000034b5578210000000151508a0100000001515a3c81000000000000000,0xc16908030000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,63],⟨[0,1,2],[]⟩⟩,[(438,.height 6),(10253,.height 7),(20839,.vote 0 1),(22372,.vote 3 4),(41190,.vote 4 5),(4908,.slope 6 7)],0x10000000802c800010000000802c8000100000006d0e8c701000000059f098e01000000046d2a5501000000033b4b1c0100000002096be301000000059f098e01000000046d2a550100000002096be30100000002096be30100000000d78caa010000000263afcc0100000001cac3d90100000001cac3d9010000000131d7e6010000000131e68c01000000000000000,0x4310c401000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,87],⟨[0,1,2],[]⟩⟩,[(12007,.height 7),(34008,.vote 0 1),(25334,.vote 3 4),(6765,.vote 4 5),(5791,.both 3 4),(5365,.successor 4),(5791,.both 5 6),(4939,.successor 6)],0x100000009323def110000000ab320d1510000000a95f2b531000000066ad734b1000000066ad93c1100000007bcab28e100000004c223ca0100000005a71511f100000005a717195100000002dfb5aa9100000004c223ca01000000022de0f8610000000689cedb2100000003b630fef100000003b630fef100000001946f280100000003794c19f10000000163b80a610000000163b80a61000000000000000,0x1002290898000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23,95],⟨[0,1,2],[]⟩⟩,[(10614,.height 7),(28450,.vote 0 1),(37022,.vote 3 4),(9327,.vote 4 5),(2214,.successor 4),(6187,.both 5 6),(3973,.successor 6),(2214,.slope 1 2)],0x1000000092cfca3810000000b4a9580d100000009dfc01151000000074c55c38100000006e7b49d7100000005f003941100000004f2b792010000000531ff15f10000000473fef2f100000002f7feacf100000002f7fbde510000000239fcaae100000004f2bbefd100000003b60e50d1000000023a006901000000017c004601000000017c0b2de1000000000000000,0x11086000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,23,119],⟨[0,1,2],[]⟩⟩,[(13403,.height 7),(30905,.vote 0 1),(13875,.vote 3 4),(16225,.vote 4 5),(3710,.successor 2),(8253,.both 3 4),(9086,.nested 4 5),(4543,.successor 5)],0x10000000ae45c75310000000b9c8ad0c100000009e6f7f36100000006ee70121100000005f0fb842100000007ebdeb32100000003f5f250010000000bb449eac1000000099492336100000004ca4c10210000000699e04cb100000002f875bc010000000699e04cb100000002f875bc0100000004f3677be100000001faf9280100000001faf33b21000000000000000,0x100800,5⟩,
  ⟨⟨[0,0,1,3,7,5,23,127],⟨[0,1,2],[]⟩⟩,[(16490,.height 7),(39999,.vote 3 4),(43510,.vote 4 5)],0x100000010960b4e0100000010960b4e010000000ebe42f0010000000ce67a92010000000b0eb234010000000936e9d601000000075f2178010000000ce67a92010000000b0eb23401000000075f217801000000075f2178010000000587591a01000000075f2178010000000587591a010000000587591a0100000003af90bc01000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,3,7,5,31,3],⟨[0,1,2],[]⟩⟩,[(11255,.height 7),(22856,.vote 0 1),(29156,.vote 3 4),(3238,.vote 4 5),(22620,.vote 6 7),(4065,.wait 5 6 5),(6809,.nested 6 7)],0x10000000ac22afcc10000000a152dac210000000948cd3fb1000000080fb4cb4100000006a7e7c361000000064b43f16100000004f80cc8110000000693745b0100000005f672dfc100000003f9a14e4100000003f9a14e4100000002fb388581000000027c06d23100000000fe66f40100000006495bb2c1000000054f316fb100000004954c754100000003acb2e76100000003500f1561000000027c0b6611000000027c0a89c1000000017d9fec41000000017d9fec4100000000fe6a9d8100000000fe6b4dc1000000000000000,0x180040c000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,31,5],⟨[0,1,2],[]⟩⟩,[(5787,.height 7),(24185,.vote 0 1),(15926,.vote 3 4),(24484,.vote 4 5),(11342,.vote 5 6),(12687,.vote 6 7),(2090,.wait 5 6 5),(3501,.nested 6 7)],0x1000000066b5a8e0100000006e5f410010000000621bc6e810000000520380c0100000004994d2b810000000393ae11410000000310dde8810000000393af48810000000310df1fc1000000020b3ece41000000020b3ece4100000001886ea58100000001470496e10000000082ce540100000004168542010000000393b4ca81000000028e13db8100000001c9dbeb41000000018872ec81000000018875f88100000001470cf9c100000000c43afc4100000000c43afc410000000082d1fd810000000082cef181000000000000000,0xe110300e400100000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,3,7,5,31,7],⟨[0,1,2],[]⟩⟩,[(6268,.height 7),(51021,.vote 0 1),(21297,.vote 3 4),(4221,.vote 4 5),(11138,.vote 6 7),(2264,.wait 5 6 5),(3792,.nested 6 7)],0x100000005d897348100000006272380810000000588db43810000000471eecc8100000003dfcd5981000000038153030100000002c46a4e8100000003a980000100000003521130010000000236b620010000000236b6200100000001a90898010000000162387a81000000008dad8801000000035223cf010000000236c36d0100000001d84a6b010000000162387a81000000016231d40100000000d4844c0100000000d4844c01000000008dad8801000000008db2da01000000000000000,0xc0000180e00000000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,31,11],⟨[0,1,2],[]⟩⟩,[(2914,.height 7),(48434,.vote 0 1),(14473,.vote 3 4),(17670,.vote 4 5),(7597,.vote 5 6),(6713,.vote 6 7),(822,.wait 5 6 5),(1377,.nested 6 7)],0x1000000036130b4810000000361c7d541000000030c34560100000002bc10c10100000002610d578100000001c081cd4100000001a2339f8100000001dc9c544100000001a0c2104100000001290d884100000001155acec100000000e359e78100000000ae3e63a10000000057f2a60100000001304cd601000000010142bf81000000009a5bad81000000004d2ee9410000000033749b810000000033727681000000000000000,0x218044330012000026008866201000018000c018000060000400000,8⟩,
  ⟨⟨[0,0,1,3,7,5,31,15],⟨[0,1,2],[]⟩⟩,[(2751,.height 7),(46404,.vote 0 1),(15380,.vote 3 4),(17354,.vote 4 5),(8119,.vote 5 6),(8532,.vote 6 7),(546,.wait 5 6 5),(914,.nested 6 7)],0x1000000033350b5c1000000033fb6ba4100000002ef8ab1810000000295e6dbc1000000024f32a00100000001cd408a0100000001a1c7638100000001f73d588100000001b82771810000000139fba381000000012ce8788100000000f45c270100000000ad75b50100000000691d2e0100000000aabde80100000000666fd981000000003332b081000000002221cb0100000000222c4381000000000000000,0x6ee011273280618000037700027311808c00000bdc0013200c00000c00004000000,10⟩,
  ⟨⟨[0,0,1,3,7,5,31,23],⟨[0,1,2],[]⟩⟩,[(4735,.height 7),(63392,.vote 0 1),(22422,.vote 3 4),(2835,.vote 4 5),(1885,.vote 6 7),(51,.both 3 4),(750,.both 5 6),(2880,.nested 6 7),(1050,.slope 5 6)],0x100000003b541c36100000003bd21be5100000003344cbad100000002a61a80810000000221c710510000000250d0145100000001b19c7c710000000275a847210000000221e69b010000000179879f4100000001a890a341000000013e7062c100000001095e6af1000000006a24da01000000011261112100000000a83fe641000000009f348241000000006a26aec1000000006a26aec1000000000000000,0x21c0382100a011000000,8⟩,
  ⟨⟨[0,0,1,3,7,5,31,31],⟨[0,1,2],[]⟩⟩,[(61,.height 5),(61,.height 6),(3446,.height 7),(63824,.vote 0 1),(24353,.vote 3 4),(582,.vote 4 5),(102,.vote 5 6),(7570,.vote 6 7)],0x1000000033967b601000000033967b60100000002d352e601000000026d3e16010000000207294601000000020729460100000001a1147601000000031f32ba0100000002badcb10100000001f2309f0100000001f2309f01000000018dda960100000000cc29a00100000000c52e8401000000000a78aa0100000000037d8e0100000000037d8e01000000000000000,0x20c0a06183c22004182021611800240011470500100040,34⟩,
  ⟨⟨[0,0,1,3,7,5,31,37],⟨[0,1,2],[]⟩⟩,[(11819,.height 7),(24160,.vote 3 4),(50061,.vote 4 5),(8050,.vote 5 6),(5909,.slope 6 7)],0x10000000895fb1b010000000895fb1b010000000743d62a0100000005f1b13901000000049f8c480100000002a451350100000001fb426601000000034d58b101000000024fc6240100000001522c440100000001522c440100000000a91d750100000001fb42660100000001522c440100000003f658da01000000034d4a0b0100000001fb2c6d0100000001fb2c6d0100000001521d9e01000000000000000,0xf61821c8600000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,31,39],⟨[0,1,2],[]⟩⟩,[(11437,.height 7),(24311,.vote 3 4),(50595,.vote 4 5),(7939,.vote 5 6),(5718,.slope 6 7)],0x1000000084ef11201000000084ef112010000000707b9fb0100000005c082e40100000004794bcd01000000028e75810100000001eadd9f010000000383dcfd81000000023ca5e68100000001473e6a0100000001473e6a0100000000a3a6880100000001eadd9f0100000001473e6a010000000331f76a0100000001eac7a60100000001eac7a60100000001472fc401000000000000000,0x3d90e0c0e61800000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,31,47],⟨[0,1,2],[]⟩⟩,[(7957,.height 7),(25985,.vote 0 1),(23082,.vote 3 4),(35731,.vote 4 5),(3267,.vote 5 6),(3979,.slope 6 7)],0x100000005c7b1450100000005c7b1450100000004e40a7601000000040063a701000000031cbcd801000000023916090100000001556f3a0100000002aaed1a0100000001c7464b0100000000e39f7c0100000001556f3a010000000071c86b0100000001556f3a0100000000e39f7c01000000015585330100000000e3ae2201000000000000000,0xe18c0e00000000000,7⟩,
  ⟨⟨[0,0,1,3,7,5,31,55],⟨[0,1,2],[]⟩⟩,[(8303,.height 7),(35618,.vote 0 1),(22598,.vote 3 4),(29330,.vote 4 5),(4151,.slope 6 7)],0x100000006081f690100000006081f6901000000051a926c01000000042d056f01000000033f78720100000001db214d0100000001645e7801000000042d056f01000000033f78720100000001645e780100000000ed9450010000000076d17b0100000001645e780100000000ed9450010000000164487f0100000000ed85aa01000000000000000,0xe00188100000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,31,63],⟨[0,1,2],[]⟩⟩,[(7261,.height 7),(39315,.vote 0 1),(22173,.vote 3 4),(27620,.vote 4 5),(3631,.slope 6 7)],0x1000000054642810100000005464281010000000476855a0100000003a6c8330100000002d70b0c0100000002074de501000000013790be0100000003a6c8330100000002d70b0c01000000013790be01000000013790be010000000067d39701000000013790be0100000000cfb5d40100000000cfc47a01000000000000000,0x700310100000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,31,95],⟨[0,1,2],[]⟩⟩,[(4199,.height 7),(50149,.vote 0 1),(20640,.vote 3 4),(15009,.vote 4 5),(7996,.vote 5 6),(2006,.wait 5 6 5)],0x1000000044eb59dc100000004643e32c100000003e6b9a881000000035e70d3c100000002ebb09401000000022f65828100000001f0a77f8100000001f096770100000001b1d8740100000001345c6e0100000001345c6e0100000000f59e6b0100000001c9464ea100000000f044ca01000000007d8d0e81000000000000000,0xa00000000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,31,127],⟨[0,1,2],[]⟩⟩,[(7622,.height 7),(32934,.vote 0 1),(22892,.vote 3 4),(36552,.vote 4 5)],0x100000007aa9ac20100000007aa9ac20100000006d089900100000005f6785e01000000051c672c01000000044255fa01000000036844c80100000005f6785e01000000051c672c01000000036844c801000000036844c801000000028e339601000000028e33960100000001b4226401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,3,7,5,37],⟨[0,1,2],[]⟩⟩,[(34230,.height 6),(15325,.vote 4 5),(1802,.successor 2),(18016,.gap 3 5),(14413,.nested 4 5),(16214,.successor 5)],0x100000015f239fdc10000001b7b985da100000015a4d8b9e10000000de4757dc10000000db0e1c1810000000d6c366901000000060a44ba0100000017a878c591000000121eff9e410000000a113a33e10000000a1135a0010000000406e240010000000e181e48a10000000a113a33e10000000406e5e9810000000406e24001000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,3,7,5,39],⟨[0,1,2],[]⟩⟩,[(33921,.height 6),(16090,.vote 4 5),(1785,.successor 2),(17853,.gap 3 5),(14283,.nested 4 5),(16068,.successor 5)],0x100000015bf83d0410000001b3c3b0d610000001572f175210000000dc466b4410000000d915a77810000000d4d30840100000005fc55d50100000017f16d4d0100000011f511f9c100000009f9f21ea100000009f9e4630100000003fd8e8e0100000009f9f21ea100000003fd998a8100000003fd8e8e01000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,3,7,5,47],⟨[0,1,2],[]⟩⟩,[(29798,.height 6),(4739,.vote 3 4),(39922,.vote 4 5),(17027,.nested 4 5),(8514,.successor 5)],0x100000016858a64c1000000196049ed41000000149e631701000000128dd5a44100000010a6ae56810000000983d4ff810000000722e0aa010000001525094e01000000106329cac10000000be4aec8210000000722d2040100000004c1e1580100000004c1ddae81000000000000000,0x9000,4⟩,
  ⟨⟨[0,0,1,3,7,5,55],⟨[0,1,2],[]⟩⟩,[(27885,.height 6),(33319,.vote 4 5),(6062,.successor 2),(16973,.gap 3 5),(4850,.nested 4 5),(10911,.successor 5)],0x100000012f820f20100000013eae4c5c1000000101fad2e410000000b61b56c81000000097c1079010000000ca561880100000005b0d5380100000012b2d821010000000e3a29cc81000000070bca0501000000097c14228100000003cb42940100000003cb33ee01000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,3,7,5,63],⟨[0,1,2],[]⟩⟩,[(24023,.height 6),(11350,.vote 3 4),(64627,.vote 4 5)],0x1000000140fd9d50100000014b236c6010000001202e91101000000101bd23e010000000d6c8489010000000abd36d401000000080de91f010000000f539b5c010000000ca44da701000000080de91f01000000080de91f01000000055e9b6a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,7,3],⟨[0,1,2],[5]⟩⟩,[(8316,.height 6),(45349,.vote 0 1),(12692,.vote 3 4),(7648,.vote 4 5),(8191,.vote 5 6),(5537,.nested 0 1),(2589,.both 3 4),(4142,.nested 4 5),(5537,.nested 5 6)],0x100000006986fae7100000005972ac78100000006363139e100000004627eb3d100000003ba1c5121000000031b1df44100000001dd0faf81000000031b11bdb1000000018d8633a1000000018d8f5b61000000009f04020100000003ccdda57100000003ba2131e10000000235f0acd100000001dd104b21000000018d93ef41000000009f07ab8100000001dd0a2f61000000009f00f421000000009f084721000000000000000,0x24a000,5⟩,
  ⟨⟨[0,0,1,3,7,7,5],⟨[0,1,2],[]⟩⟩,[(4748,.height 6),(55370,.vote 0 1),(11822,.vote 3 4),(10980,.vote 4 5),(10914,.vote 5 6),(1301,.both 3 4),(2082,.nested 4 5),(2783,.nested 5 6)],0x100000003935846710000000428b5438100000003a15309e1000000027e30c25100000002411aa02100000001e0e4a5410000000130cc908100000001b84d5af100000000f07a51e100000000f0712a210000000070702e01000000022ebc748100000001df9251e100000000efca162100000000c7cc3241000000004fec348100000000efcdb461000000004ff1ad21000000004fea5a21000000000000000,0x834a00010d4000000,7⟩,
  ⟨⟨[0,0,1,3,7,7,7],⟨[0,1,2],[5]⟩⟩,[(54272,.vote 0 1),(5282,.vote 3 4),(9575,.vote 4 5),(5591,.vote 5 6),(5359,.nested 0 1),(2506,.both 3 4),(4009,.nested 4 5),(5359,.nested 5 6),(8049,.late 5 7)],0x100000004d172d92100000005650ea50100000005fef66a41000000037610c041000000039b7a44c100000003019c677100000001cdc13a8100000003018c82b10000000180c481b10000000180d23d510000000099ec4c01000000039b71374100000001cdb560c10000000180cda9710000000099e8a28100000001cdb74fc10000000099e41bc10000000099ef1841000000000000000,0x2200186202,7⟩,
  ⟨⟨[0,0,1,3,7,7,11],⟨[0,1,2],[5]⟩⟩,[(65002,.vote 0 1),(7432,.vote 3 4),(11467,.vote 4 5),(4679,.vote 5 6),(57,.successor 2),(136,.successor 3),(1764,.nested 4 5),(3697,.both 5 6),(5766,.late 5 7)],0x1000000042ec0cfa100000004f3fa3af10000000468ec8bc100000003326851e100000002f1b00e2100000001b9935f71000000017a7786e100000001f8ad3cd1000000013b688f0100000000bd3fb9d1000000007e27d7a10000000178dcdf310000000177388741000000007e27d7a1000000007e2bce01000000000000000,0x4840320120228000,7⟩,
  ⟨⟨[0,0,1,3,7,7,15],⟨[0,1,2],[5]⟩⟩,[(63031,.vote 0 1),(7290,.vote 3 4),(11859,.vote 4 5),(4074,.vote 5 6),(1078,.nested 0 1),(151,.successor 3),(1966,.nested 4 5),(4121,.both 5 6),(6428,.late 5 7)],0x1000000049308490100000005511576f100000004f1e8abc1000000037d62c581000000034bfffa2100000001ec497df100000001a60a31e100000002328babd1000000015fa5da8100000000d2ff5551000000008cb2f2a100000001a5e72241000000008ca44ca1000000008c9e8901000000000000000,0x480698903400,6⟩,
  ⟨⟨[0,0,1,3,7,7,23],⟨[0,1,2],[5]⟩⟩,[(2040,.height 5),(72738,.vote 0 1),(9015,.vote 3 4),(1408,.vote 4 5),(4292,.nested 0 1),(2862,.both 3 4),(1361,.successor 4),(961,.both 5 6),(5323,.late 5 7)],0x100000003d1a31a6100000003e79d3991000000043f8b182100000002721b92c1000000027221e1110000000316fbbd0100000001b766941100000002672bb51100000001079fe59100000001b773d37100000000afc2a1a100000001b773d37100000000afc2a1a100000000afcd3ac1000000000000000,0x408c5400,6⟩,
  ⟨⟨[0,0,1,3,7,7,31],⟨[0,1,2],[5]⟩⟩,[(76735,.vote 0 1),(13868,.vote 3 4),(1132,.wait 5 6 5),(6300,.late 5 7),(1965,.slope 5 6)],0x1000000031c0e480100000003bc25b941000000030af0d7c1000000021467fe8100000001c409fb8100000001c409fb81000000010cc1b50100000001ca315d010000000112ea6b010000000112ea6b0100000000b746f20100000000b7499b01000000000000000,0x2000000800,6⟩,
  ⟨⟨[0,0,1,3,7,7,39],⟨[0,1,2],[5]⟩⟩,[(8237,.height 6),(10799,.vote 4 5),(8496,.successor 2),(17544,.gap 3 5),(14036,.nested 4 5),(15790,.successor 5),(25097,.late 5 7)],0x1000000149e48fe4100000013d02dc8810000001331b4ef810000000cc68704a10000000bd37a2e010000000d1240a00100000005e1d0480100000011a586d10100000009cdc2c78100000009cdb0780100000003ebe0300100000009cdc2c78100000003ebeed60100000003ebe03001000000000000000,0x90800,5⟩,
  ⟨⟨[0,0,1,3,7,7,47],⟨[0,1,2],[5]⟩⟩,[(5045,.height 6),(568,.vote 3 4),(37267,.vote 4 5),(19127,.nested 4 5),(9564,.successor 5),(28428,.late 5 7)],0x100000015ff760d4100000017b46fe5c1000000159133bc010000001322a72cc100000012b464db810000000ab03d4b8100000008042ee30100000011e0824dc10000000d5c3127210000000804203d010000000558157e01000000055811d481000000000000000,0x2409000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,3,7,7,55],⟨[0,1,2],[5]⟩⟩,[(21502,.vote 3 4),(50469,.vote 4 5),(13899,.nested 0 1),(111,.both 3 4),(14019,.late 5 7)],0x10000000ad0e2e8510000000967f830c10000000af2a81c210000000885bc8a1100000007cf8ca56100000004c44e61f100000004b342ab0100000007d07baa2100000004ad603361000000032fcf6ac100000003222c72010000000006d17c61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,7,63],⟨[0,1,2],[5]⟩⟩,[(6536,.height 6),(11253,.vote 3 4),(58088,.vote 4 5),(2554,.successor 2),(2554,.nested 4 5),(19015,.late 5 7)],0x100000013a1052d1100000014450b62c100000011c55cd7410000000fc707ffe10000000d475a60010000000ab567510100000007feeb3b010000000e335a06410000000947bc7a0100000008910f570100000005b60a3a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,3],⟨[0,1,2],[5]⟩⟩,[(12470,.height 6),(51352,.vote 0 1),(3385,.vote 4 5),(12756,.vote 5 6),(7393,.nested 0 1),(174,.successor 2),(174,.successor 3),(4729,.both 4 5),(7567,.nested 5 6)],0x10000000926fa67a100000006c56a6e610000000751b380f100000007b2885271000000060c0592b100000004624292110000000349acb92100000003a72835c100000002bd598f4100000001188d4a0100000004ee96a12100000003d600c83100000004623e3b210000000349ab72e100000001a4e15911000000011892252100000001a4d0de5100000001188728a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,11,5],⟨[0,1,2],[]⟩⟩,[(944,.height 4),(944,.height 5),(4272,.height 6),(65120,.vote 0 1),(5454,.vote 4 5),(23267,.vote 5 6)],0x100000004c4db100100000004c4db100100000004149de001000000042f9ff001000000037f62c00100000002b4238001000000021ee8600100000001f5b5800100000001607a600100000000f472200100000000f312900100000000bd0e700100000000a20c6001000000005106300100000000360420010000000036042001000000000000000,0x10fe7fcff9ff3fe7fcf7dc00003e7f3f9fef90000c408002,21⟩,
  ⟨⟨[0,0,1,3,7,11,7],⟨[0,1,2],[5]⟩⟩,[(3587,.height 4),(67969,.vote 0 1),(2544,.vote 4 5),(8728,.vote 5 6),(6793,.nested 0 1),(127,.successor 3),(3460,.both 5 6),(6793,.late 5 7)],0x100000006166b015100000004f6218a41000000055cc3c881000000051ac44431000000046f7df96100000003350d67810000000267cd758100000002576fa8810000000201258a2100000000cd447c8100000002ce6214410000000267c8eb010000000133e2304100000000cd447c8100000000cd3ff201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,11],⟨[0,1,2],[5]⟩⟩,[(3647,.height 4),(2707,.height 6),(78571,.vote 0 1),(1472,.vote 4 5),(5791,.vote 5 6),(2918,.nested 5 6),(3858,.late 5 7),(1036,.slope 2 3)],0x100000005d117088100000005e47e510100000004ddf74901000000057de797a100000004529f49c100000002ddc09381000000027213e10100000002b7958d210000000209b5210100000000d0aeda01000000030bdb09a10000000248ea28c100000000d0b62d010000000139009a4100000000d0aeda01000000000000000,0x80,5⟩,
  ⟨⟨[0,0,1,3,7,11,15],⟨[0,1,2],[5]⟩⟩,[(3920,.height 4),(186,.height 5),(73421,.vote 0 1),(1312,.vote 4 5),(3213,.vote 5 6),(7328,.nested 0 1),(3478,.both 5 6),(7142,.late 5 7)],0x1000000062d4aef11000000052e64df61000000058fe5cf610000000529b087110000000499bf47110000000363e0bf8100000002a0d97f4100000002949e57910000000230bbf7b100000000e0487fc100000002690a07b100000000e0487fc100000000e04de001000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,3,7,11,23],⟨[0,1,2],[5]⟩⟩,[(1814,.height 5),(84694,.vote 0 1),(6656,.vote 5 6),(102,.successor 2),(1607,.late 5 6),(5128,.late 5 7)],0x100000004317a58710000000578fc5801000000048750ab01000000036dbbd6c10000000395a4fe010000000403316d01000000030e9aae0100000001e63ed36100000001b24da40100000001256d30010000000125a0750100000000c3c04e01000000000000000,0x4148,6⟩,
  ⟨⟨[0,0,1,3,7,11,31],⟨[0,1,2],[5]⟩⟩,[(80647,.vote 0 1),(12585,.vote 5 6),(22,.late 5 6),(6746,.late 5 7)],0x10000000444d6770100000005498cca010000000487ea7a0100000003b738640100000003c6482a0100000003c6e94c01000000030546fc01000000029bfc3e010000000243038a010000000182025c010000000001424401000000000000000,0x84090,6⟩,
  ⟨⟨[0,0,1,3,7,11,43],⟨[0,1,2],[5]⟩⟩,[(4232,.height 6),(52345,.vote 0 1),(8030,.vote 4 5),(4360,.nested 0 1),(1735,.successor 2),(3396,.successor 3),(9491,.both 4 5),(6095,.successor 5),(10317,.late 5 7)],0x10000000972be3801000000078ef8dbe1000000078ef5d8510000000880f083c1000000069d23d4a100000003c780177100000002d5a574e1000000064c7daa1100000004b953311100000001e3bde40100000002d5a14a9100000001e3b7dce1000000000000000,0x40020,5⟩,
  ⟨⟨[0,0,1,3,7,11,47],⟨[0,1,2],[5]⟩⟩,[(5322,.height 6),(48697,.vote 0 1),(9410,.vote 4 5),(6173,.nested 0 1),(3440,.successor 3),(9613,.both 4 5),(6173,.successor 5),(11171,.late 5 7)],0x10000000ab461e101000000093a08fd21000000093a05bbb1000000098d12eb410000000812ba0761000000049d047e910000000375bf4d21000000073e9db1b100000005c4418c61000000024e83e001000000024e7d5d21000000000000000,0x90120,5⟩,
  ⟨⟨[0,0,1,3,7,11,63],⟨[0,1,2],[5]⟩⟩,[(5078,.height 6),(64723,.vote 0 1),(17148,.vote 4 5),(981,.successor 2),(490,.successor 3),(1471,.gap 4 5),(981,.successor 5),(9127,.late 5 7)],0x10000000a667329610000000a6670790100000008fa1ddf0100000008ec38fd61000000077fdc600100000005e9653301000000046f150e0100000005f7656e61000000048b10240100000002f4aef001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,15,3],⟨[0,1,2],[5]⟩⟩,[(11250,.height 6),(60451,.vote 0 1),(10420,.vote 5 6),(6782,.nested 0 1),(153,.successor 3),(4162,.both 4 5),(6782,.nested 5 6)],0x100000007cb441a8100000005d3629ac100000006533a31e1000000065ad1da2100000004fe53d7e100000003feaf2e2100000002ff019e41000000027f25581100000000ffa93801000000044c73d68100000003543e89e1000000035bd63221000000027f2ccbe1000000017f88222100000000ffaf2e4100000000ffa7db41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,15,5],⟨[0,1,2],[]⟩⟩,[(4881,.height 6),(60528,.vote 0 1),(7737,.vote 4 5),(26250,.vote 5 6),(1,.both 4 5),(603,.nested 5 6)],0x1000000044a6c9c81000000045476f22100000003c481d8b100000003bbe9750100000003349525e100000002a4957e910000000214a7b82100000000f4e9774100000000f4ca040100000000814ee221000000006bbecab100000000563719e100000000409c7491000000002b13b02100000000000fb9a1000000000000000,0x3f03fc0ff81ff879ffcff93f3f9ff8bf9fe7f9fe37f9fe7f9fe37f9ff3fe7f8dff3fe7fcfe37fcff9ff3f8dff3fe7fcfc6ff9ff3f8bfe7fcfc5ff3f87f1fffff020003fffb7ffedffedffd7febfe7ddc30f9a01e40,31⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,3,7,15,7],⟨[0,1,2],[5]⟩⟩,[(1155,.height 4),(68170,.vote 0 1),(9070,.vote 5 6),(5926,.nested 0 1),(87,.successor 3),(2361,.both 4 5),(4771,.nested 5 6),(8460,.late 5 7)],0x10000000587de97c100000004cf6813610000000538fc84f10000000481fdfe51000000041f7d63b1000000034c6568110000000279466921000000020fc0fbc100000000d316160100000002bfba42f1000000020fc62cb1000000013cae311100000000d31a3d2100000000d31de6a1000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,3,7,15,11],⟨[0,1,2],[5]⟩⟩,[(3388,.height 4),(73178,.vote 0 1),(2362,.vote 4 5),(5295,.vote 5 6),(6301,.nested 0 1),(127,.both 4 5),(2913,.nested 5 6),(6436,.late 5 7)],0x100000005d752822100000004bf7d64a1000000050f3c70d1000000051fe14931000000045571125100000002fc3229f1000000025ccbe5e100000001f8108c7100000000c996720100000002c28d0001000000025ce8022100000000c99f01e100000000c9a9fe61000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,3,7,15,15],⟨[0,1,2],[5]⟩⟩,[(1974,.height 4),(73994,.vote 0 1),(1407,.vote 4 5),(2629,.vote 5 6),(6186,.nested 0 1),(1645,.both 4 5),(4212,.nested 5 6),(7953,.late 5 7)],0x100000005c4c688f100000004dc18f3e1000000052582387100000004e7539451000000046a9b16d1000000031511469100000002822e0f2100000002171381e100000000d60fce0100000002537393d100000000d60e732100000000d5ffcd21000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,3,7,15,23],⟨[0,1,2],[5]⟩⟩,[(84352,.vote 0 1),(7819,.vote 3 4),(320,.vote 5 6),(3754,.late 5 6),(3754,.late 5 7)],0x1000000040d2bc3a1000000049d6e4a0100000003c6a00e01000000033892588100000002d52c880100000002de5448010000000226bf36010000000142355a0100000000d6ce3c010000000142355a0100000000d6ce3c01000000000000000,0x1020,6⟩,
  ⟨⟨[0,0,1,3,7,15,31],⟨[0,1,2],[5]⟩⟩,[(81960,.vote 0 1),(11200,.vote 5 6),(14,.late 5 6),(6826,.late 5 7)],0x100000004d53b39c10000000558a7fa010000000494f65201000000042bd2850100000003d144aa0100000003d1ab3401000000030df98c010000000249e15a010000000186963c010000000000cd1401000000000000000,0x4400,6⟩,
  ⟨⟨[0,0,1,3,7,15,47],⟨[0,1,2],[5]⟩⟩,[(1730,.height 6),(67020,.vote 0 1),(2122,.vote 4 5),(3762,.nested 0 1),(786,.successor 2),(2534,.successor 3),(7081,.both 4 5),(4547,.successor 5),(10419,.late 5 7)],0x100000007d770ba8100000006b56232a1000000069ef001f100000005dbebbb2100000005c56549e10000000365f6d751000000028c7420a1000000043f6f8c4100000001b2fd6c0100000001b2f56aa1000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,3,7,15,63],⟨[0,1,2],[5]⟩⟩,[(1133,.height 4),(87775,.vote 0 1),(1294,.successor 2),(161,.gap 4 5),(9636,.late 5 7)],0x1000000066fb60c61000000066cf94801000000055de44f010000000564cc5d010000000455bf75810000000440ef17010000000331da1e0100000003851b98010000000227605801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,23],⟨[0,1,2],[5]⟩⟩,[(6162,.height 5),(69928,.vote 0 1),(10742,.vote 3 4),(1149,.nested 0 1),(2051,.successor 2),(4693,.both 3 4),(3199,.successor 4),(2075,.late 5 6)],0x10000000481066ff100000003f0d1634100000003f0d7c46100000002407fcaf100000001b05aa62100000002d0afe3a1000000012046d401000000012045e221000000000000000,0x2222,6⟩,
  ⟨⟨[0,0,1,3,7,31],⟨[0,1,2],[5]⟩⟩,[(3493,.height 5),(74099,.vote 0 1),(18181,.vote 3 4),(500,.successor 2),(3726,.late 5 6)],0x1000000048f977b81000000048fb2aa0100000003cf773d01000000030f2e38c1000000024f006301000000026b9c9b01000000019d131201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,11,3],⟨[0,1,2],[5]⟩⟩,[(17311,.height 5),(16390,.vote 0 1),(21192,.vote 2 3),(23142,.vote 4 5),(1724,.nested 0 1),(7517,.both 2 3),(3482,.successor 3),(9242,.nested 4 5)],0x10000000ca02b47e10000000736f9ec910000000736f298a10000000904b3d2a1000000056938b301000000048250c06100000001cdb63e0100000006502d6ee100000002b4aafda100000004826c37a100000001cdcc370100000001cdbd8f21000000000000000,0x4,5⟩,
  ⟨⟨[0,0,1,3,11,5,3],⟨[0,1,2],[]⟩⟩,[(4709,.height 4),(8521,.height 6),(10406,.vote 0 1),(28879,.vote 2 3),(27840,.vote 4 5),(14957,.vote 5 6),(292,.both 2 3),(135,.successor 3),(4260,.both 5 6)],0x10000000abbef860100000009187e984100000007aacfd08100000007280508010000000622467a810000000416dd71010000000311240b8100000004533d63810000000368651101000000028e52e5a10000000105bb90810000000622237bc10000000416bf56c10000000393f48e41000000031113c90100000001888887c10000000105acea8100000001888f0c810000000105b9f401000000000000000,0x60c038000,7⟩,
  ⟨⟨[0,0,1,3,11,5,5],⟨[0,1,2],[]⟩⟩,[(7565,.height 6),(33474,.vote 0 1),(16357,.vote 2 3),(22024,.vote 4 5),(13016,.vote 5 6),(2996,.wait 4 5 5),(4569,.nested 5 6)],0x100000006b6a7e2410000000606f08b810000000505c87441000000040d2f97410000000404a05d01000000025c5029410000000202502e8100000002adbae001000000023b71100100000001ac94cc0100000000ab6eb801000000035935ab8100000002adc4f041000000020254350100000000ab72be810000000156dd7001000000010126140100000000ab6eb801000000000000000,0x84001c480,7⟩,
  ⟨⟨[0,0,1,3,11,5,7],⟨[0,1,2],[]⟩⟩,[(3245,.height 4),(3245,.height 5),(3245,.height 6),(53128,.vote 0 1),(6295,.vote 2 3),(19529,.vote 4 5),(8068,.vote 5 6),(3245,.nested 0 1)],0x1000000079da4e30100000005cd71700100000005709a59010000000513c34201000000045a15140100000002e6b8b801000000022d0a8a01000000026aef4401000000026aef440100000001d033730100000000b9ae2e0100000002e6b8b801000000022d0a8a0100000000b9ae2e01000000011685450100000000b9ae2e01000000000000000,0xc000c108,6⟩,
  ⟨⟨[0,0,1,3,11,5,11],⟨[0,1,2],[]⟩⟩,[(4488,.height 4),(4488,.height 5),(4488,.height 6),(23554,.vote 0 1),(24988,.vote 2 3),(27449,.vote 4 5),(10545,.vote 5 6)],0x10000000a8874f80100000009073fb00100000007860a68010000000705a350010000000604d52001000000040338c00100000003026a900100000004839fd8010000000382d1a80100000002820378010000000100ce30010000000382d1a80100000003026a900100000001813548010000000100ce30010000000100ce3001000000000000000,0x3183800,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,3,11,5,15],⟨[0,1,2],[]⟩⟩,[(3504,.height 4),(3504,.height 5),(3504,.height 6),(48614,.vote 0 1),(12333,.vote 2 3),(21798,.vote 4 5),(6743,.vote 5 6)],0x10000000839415001000000070c81200100000005dfc0f001000000057b80e00100000004b300c00100000003220080010000000259806001000000038640900100000002bdc0700100000001f540500100000000c8802001000000025980600100000000c880200100000000c8802001000000000000000,0x600e00,7⟩,
  ⟨⟨[0,0,1,3,11,5,27],⟨[0,1,2],[]⟩⟩,[(3775,.height 5),(3775,.height 6),(59709,.vote 0 1),(3518,.vote 2 3),(22890,.vote 4 5),(6334,.vote 5 6)],0x100000006b15a2a0100000005e80cf60100000005100b1c0100000005100b1c01000000043809420100000003600768010000000288058e01000000021c04a10100000001b003b401000000014402c70100000000d801da01000000014402c70100000000d801da01000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,3,11,5,31],⟨[0,1,2],[]⟩⟩,[(3596,.height 5),(3596,.height 6),(61081,.vote 0 1),(1768,.vote 2 3),(22818,.vote 4 5),(7141,.vote 5 6)],0x1000000060584e80100000005a05a780100000004d296b00100000004d296b0010000000404d2e80100000003370f200100000002694b58010000000202697401000000019b8790010000000134a5ac0100000000cdc3c80100000000cdc3c801000000000000000,0x100400,5⟩,
  ⟨⟨[0,0,1,3,11,5,37],⟨[0,1,2],[]⟩⟩,[(24139,.height 6),(11025,.vote 2 3),(35316,.vote 4 5),(5382,.successor 2),(14760,.wait 4 5 5),(9379,.successor 5)],0x1000000140f60b80100000012253d9a010000000ed8a717010000000d326c9f010000000b8c109401000000069938190100000004f2e38e010000000d324bc0010000000aff3f2001000000083f6f5801000000034c92f001000000069925e00100000004f2dc6801000000034c92f001000000000000000,0x1a6000,5⟩,
  ⟨⟨[0,0,1,3,11,5,39],⟨[0,1,2],[]⟩⟩,[(24585,.height 6),(615,.vote 2 3),(31545,.vote 4 5),(9691,.both 2 3),(5202,.successor 3),(19383,.both 4 5),(8979,.successor 5)],0x100000011a597cff100000011dcf0abc10000000fb260b0010000000df3d189d10000000c3560f22100000006f9ea0c91000000053b7427610000000dcb2fc7810000000ba09d3c7100000008b86e63b1000000037cfb8401000000053b7af091000000037cf66561000000000000000,0x53000,5⟩,
  ⟨⟨[0,0,1,3,11,5,47],⟨[0,1,2],[]⟩⟩,[(27149,.height 6),(31817,.vote 4 5),(15183,.gap 2 3),(17667,.both 4 5),(8184,.successor 5)],0x10000001438a5b99100000011c9e17e110000000f643bcea1000000138112db510000000ed62069a100000009c083d871000000065bc075e10000000d8cc8b1210000000b271f86210000000a9900a591000000043d2f9e01000000043d374ce1000000000000000,0x1200,4⟩,
  ⟨⟨[0,0,1,3,11,5,63],⟨[0,1,2],[]⟩⟩,[(21938,.height 6),(15019,.vote 2 3),(63043,.vote 4 5)],0x1000000139d35b00100000011298efa010000000eb5e844010000000eb5e844010000000c42418e0100000009ce9ad801000000075af422010000000c42418e0100000009ce9ad801000000075af4220100000004e74d6c01000000000000000,0x80000,4⟩,
  ⟨⟨[0,0,1,3,11,7],⟨[0,1,2],[5]⟩⟩,[(5525,.height 4),(1368,.height 5),(77027,.vote 0 1),(10991,.vote 4 5),(932,.both 2 3),(432,.successor 3),(3725,.late 5 6)],0x1000000051f69d011000000059485eb41000000048db9528100000003fbf71e41000000036a457a0100000001b5206fa100000001236c7e0100000001b52a178100000001236c7e01000000000000000,0xc04,5⟩,
  ⟨⟨[0,0,1,3,11,11],⟨[0,1,2],[5]⟩⟩,[(34,.height 4),(9968,.height 5),(71623,.vote 0 1),(18340,.vote 4 5),(34,.slope 2 3)],0x10000000594da220100000006b017e6010000000592e81601000000047c8770010000000476b14c01000000023e43b801000000023a5fa0010000000004dd1e010000000001f20c010000000001f20c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,11,15],⟨[0,1,2],[5]⟩⟩,[(6219,.height 4),(80095,.vote 0 1),(601,.vote 2 3),(5195,.vote 4 5),(1671,.gap 2 3),(6219,.late 5 6)],0x100000006155d66310000000663d8db01000000052fccfe0100000004dd8808c1000000042b8fe6010000000215cd5be10000000163daa2010000000163daa201000000000000000,0x20c,5⟩,
  ⟨⟨[0,0,1,3,11,27],⟨[0,1,2],[5]⟩⟩,[(11300,.height 5),(88662,.vote 0 1),(37,.both 2 3)],0x100000005120a0481000000064d614a11000000050b38882100000003cf91965100000003c9e30401000000028b2300410000000286975801000000000245d421000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,11,31],⟨[0,1,2],[5]⟩⟩,[(4127,.height 5),(89474,.vote 0 1),(6399,.late 5 6)],0x1000000054e36f91100000005e1c1a20100000004b49ae8010000000439a75b310000000387742e01000000032517bd61000000025a4d7401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,15,3],⟨[0,1,2],[5]⟩⟩,[(14653,.height 5),(51009,.vote 0 1),(21313,.vote 4 5),(6513,.nested 0 1),(6513,.nested 4 5)],0x1000000091904070100000007472b6f8100000007473497410000000747349741000000057565278100000001d1c6480100000003a3b12f0100000002bac4e34100000002bac4e34100000001d1d89781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,15,5,3],⟨[0,1,2],[]⟩⟩,[(10668,.height 6),(44553,.vote 0 1),(16903,.vote 4 5),(13867,.vote 5 6),(3663,.nested 0 1),(3342,.nested 4 5),(7005,.both 5 6)],0x10000000806e8583100000007786f14c10000000700ea284100000006b3a56221000000059a5600a100000002cd2db161000000031cd0e021000000031cd3913100000002559f592100000000ef0f3b21000000044aab6bb100000003bc34d951000000036ef0133100000002cd284f4100000000ef0f3b2100000001668ec58100000000ef09d901000000000000000,0x60000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,3,15,5,5],⟨[0,1,2],[]⟩⟩,[(8008,.height 6),(49163,.vote 0 1),(22609,.vote 4 5),(12870,.vote 5 6),(2625,.nested 4 5),(4726,.nested 5 6)],0x10000000616bb56e1000000069a2d8c0100000005807d1ec1000000051754f4410000000466ccb18100000002336bd70100000002ef0fba810000000271e9c3c100000001d570b26100000000bbcc2c0100000003aafcdc0100000002ef3284c10000000233682d8100000000bbd37f010000000177825f010000000119a1c74100000000bbc12f81000000000000000,0xe000400,6⟩,
  ⟨⟨[0,0,1,3,15,5,7],⟨[0,1,2],[]⟩⟩,[(8122,.height 6),(52489,.vote 0 1),(20254,.vote 4 5),(8468,.vote 5 6),(2789,.nested 0 1),(2545,.nested 4 5),(5334,.both 5 6)],0x1000000060064860100000005aff679810000000554f9a0c10000000503b3bfc10000000443f762410000000221f2e541000000025ea63b41000000025eac156100000001c6fedd1100000000b5f6bfc100000002d81a01a1000000022213230100000000b60565c100000001110c834100000000b6085781000000000000000,0x1c0300,6⟩,
  ⟨⟨[0,0,1,3,15,5,11],⟨[0,1,2],[]⟩⟩,[(6394,.height 5),(3552,.height 6),(62039,.vote 0 1),(15178,.vote 4 5),(6443,.vote 5 6),(3552,.nested 0 1),(2842,.nested 4 5)],0x100000006f2764141000000065a08a60100000005f4655c8100000005cbbda58100000004c382d3010000000261bdc00100000002c76ddac100000002c76a314100000001fc2747c100000000cb3f400100000003046045810000000261c5130100000000cb3f400100000000cb469301000000000000000,0x18080,5⟩,
  ⟨⟨[0,0,1,3,15,5,15],⟨[0,1,2],[]⟩⟩,[(5800,.height 5),(3222,.height 6),(64400,.vote 0 1),(15250,.vote 4 5),(5528,.vote 5 6),(3222,.nested 0 1),(2578,.nested 4 5)],0x1000000064d3ce44100000005c2f8c6010000000566c67a810000000541e58f81000000045236eb01000000022917cc01000000028556e8c10000000285533f4100000001ccf251c100000000b85d440100000002291f1f0100000000b85d440100000000b8649701000000000000000,0xc0400,5⟩,
  ⟨⟨[0,0,1,3,15,5,31],⟨[0,1,2],[]⟩⟩,[(3219,.height 5),(3219,.height 6),(63163,.vote 0 1),(22901,.vote 4 5),(7498,.vote 5 6)],0x10000000509593e010000000509593e01000000045127ec01000000045127ec010000000398f69a01000000022893f60100000001cc7b4d01000000017062a401000000011449fb0100000000b831520100000000b8315201000000000000000,0x401000,5⟩,
  ⟨⟨[0,0,1,3,15,5,37],⟨[0,1,2],[]⟩⟩,[(42167,.height 6),(21690,.vote 4 5),(24095,.nested 4 5),(12048,.successor 5)],0x10000001ffa6095e10000002506f836010000001e4b866dc10000001a41738741000000179014a5810000000a193115010000001aeda62b810000001670b7954100000010d48a252100000006bb6c4a010000000d76d141010000000a191cf0c100000006bb68a081000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,15,5,39],⟨[0,1,2],[]⟩⟩,[(42359,.height 6),(21334,.vote 4 5),(24205,.nested 4 5),(12102,.successor 5)],0x1000000201f93e6a10000002531ffd6010000001e6ebae1410000001a5ffe21c100000017ab75ec810000000a24ec03010000001d4e48b781000000168afc6fc100000010e83eb36100000006c351c6010000000a24ea2e4100000006c346c981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,15,5,47],⟨[0,1,2],[]⟩⟩,[(42406,.height 6),(21245,.vote 4 5),(24232,.nested 4 5),(12116,.successor 5)],0x10000002028bc9101000000253ca472010000001e776f46010000001a6782920100000017b23a1a010000000a27cfc2010000001e776f460100000017b23a1a0100000010ed04ee0100000006c5352c0100000006c5352c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,15,5,63],⟨[0,1,2],[]⟩⟩,[(34823,.height 6),(65177,.vote 4 5)],0x10000001b3e0ee3010000001b3e0ee3010000001759c39e010000001759c39e0100000013757859010000000bace1cf0100000013757859010000000f912d14010000000bace1cf0100000007c8968a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,15,7],⟨[0,1,2],[5]⟩⟩,[(2184,.height 5),(70919,.vote 0 1),(9777,.vote 4 5),(4542,.nested 0 1),(4542,.nested 4 5),(8035,.late 5 6)],0x1000000056ca82d110000000513640b01000000051367b4810000000456ec356100000003ce8cdd010000000144d72e0100000001e74dc1810000000144de8101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,15,11],⟨[0,1,2],[5]⟩⟩,[(23,.height 4),(9574,.height 5),(73787,.vote 0 1),(16616,.vote 4 5)],0x1000000066e1e4001000000066e1e4001000000055b8bb901000000055b8bb9010000000448f932010000000223d424010000000001f95f01000000000150ea01000000000000000,0x4,5⟩,
  ⟨⟨[0,0,1,3,15,15],⟨[0,1,2],[5]⟩⟩,[(2452,.height 4),(83250,.vote 0 1),(3592,.vote 4 5),(2540,.nested 4 5),(8167,.late 5 6)],0x1000000056fa2a271000000060c8eaa0100000004dcbec901000000045f35296100000003bf19c9010000000141fac2010000000141fac201000000000000000,0x12,5⟩,
  ⟨⟨[0,0,1,3,15,31],⟨[0,1,2],[5]⟩⟩,[(2579,.height 5),(86696,.vote 0 1),(673,.both 2 3),(715,.successor 3),(8532,.late 5 6),(806,.slope 2 3)],0x100000005736391b100000005b7e9b5d100000004ba35f2a1000000048e7ed7210000000390c08d01000000027bc6ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,3,3],⟨[0,1,2],[]⟩⟩,[(9450,.height 6),(15402,.vote 1 2),(26420,.vote 3 4),(19851,.vote 4 5),(14673,.vote 5 6),(111,.successor 2),(3026,.both 3 4),(4753,.nested 4 5),(6312,.nested 5 6)],0x1000000086a5eea8100000006ba9b6ca100000007035576c100000004977fb16100000004353684c10000000470fee8810000000381ace391000000021a9dbe0100000004710d4ec10000000381b2c8f100000001c0dec8f100000002566fd08100000001c0da351100000000b38ecc0100000005425c548100000004351a46c1000000021a8a20c1000000025659d78100000001c0c7e59100000000b380260100000002ce1bcf81000000021a99d4c100000000b389d4c1000000010d433ba100000000b3862b41000000000000000,0x6010c98cc986000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,5,3,3,5],⟨[0,1,2],[]⟩⟩,[(8383,.height 6),(29715,.vote 1 2),(26520,.vote 3 4),(15210,.vote 4 5),(7550,.vote 5 6),(2480,.both 3 4),(3967,.nested 4 5),(6175,.both 5 6)],0x100000006ff45b5e1000000061d34eb8100000005f30efda100000004192093210000000391d4906100000003954ca72100000002f99846e100000001c8f0612100000003b988724100000002f979ca31000000017cb9129100000001f0bca6c1000000017ccff5f10000000098502061000000036fcc59d10000000391ce7c2100000002040821d100000001c8e42f41000000017ccff5f1000000009850206100000001c8de1b01000000009843ee810000000098563e01000000000000000,0x38101a800200200,6⟩,
  ⟨⟨[0,0,1,5,3,3,7],⟨[0,1,2],[]⟩⟩,[(5870,.height 6),(33397,.vote 1 2),(25302,.vote 3 4),(18245,.vote 4 5),(8348,.vote 5 6),(1736,.both 3 4),(2778,.nested 4 5),(4324,.both 5 6)],0x100000004e65088010000000423a8f301000000042a80b28100000002cc798a01000000027fe7e881000000028234db21000000021539d2a1000000013ff1e381000000029bc100a10000000215442661000000010aa41221000000015bc2b8a1000000010a9aea61000000006aa5f681000000027fe8d881000000013ff60501000000010a9aea61000000006aa5f681000000013ff6f501000000006aaa1801000000006aa2c501000000000000000,0x40008768020004ce7382000,10⟩,
  ⟨⟨[0,0,1,5,3,3,13],⟨[0,1,2],[]⟩⟩,[(4933,.height 6),(29855,.vote 1 2),(30419,.vote 3 4),(21787,.vote 4 5),(8443,.vote 5 6),(1474,.nested 4 5),(3090,.both 5 6)],0x1000000047a3d76a1000000043c933ec100000003dc10ad8100000003224e80c1000000029fb71b4100000001ac5567e100000001779adee100000001565ea7c10000000215b2d1a100000001ac4169210000000117da1ed100000000d96994a100000000a4af0ba1000000007673f3410000000183b8ad61000000013c5b4181000000006976c14100000000696dbf01000000000000000,0x1cf210802cccd10c0f002,10⟩,
  ⟨⟨[0,0,1,5,3,3,15],⟨[0,1,2],[]⟩⟩,[(4562,.height 6),(29786,.vote 1 2),(29590,.vote 3 4),(22424,.vote 4 5),(10233,.vote 5 6),(1100,.nested 4 5),(2305,.both 5 6)],0x1000000043a31b49100000004027ccf8100000003aaf59bc100000002fd72a381000000028c7d6a2100000001d6ee7d7100000001965bba7100000001645384e100000001f32cb3d1000000018b4323d1000000010fe60881000000010723e5d100000000c69122d1000000008ad739a100000000ebf7bd41000000004ea511a1000000004ead9a01000000000000000,0x20019d66a8803006accd88703c002,10⟩,
  ⟨⟨[0,0,1,5,3,3,19],⟨[0,1,2],[]⟩⟩,[(5865,.height 5),(8486,.height 6),(24952,.vote 1 2),(40679,.vote 3 4),(11531,.vote 4 5),(208,.successor 2),(5657,.both 3 4),(2621,.successor 4)],0x10000000b24b099e100000009215a12f1000000092d43a5e100000005e04a8e51000000053e6fe8a10000000735c86e5100000005e62c42f10000000346feb70100000005e64c41e10000000496abd8e100000001f77131a1000000045ea6e5c10000000346fadc41000000014f991601000000045ea6e5c10000000346fadc41000000014f99160100000001f7641651000000014f9600a1000000000000000,0x1e0735dcc689c0000,7⟩,
  ⟨⟨[0,0,1,5,3,3,23],⟨[0,1,2],[]⟩⟩,[(5608,.height 5),(8028,.height 6),(25988,.vote 1 2),(41466,.vote 3 4),(11265,.vote 4 5),(5224,.both 3 4),(2420,.successor 4)],0x10000000a919b230100000008c63e458100000008c63d7b0100000005a403b4810000000503913901000000074485737100000005a4032d8100000003223b1801000000058e09630100000004631df30100000001e1562101000000044d2622c100000003223a6f410000000140e4700100000003223a6f410000000140e470010000000140e3e901000000000000000,0x1e039aee6689c0000,7⟩,
  ⟨⟨[0,0,1,5,3,3,31],⟨[0,1,2],[]⟩⟩,[(4488,.height 5),(4488,.height 6),(34024,.vote 1 2),(41834,.vote 3 4),(15167,.vote 4 5)],0x10000000705a350010000000705a350010000000604d52001000000050406f001000000040338c001000000040338c001000000035804a001000000028203780100000003026a90010000000282037801000000018135480100000002019c600100000001813548010000000100ce30010000000100ce3001000000000000000,0xc000000,6⟩,
  ⟨⟨[0,0,1,5,3,3,35],⟨[0,1,2],[]⟩⟩,[(2463,.height 3),(36923,.height 6),(9313,.vote 3 5),(777,.successor 1),(17618,.gap 3 5),(16065,.nested 4 5),(16842,.successor 5)],0x10000001e694db84100000017da2bee81000000187853e8610000000ee006bc810000000ec9c653410000001432d75a010000000fb5c4c10100000006bb9f8f0100000018afc294e10000001432b839410000000b38a0c2e10000000ef62594010000000b389c2f01000000047d0b46010000000ef62b12410000000b38a0c2e1000000047d0eef8100000006bb90e901000000047d0b4601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,3,39],⟨[0,1,2],[]⟩⟩,[(2244,.height 3),(37241,.height 6),(8469,.vote 3 5),(897,.successor 1),(17947,.gap 3 5),(16153,.nested 4 5),(17050,.successor 5)],0x10000001e89d7cc4100000017f827b68100000018923853610000000ef17a82810000000ed7d28441000000144f05b5010000000fcbaf1b0100000006c501e7010000001a83a33161000000144f0b33410000000b485d14e10000000fcbaf1b010000000b485881010000000483569a010000000b485d14e100000004835a43810000000483569a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,3,47],⟨[0,1,2],[]⟩⟩,[(31035,.height 6),(42363,.vote 3 5),(17735,.nested 4 5),(8867,.successor 5)],0x100000018c628878100000016f51f7501000000150ee100a1000000127f96ca8100000010843543c10000000edd3f11010000000c630b1c01000000076ea3320100000013d1e53c810000001084465ac10000000c633623a100000009e8ed2001000000076eb1d80100000004f476900100000004f4818c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,3,51],⟨[0,1,2],[]⟩⟩,[(37100,.height 6),(11283,.vote 3 4),(8065,.successor 1),(22582,.gap 3 5),(6452,.nested 4 5),(14517,.successor 5)],0x100000019b0554281000000172a41c08100000014a426eb810000000d11e512810000000a8bca3d8100000015df73790100000010d34793010000000792507f010000001b3890a3010000001545a47901000000095fcc250100000010d342b1010000000c9e73d981000000050c35aa0100000007923a8601000000050c270401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,3,3,55],⟨[0,1,2],[]⟩⟩,[(34674,.height 6),(19094,.vote 3 5),(23116,.gap 3 5),(11558,.successor 5),(11558,.slope 1 2)],0x100000017402fc40100000017402fc40100000014aad520010000000ceac534010000000a556a900100000014aad5200100000012157a7c0100000007c00fec0100000013a24a7801000000113906f00100000007c00fec010000000f801fd8010000000ceac53401000000052ab54801000000052ab54801000000000000000,0x110,4⟩,
  ⟨⟨[0,0,1,5,3,3,63],⟨[0,1,2],[]⟩⟩,[(28504,.height 6),(49039,.vote 3 4),(22456,.vote 4 5)],0x1000000197c0c4001000000197c0c4001000000164c8ab801000000131d0930010000000fed87a8010000000fed87a8010000000cbe062001000000098e849801000000131d0930010000000fed87a801000000098e8498010000000cbe062001000000098e849801000000065f031001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,5],⟨[0,1,2],[]⟩⟩,[(989,.height 3),(7416,.height 5),(31981,.vote 1 2),(32706,.vote 3 4),(25924,.vote 4 5),(63,.both 1 2),(921,.both 4 5)],0x100000005fd6d968100000005e856b74100000005104c8d2100000003ffa8504100000003279d39e100000002b98b71b100000001e8b3d0a100000001778534a100000000c6047f1100000000a9bcef410000000054db4cb1000000003892d0a10000000038974e01000000000000000,0x63862,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,5,3,7,3],⟨[0,1,2],[]⟩⟩,[(7070,.height 6),(32212,.vote 1 2),(25957,.vote 3 4),(12311,.vote 4 5),(11561,.vote 5 6),(2134,.both 3 4),(3975,.both 4 5),(4779,.nested 5 6)],0x1000000060b3d85e10000000505d7a321000000051ec8afa1000000036851976100000003127c60e1000000033a61c6b1000000028f717c010000000189456de1000000028f4ee3010000000147a8d3610000000147b82931000000008317920100000003bd5374e100000003126a67a1000000018935aae100000001b11b10b10000000147b68f0100000000831649e10000000189278a0100000000830917210000000083155bc1000000000000000,0x40e0a4c001c311800,7⟩,
  ⟨⟨[0,0,1,5,3,7,5],⟨[0,1,2],[]⟩⟩,[(3480,.height 3),(8667,.height 6),(42227,.vote 1 2),(21481,.vote 3 4),(9775,.vote 4 5),(5941,.vote 5 6),(3242,.both 4 5),(5187,.nested 5 6)],0x100000008fdbd438100000008bb78bf4100000007c74fa8c100000005ba36d0c100000004aac8a9c100000004b67eb61100000003e3a37d710000000255623ac100000003e3ad52a100000001f1d6a95100000001f1d1680100000000c7209001000000053b66374100000004aacd68c1000000030144d8c1000000025566f9c100000001f1d2157100000000c7211ac100000002556a188100000000c724c44100000000c7209001000000000000000,0x325064a300,6⟩,
  ⟨⟨[0,0,1,5,3,7,7],⟨[0,1,2],[]⟩⟩,[(7359,.height 6),(36548,.vote 1 2),(26038,.vote 3 4),(10596,.vote 4 5),(8125,.vote 5 6),(2221,.both 3 4),(4138,.both 4 5),(4975,.nested 5 6)],0x100000006034e4fe1000000053a5facf1000000055458e221000000038bf28fd100000003329b12e10000000314e3d86100000002aa262f5100000001994ab4c100000002aa23fcd100000001550fc3b100000001550d2561000000008869e0010000000332b1622100000001995d72e100000001551d7f51000000008876f4c100000001994c83e100000000886f896100000000886d7121000000000000000,0x9c0518011c193001802,7⟩,
  ⟨⟨[0,0,1,5,3,7,13],⟨[0,1,2],[]⟩⟩,[(1381,.height 4),(1381,.height 5),(3391,.height 6),(30931,.vote 1 2),(29991,.vote 3 4),(20209,.vote 4 5),(12715,.vote 5 6)],0x1000000054348c901000000054348c90100000004933ede0100000003e334f30100000003332b080100000002bca2cb0100000002341b9f0100000001d317320100000001e89b0201000000015551ee0100000001230d470100000000c208da01000000013c15f80100000000ed107a01000000004f057e01000000004f057e01000000000000000,0x23240204c8004102,8⟩,
  ⟨⟨[0,0,1,5,3,7,15],⟨[0,1,2],[]⟩⟩,[(1632,.height 5),(3566,.height 6),(30248,.vote 1 2),(28506,.vote 3 4),(20955,.vote 4 5),(14277,.vote 5 6),(816,.both 4 5)],0x100000004bf87000100000004b53b5601000000042acfb601000000038bccc20100000002fa84060100000002abe5f30100000002303e800100000001ca38560100000001af61b10100000001304bb0010000000132127e0100000000cc0c540100000000965f0a0100000000321fae0100000000321fae01000000000000000,0x123240383486c0070402,9⟩,
  ⟨⟨[0,0,1,5,3,7,19],⟨[0,1,2],[]⟩⟩,[(5810,.height 5),(8317,.height 6),(27554,.vote 1 2),(40109,.vote 3 4),(10290,.vote 4 5),(5412,.both 3 4),(2507,.successor 4)],0x10000000af3056d8100000009172329c100000009171e5f8100000005d805cd410000000531ca7e81000000078784459100000005d8029bc1000000033f208e01000000048b8a658100000001f2a9f081000000033f1c9021000000014c736c010000000474cb80e1000000033f1c9021000000014c736c01000000014c703a81000000000000000,0x71a76558000,6⟩,
  ⟨⟨[0,0,1,5,3,7,23],⟨[0,1,2],[]⟩⟩,[(900,.height 5),(12928,.height 6),(32561,.vote 1 2),(40281,.vote 3 4),(791,.vote 4 5),(5298,.both 3 4),(2454,.successor 4),(4787,.slope 5 6)],0x1000000080ae3d0c100000006390d5ae100000006390ee2c1000000030b869da10000000268d4bc41000000058027d37100000003ae4e8611000000012373d1010000000472e63cc100000001e815c041000000032d8f8a11000000014569aa01000000032d8f8a11000000014569aa0100000001456f9141000000000000000,0x78e4ee5300000,7⟩,
  ⟨⟨[0,0,1,5,3,7,31],⟨[0,1,2],[]⟩⟩,[(1783,.height 5),(9071,.height 6),(43306,.vote 1 2),(40617,.vote 3 4),(1580,.vote 4 5),(3644,.slope 5 6)],0x10000000674783a010000000674783a01000000053def2801000000040766160100000002d0dd0401000000040766160100000002d0dd0401000000019a53f201000000030856ad0100000001d1cd9b0100000001d1cd9b0100000001368912010000000136891201000000000000000,0x38a00000,6⟩,
  ⟨⟨[0,0,1,5,3,7,39],⟨[0,1,2],[]⟩⟩,[(25857,.height 6),(21842,.vote 3 4),(13058,.vote 4 5),(917,.successor 1),(13387,.gap 3 5),(12470,.both 4 5),(12470,.successor 5)],0x1000000146ec38fc1000000105ac4d7810000001309fe8dc10000000a5ebf93810000000a447c9a4100000009f959aa8100000009f9565561000000047cfd48c10000000ef5fc8061000000077afe4031000000077b06950100000002fe02a20100000008f9fa918100000002fdfbf7c100000002fe02a201000000000000000,0x810,4⟩,
  ⟨⟨[0,0,1,5,3,7,47],⟨[0,1,2],[]⟩⟩,[(19800,.height 6),(28876,.vote 3 4),(24113,.vote 4 5),(4130,.successor 2),(4130,.gap 3 5),(11541,.both 4 5),(7411,.successor 5)],0x100000011ffcf60a10000000ded7e82410000000f3ae08fa10000000a6cd97e4100000009b118816100000007274f269100000005c4d602a100000004275073210000000bfff9aa5100000006ec478e210000000513ad490100000002c4e77e0100000002c4eb5a21000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,7,55],⟨[0,1,2],[]⟩⟩,[(22533,.height 6),(27260,.vote 3 4),(7144,.vote 4 5),(3331,.both 1 2),(5123,.wait 1 2 1),(15294,.both 3 4),(13200,.both 4 5),(6115,.successor 5)],0x10000000fe06e605100000011b62972910000000fe070e3710000000a5f3e65b1000000088983bdf10000000c3b7d31a10000000c3b81f82100000005812e00010000000cd819d04100000005812f98c1000000092c9f1cf100000003ab720c0100000003ab73a4c1000000000000000,0x420,4⟩,
  ⟨⟨[0,0,1,5,3,7,63],⟨[0,1,2],[]⟩⟩,[(20598,.height 6),(42530,.vote 3 4),(36872,.vote 4 5)],0x1000000126a821001000000126a821001000000101d31ce010000000dcfe18c010000000b82914a010000000b82914a01000000093541080100000006e7f0c6010000000b82914a0100000006e7f0c60100000006e7f0c601000000049aa08401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,13,3],⟨[0,1,2],[]⟩⟩,[(1267,.height 4),(4587,.height 6),(29271,.vote 1 2),(28430,.vote 3 4),(15317,.vote 4 5),(19863,.vote 5 6),(1267,.wait 5 6 6)],0x100000005287712a1000000051add4c21000000047d94a70100000003cbe558210000000327cfcfc100000002df503dc10000000258ad9b2100000001d20af88100000001d06c55f1000000015096969100000000c4c5b34100000001b2fd6c01000000016a7dda0100000000d97eb6010000000090ff2401000000006cbf5b0100000000487f920100000000487f9201000000000000000,0x310200000e328c00380002,8⟩,
  ⟨⟨[0,0,1,5,3,13,5],⟨[0,1,2],[]⟩⟩,[(12046,.height 6),(46257,.vote 1 2),(18496,.vote 3 4),(11014,.vote 5 6),(305,.both 1 2),(164,.successor 3),(4457,.both 4 5),(7262,.nested 5 6)],0x1000000089587cb7100000008606f5b91000000077c529a0100000006c5c2fbc10000000558c30ed100000004d7524af10000000447007ad100000003353bafa1000000039086a45100000002ac661b410000000111be200100000004cff3263100000004471611610000000390889bc100000002ac67bed1000000019aa52ad10000000111bf6fa1000000019aa79ef10000000111c6c2a1000000000000000,0x18582,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,5,3,13,7],⟨[0,1,2],[]⟩⟩,[(1171,.height 4),(1171,.height 5),(3809,.height 6),(29038,.vote 1 2),(30203,.vote 3 4),(15998,.vote 4 5),(18609,.vote 5 6)],0x10000000566d177010000000566d1770100000004b6d632010000000406daed010000000356dfa8010000000313de5601000000028563ba0100000001f6e91e0100000001ee712601000000015ff68a0100000000d9f3e601000000014f069a0100000000c903f601000000006481fb0100000000430152010000000043015201000000000000000,0x10200001ce50e00,8⟩,
  ⟨⟨[0,0,1,5,3,13,13,3],⟨[0,1,2],[]⟩⟩,[(2562,.height 4),(7617,.height 7),(39929,.vote 1 2),(5850,.vote 3 4),(14001,.vote 5 6),(23694,.vote 6 7),(2050,.nested 5 6),(4296,.both 6 7)],0x1000000083f72a3c100000007bf3acd41000000071330c04100000006b3b3e84100000005b5557ac100000005d64e990100000004f3595b810000000428167201000000043ddcce410000000376b8c1c10000000232c74f0100000003c7d4e61100000002effc110100000001bb67c481000000025aa6534100000001bb5e9cc100000000d018cb01000000049703124100000003d2cd944100000002dcfeb4410000000295eb6d01000000021b02950100000001b7cc1101000000016e7ac641000000009295b901000000016e8865c10000000092a09f010000000092994c01000000000000000,0x104080080000bc800000000,6⟩,
  ⟨⟨[0,0,1,5,3,13,13,5],⟨[0,1,2],[]⟩⟩,[(18579,.height 7),(30926,.vote 1 2),(5800,.vote 5 6),(9433,.vote 6 7),(7032,.both 1 2),(9652,.nested 5 6),(12547,.nested 6 7),(6032,.slope 4 5)],0x10000000ad0923da10000000f9f1ab2410000000a8b908fe10000000cf0f9234100000008634effa100000008cad72da10000000932692fe100000007b6bb4fa10000000a81e4954100000006bdc04c21000000040b72768100000007400c1d81000000035ef4bf81000000035ef4bf81000000067673f381000000035ee27001000000015927600100000009c44b2da100000005872a68e100000007d6df3121000000040b7c88a100000004da97a341000000040b7d730100000006766e7541000000035edddc21000000015923b68100000003cb73234100000000aca25601000000015936060100000003b5adf3010000000159276001000000000000000,0x411000,5⟩,
  ⟨⟨[0,0,1,5,3,13,13,7],⟨[0,1,2],[]⟩⟩,[(3177,.height 4),(8112,.height 7),(50700,.vote 1 2),(7592,.vote 3 4),(10086,.vote 5 6),(12466,.vote 6 7),(2541,.nested 5 6),(5327,.both 6 7)],0x100000008cc9f5ab1000000084b7af2310000000794d7eee10000000725e03c21000000060923b4a100000005f578767100000005189615a10000000442acbb610000000465293c41000000038ceb2b6100000002215873210000000412adacd10000000331f2add100000001c662f5510000000265cfffc100000001c670b0f100000000b5c3446100000004bdcadd61000000038cf84551000000029c6aa651000000022162ee4100000001c683007100000000b5d1ea6100000001c66b7b6100000000b5bf198100000000b5ca1601000000000000000,0x884042006020010002,6⟩,
  ⟨⟨[0,0,1,5,3,13,13,13],⟨[0,1,2],[]⟩⟩,[(3026,.height 4),(11523,.height 7),(41071,.vote 1 2),(8683,.vote 3 4),(9471,.vote 5 6),(6889,.vote 6 7),(6270,.both 1 2),(4571,.nested 5 6),(7153,.nested 6 7),(1344,.slope 4 5)],0x100000009aa7aa9a10000000d46d370410000000956a1a5e10000000b5910b12100000007ed5769e1000000068285cf4100000006abb3a18100000005dc55b18100000007f106812100000004e248efe100000002ee2cad81000000070a4b0c61000000040516a7c100000002711d9a210000000502d7fee10000000271222e0100000000fa0dac010000000770da01210000000482278fe100000002ee2cad810000000502dd7d21000000027126c1e100000000fa1155810000000482a600a10000000210fc3a2100000000fa0a028100000002f838dec100000000fa0dac01000000000000000,0x12c223040402,6⟩,
  ⟨⟨[0,0,1,5,3,13,13,15],⟨[0,1,2],[]⟩⟩,[(3018,.height 4),(5433,.height 6),(3422,.height 7),(53698,.vote 1 2),(8539,.vote 3 4),(12189,.vote 5 6),(11286,.vote 6 7),(2415,.nested 5 6)],0x100000008f947a3410000000897677c4100000007a59730410000000754fd0881000000060cd6fda1000000063af4b741000000053d9cc24100000004518acc81000000048b10240100000003993fd80100000002344ee401000000042650d1e1000000032bd9dcc100000001ccada7a10000000284dfe40100000001cc9fec0100000000c3cef401000000035f82a7a100000002061df08100000001afba760100000000acb0fc0100000001afc831a100000000acbbf88100000000acb0fc01000000000000000,0x22311080611804206a0002,7⟩,
  ⟨⟨[0,0,1,5,3,13,13,19],⟨[0,1,2],[]⟩⟩,[(5781,.height 6),(3212,.height 7),(39433,.vote 1 2),(36734,.vote 3 4),(8343,.vote 4 5),(3927,.vote 5 6),(2569,.nested 5 6)],0x10000000847a90e8100000007fe23a54100000007465e5b81000000067600128100000005625564c10000000539002fb100000004611030010000000396e82c6100000002df2b20010000000264a3f00100000001cb7af4010000000396d4f28100000002df0fa8c100000001cb6d3861000000016f9590010000000113b02c0100000000b7cac801000000035fbffec100000002ba5aafc10000000227555b8100000000b7cac80100000000b7bfcb81000000000000000,0x2000ca82030002,7⟩,
  ⟨⟨[0,0,1,5,3,13,13,23],⟨[0,1,2],[]⟩⟩,[(5990,.height 6),(3328,.height 7),(54175,.vote 1 2),(27073,.vote 3 4),(1574,.vote 4 5),(5198,.vote 5 6),(2662,.nested 5 6)],0x1000000073f43828100000006b3a070810000000634ac708100000005bc13a30100000004e30b558100000005942a5a01000000048993480100000003b81cd84100000002f9b80001000000027ac4000100000001dc13000100000003550569c100000002a7c1558100000001dc09d841000000017cdc0001000000011da5000100000000be6e000100000002d3987a81000000023b42ad0100000000be6e000100000000be66ad01000000000000000,0x101018ac000006,8⟩,
  ⟨⟨[0,0,1,5,3,13,13,31],⟨[0,1,2],[]⟩⟩,[(4649,.height 6),(2583,.height 7),(39543,.vote 1 2),(24330,.vote 3 4),(10383,.vote 4 5),(11612,.vote 5 6),(4833,.vote 6 7),(2066,.nested 5 6)],0x1000000079edfd40100000007a6434ec100000006cff71401000000060fd5498100000005322594010000000505d0b3810000000436e7f3810000000376c62901000000024f33a80100000002054d330100000001bb66be0100000002e2ea9901000000024f2158810000000171772141000000012799d40100000000ddb35f010000000093ccea0100000001bb5f6b010000000093ccea010000000093c59701000000000000000,0x9000430c000006,7⟩,
  ⟨⟨[0,0,1,5,3,13,13,45],⟨[0,1,2],[]⟩⟩,[(4092,.height 6),(5857,.height 7),(47049,.vote 1 2),(23220,.vote 3 4),(9942,.vote 4 5),(4001,.vote 5 6),(261,.both 1 2),(3812,.both 4 5),(1766,.successor 5)],0x1000000094a2669e1000000091d74af11000000083353e181000000079741d951000000063d440b410000000495a5af2100000003f3e73001000000037edd24410000000507c37a11000000041d965ac100000002494b3481000000041d8711a10000000333664c81000000015f24cd81000000030c6ba0d100000002494e89a100000000ea16c201000000030c8199d1000000024960d92100000000ea256801000000015f3c216100000000ea281281000000000000000,0x810a101282,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,5,3,13,13,47],⟨[0,1,2],[]⟩⟩,[(3718,.height 6),(5322,.height 7),(46077,.vote 1 2),(24106,.vote 3 4),(11782,.vote 4 5),(3927,.vote 5 6),(3463,.both 4 5),(1604,.successor 5)],0x100000008966f1691000000083cd2bdd1000000078c83e9e100000006e42f0db100000005b3a811b1000000043f6b3441000000039fdc094100000003357926f100000004d170c3a100000003bd50b1110000000213dd3a0100000003aeaf062100000002e8877c21000000013f17756100000002d9ff9b810000000213d4a13100000000d4bee4010000000213d4a13100000000d4bee40100000000d4b80361000000000000000,0x2021210045002,6⟩,
  ⟨⟨[0,0,1,5,3,13,13,63],⟨[0,1,2],[]⟩⟩,[(1710,.height 6),(3162,.height 7),(32995,.vote 1 2),(33780,.vote 3 4),(24621,.vote 4 5),(3731,.vote 5 6)],0x100000004bcf5940100000004bcf59401000000043191fc0100000003a62e6401000000031acacc01000000031acacc01000000028f6734010000000204039c010000000258f18d8100000001de7a3c01000000015c78fc01000000021ecb140100000001c453e601000000010f658a010000000169dcb801000000010f658a0100000000b4ee5c010000000061d8d401000000000000000,0x410100004000000006,8⟩,
  ⟨⟨[0,0,1,5,3,13,13,77],⟨[0,1,2],[]⟩⟩,[(2974,.height 4),(26765,.height 7),(21108,.vote 1 2),(13466,.vote 5 6),(11896,.gap 4 6),(11896,.nested 5 6),(11896,.successor 6)],0x100000013f0f3ad01000000159a62cf0100000012478bde0100000016b610e10100000012479a84010000000d4b45cb010000000ba1ddfc010000000ba1e54f010000000e66f8bf010000000b141f5d0100000004fc376d010000001247b426810000000ef4d23901000000084f195a810000000b14243f01000000084f195a810000000352cf9e010000000b143a3801000000084f2baa010000000352de440100000004fc4d66010000000352de4401000000000000000,0x10400,5⟩,
  ⟨⟨[0,0,1,5,3,13,13,79],⟨[0,1,2],[]⟩⟩,[(29009,.height 7),(13265,.vote 1 2),(20015,.vote 5 6),(14504,.gap 4 6),(11604,.nested 5 6),(11604,.successor 6)],0x100000013c6cf1a010000001565c592010000001227d14f01000000167a69e2010000001227cda5810000000d4ae694010000000babe8c9010000000babe8c9010000000ed9263d010000000b3d264b01000000052ff19d01000000146247d2610000000f8fbede0100000008ea618d010000000c7b3bbc8100000008ea4f3d8100000003e3ec0e01000000081ae2a781000000033dfb9601000000033decf001000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,5,3,13,13,95],⟨[0,1,2],[]⟩⟩,[(28571,.height 7),(19963,.vote 1 2),(18165,.vote 5 6),(8811,.both 1 2),(16326,.nested 5 6),(8163,.successor 6)],0x10000001570681b610000001a964863d1000000141218c881000000184f555f91000000123efded01000000132887736100000011ca3820810000000ff71d45010000000dded16c31000000091f82a00100000006d7a1f8010000001531d1a9510000000f347963810000000b675a20410000000b3cbc75e100000006d7a1f801000000048fc15001000000048fb9fd01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,13,13,109],⟨[0,1,2],[]⟩⟩,[(26338,.height 7),(19714,.vote 1 2),(40779,.vote 5 6),(13169,.gap 4 6)],0x100000011a937a4010000001321fc47010000001030730101000000112ba0c3010000000dfb4c0c810000000bc62518010000000a4d60750100000008d49bd2010000000eb7ae5e010000000bc625180100000005e3128c0100000011a937a4010000000f35453f0100000008d49bd2010000000d3ee9bb010000000b09c2c68100000005e3128c01000000046a4de90100000002f1894601000000000000000,0x1000008000000000,6⟩,
  ⟨⟨[0,0,1,5,3,13,13,111],⟨[0,1,2],[]⟩⟩,[(26090,.height 7),(20392,.vote 1 2),(40473,.vote 5 6),(13045,.gap 4 6)],0x1000000117ea5340100000012f3dda30100000010096cc50100000011023d0f010000000dd9981e810000000ba9c378010000000a348b090100000008bf529a010000000e943456010000000ba9c3780100000005d4e1bc0100000013892769010000000f109c7b0100000008bf529a010000000f4ed08d810000000aef27408100000005d4e1bc0100000002ea70de01000000000000000,0x2000008000000000,6⟩,
  ⟨⟨[0,0,1,5,3,13,13,127],⟨[0,1,2],[]⟩⟩,[(22341,.height 7),(74471,.vote 1 2),(3187,.vote 5 6)],0x100000012030a068100000012030a06810000000f83dba7810000000f83dba7810000000d04ad48810000000f83dba7810000000d04ad48810000000a857ee9810000000c7be7db0100000009fcb97c01000000077d8b1d010000000c7be7db0100000009fcb97c01000000077d8b1d0100000009fcb97c01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,13,15,3],⟨[0,1,2],[]⟩⟩,[(8457,.height 7),(43700,.vote 1 2),(6267,.vote 3 4),(11809,.vote 5 6),(16743,.vote 6 7),(2552,.both 4 5),(4755,.both 5 6),(5717,.nested 6 7)],0x100000007aa2a3191000000066fd9a1710000000689f35151000000058d424a610000000534bea501000000053718f9c1000000046543530100000003accb02a1000000038a9d4c81000000030ff15a3100000001d665086100000002c17f3f510000000187f6fa510000000187edf5c1000000009cc8b80100000004e8a2f5910000000416d07151000000031000210100000002c3f619c1000000024084cf0100000001d670daa10000000187fb8e31000000009cd398610000000187ef2411000000009cc9a9e1000000009cc27301000000000000000,0x80200000c80000000,6⟩,
  ⟨⟨[0,0,1,5,3,13,15,5],⟨[0,1,2],[]⟩⟩,[(15695,.height 7),(34897,.vote 1 2),(7424,.vote 5 6),(11269,.vote 6 7),(5827,.wait 1 2 1),(9193,.both 5 6),(10761,.nested 6 7),(4934,.slope 4 5)],0x1000000093922ffc10000000cef23f46100000009127dcf810000000a6737dc91000000072b25f4610000000791a6264100000007f82aa801000000069dfc7ee1000000087125875100000005839fc5a1000000034ef93a2100000002c1dd074100000002c1dd074100000002c1d07a01000000011a536401000000082476842100000004a9303f81000000064777cae1000000034f021661000000041c06ca01000000034f0252e100000005222b5b5100000002c1cf4ba1000000011a527221000000008d33bca1000000011a5d6ea1000000011a536401000000000000000,0x50101000,5⟩,
  ⟨⟨[0,0,1,5,3,13,15,7],⟨[0,1,2],[]⟩⟩,[(9233,.height 7),(44086,.vote 1 2),(6961,.vote 3 4),(12245,.vote 5 6),(13255,.vote 6 7),(2787,.both 4 5),(5192,.both 5 6),(6241,.nested 6 7)],0x10000000804f9dc6100000007071ca0f1000000072398a2b1000000060fbb73e100000005af0496b1000000055834ee7100000004cc6ca13100000004030f72e100000003dddbc2010000000357ecf0b100000002018bb48100000003025b342100000001abf85c5100000001abff771100000000ab3420010000000476c822b10000000357ce26b1000000027536313100000002017312e100000001abeaa0b100000000ab23748100000001abf5837100000000ab2c29e100000000ab31d8e1000000000000000,0x403000188000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,5,3,13,15,13],⟨[0,1,2],[]⟩⟩,[(3118,.height 4),(7926,.height 7),(52893,.vote 1 2),(9128,.vote 3 4),(11032,.vote 5 6),(8350,.vote 6 7),(2905,.both 5 6),(4648,.nested 6 7)],0x100000008b0571e610000000872414ec100000007745e7261000000074a1b05c1000000060cab175100000005e21a094100000004ff564741000000044a08f5e10000000496fcb3710000000392fdfdc100000002299490a10000000330a338f100000001c983bbc100000001c97a420100000000bb919401000000045bd4b5c1000000037c2d915100000002175439e1000000026447f77100000001be120bc100000000b27168a100000001be120bc100000000b27168a100000000b269d401000000000000000,0x110220612040d4002,7⟩,
  ⟨⟨[0,0,1,5,3,13,15,15],⟨[0,1,2],[]⟩⟩,[(2076,.height 4),(7251,.height 7),(51194,.vote 1 2),(5728,.vote 3 4),(13921,.vote 5 6),(14800,.vote 6 7),(1934,.both 5 6),(3095,.nested 6 7)],0x100000007c538721100000007597aead100000006ba5f75110000000652b30f3100000005926a9a9100000005ae8a274100000004df163e41000000042de7b5410000000434ded271000000037b8f1e11000000025275234100000002c9181a2100000001bdc20e7100000001bdbf540100000000edcee8010000000252166e9100000001647afd41000000012909da110000000076d753410000000128fc1e710000000076cc56c10000000076ca2801000000000000000,0x111118200c23004100ba800002,7⟩,
  ⟨⟨[0,0,1,5,3,13,15,19],⟨[0,1,2],[]⟩⟩,[(2668,.height 5),(2668,.height 6),(2668,.height 7),(38289,.vote 1 2),(36277,.vote 3 4),(11514,.vote 4 5),(5917,.vote 5 6)],0x10000000727f860010000000727f860010000000642f95401000000055dfa48010000000478fb3c01000000048c107d0100000003c6df880100000002fb52280100000002958b780100000001fce17001000000017da914010000000262a82001000000017da9140100000000e4ff0c010000000098aa080100000002fb5228010000000262a8200100000001c9fe18010000000098aa08010000000098aa0801000000000000000,0x9800c2a02010002,7⟩,
  ⟨⟨[0,0,1,5,3,13,15,23],⟨[0,1,2],[]⟩⟩,[(2586,.height 5),(2586,.height 6),(2586,.height 7),(36836,.vote 1 2),(37183,.vote 3 4),(12198,.vote 4 5),(6026,.vote 5 6)],0x100000006efaa500100000006efaa50010000000611b506010000000533bfbc010000000455ca720100000004871d660100000003a9281c0100000002e3dc4c01000000028136640100000001ed3d88010000000171ee2601000000024fe370010000000171ee260100000000ddf54a010000000093f8dc01000000024fe3700100000001bbea94010000000093f8dc010000000093f8dc01000000000000000,0x4d0030a842010002,7⟩,
  ⟨⟨[0,0,1,5,3,13,15,31],⟨[0,1,2],[]⟩⟩,[(1270,.height 5),(1270,.height 6),(2192,.height 7),(31919,.vote 1 2),(32520,.vote 3 4),(14970,.vote 4 5),(11116,.vote 5 6),(4743,.vote 6 7)],0x100000004f735b00100000004f735b001000000046fd37c0100000003e871480100000003610f140100000003610f140100000002d9ace00100000002524aac0100000001e549660100000001823cf40100000001438644010000000171d0da0100000000f79f1d0100000000bc241001000000007d6d600100000000da028c010000000048ab84010000000048ab8401000000000000000,0x8240000460d30508c4022a9808002,8⟩,
  ⟨⟨[0,0,1,5,3,13,15,45],⟨[0,1,2],[]⟩⟩,[(490,.height 6),(5731,.height 7),(37746,.vote 1 2),(31096,.vote 3 4),(24908,.vote 4 5),(30,.both 4 5)],0x100000005aac3596100000005aa92e64100000004f8b73c0100000004469af84100000003949f0141000000039296cd6100000002e176906100000002306679c10000000194391121000000018588ec41000000018001aa0100000003327cef4100000001ea4e23c1000000014b9db3810000000147ee3201000000002e89af21000000001fb93d81000000001c09bc010000000001d7c0c1000000000000000,0x100000840000,6⟩,
  ⟨⟨[0,0,1,5,3,13,15,47],⟨[0,1,2],[]⟩⟩,[(2375,.height 6),(3399,.height 7),(35243,.vote 1 2),(31727,.vote 3 4),(18122,.vote 4 5),(5897,.vote 5 6),(2212,.both 4 5),(1025,.successor 5)],0x100000005b4bb0e4100000005ba172541000000050ae23b010000000479b5f18100000003b730948100000002c96255410000000263797741000000021f8ab5810000000325ed1e8100000002636c04c10000000153acc98100000001db8b718100000000cbcb9c810000000153a522210000000087d764010000000153b771a10000000087e60a010000000087dfea81000000000000000,0x840000c0d1400092002,7⟩,
  ⟨⟨[0,0,1,5,3,13,15,63],⟨[0,1,2],[3]⟩⟩,[(74526,.vote 1 2),(1771,.wait 1 2 1),(6276,.late 3 7),(13710,.late 3 8),(3717,.slope 6 7)],0x10000000cd93d06c10000000c3aecb1c10000000b01f841e10000000a22d2e9d100000008b1c2ec010000000ad30b350100000008fc93c10100000006c0c5eb01000000083835738100000006c0c5eb01000000048ba6498100000004779bac010000000359b4c1010000000359b4c101000000023bcdd601000000023bcdd601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,13,15,63],⟨[0,1,2,3],[]⟩⟩,[(5675,.height 6),(5675,.height 7),(68184,.vote 1 2),(14791,.vote 3 4),(5675,.wait 1 2 1)],0x1000000095856a1110000000657a16a0100000007bad0e1410000000512e78801000000057f257e01000000057f257e01000000043a6b9c0100000006e254f541000000043a6b9c01000000032bd0b501000000028973c40100000001e716d30100000001e716d3010000000144b9e2010000000144b9e201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,13,15,79],⟨[0,1,2],[]⟩⟩,[(21183,.height 7),(34375,.vote 1 2),(14230,.vote 5 6),(114,.successor 2),(228,.successor 3),(10648,.gap 4 6),(9919,.both 5 6),(9304,.successor 6)],0x10000000e64a185c10000000f70337d710000000d33f5eac10000000d19f66aa10000000d2a1f93e100000009a201bfc100000008715624c1000000086ac994210000000841310441000000081df93e7100000003b53449610000000b1f6fe491000000064b428a71000000064b41b08100000002a7b8ca0100000005f33641f10000000261493e610000000261489001000000000000000,0x820000,5⟩,
  ⟨⟨[0,0,1,5,3,13,15,95],⟨[0,1,2],[]⟩⟩,[(20906,.height 7),(34530,.vote 1 2),(17855,.vote 5 6),(6802,.both 1 2),(13604,.both 5 6),(6302,.successor 6)],0x10000000f64b2f8e100000011bad37a410000000e772e15a10000000eb065bee10000000d0e9214210000000dc2e078410000000cd55b95010000000b6cbf938100000008291c83210000000687499f2100000004e5771e810000000ae17b9bc100000008291c832100000004e578ac010000000343a5c8010000000343a43a81000000000000000,0x50000,4⟩,
  ⟨⟨[0,0,1,5,3,13,15,111],⟨[0,1,2],[]⟩⟩,[(8788,.height 7),(57806,.vote 1 2),(379,.vote 3 4),(32906,.vote 5 6),(121,.both 4 5)],0x100000006f3d72c2100000006f450e1a100000005f828ccd100000005f9a2c70100000004fcbb90d100000006d264db5100000005da6dda5100000004e2b7fca100000004037edf410000000304dc8b9100000002f247b40100000002fe725c3100000002ebdd84a10000000205b7f14100000001f6da780100000000076ebca1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,5,3,13,15,127],⟨[0,1,2],[]⟩⟩,[(17833,.height 7),(38919,.vote 1 2),(43248,.vote 5 6)],0x10000000ff1a658010000000ff1a658010000000df3718d010000000df3718d010000000bf53cc2010000000df3718d010000000bf53cc20100000009f707f70100000009f707f70100000007f8d32c0100000005fa9e610100000007f8d32c0100000005fa9e610100000005fa9e610100000003fc699601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,13,19],⟨[0,1,2],[]⟩⟩,[(5853,.height 5),(5853,.height 6),(52396,.vote 1 2),(35897,.vote 3 4)],0x10000000732032d01000000068a8e860100000005e319df01000000053ba53801000000045c5f0401000000053ba53801000000045c5f04010000000345474301000000029dd29c0100000001f65df501000000014ee94e01000000029dd29c0100000001f65df501000000014ee94e01000000000000000,0x101c002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,5,3,13,23],⟨[0,1,2],[]⟩⟩,[(4087,.height 5),(7820,.height 6),(41013,.vote 1 2),(39260,.vote 3 4),(5953,.wait 1 2 1),(1866,.slope 5 6)],0x100000005fd0cf0010000000947c9f5a100000005fd059d0100000006ddac55f10000000416925d01000000039d5e8801000000039d57350100000002ce303381000000041df74dc100000001ff0932010000000154b0cc0100000001fef339010000000154a22601000000000000000,0x2038002,7⟩,
  ⟨⟨[0,0,1,5,3,13,31],⟨[0,1,2],[]⟩⟩,[(2268,.height 5),(7814,.height 6),(47597,.vote 1 2),(39547,.vote 3 4),(2773,.slope 5 6)],0x1000000063277410100000005a23dde010000000512047b0100000004158f930100000002f51ccd0100000004158f930100000002f51ccd0100000001d4aa07010000000240e58c0100000001b0ac2901000000012072c601000000012072c601000000000000000,0x18002,6⟩,
  ⟨⟨[0,0,1,5,3,13,45],⟨[0,1,2],[]⟩⟩,[(11244,.height 6),(38270,.vote 1 2),(29418,.vote 3 4),(12943,.vote 4 5),(475,.both 1 2),(588,.successor 2),(736,.successor 3),(5441,.wait 4 5 4),(884,.successor 5)],0x1000000092390214100000009238421a100000007cf09e181000000067a7bb5c10000000525fad1c100000003d16f53e100000003272e2f01000000027cebc20100000005a41a0ea1000000048eae07310000000250cdd00100000001fec8acc100000001548a35c1000000000000000,0x120002,5⟩,
  ⟨⟨[0,0,1,5,3,13,47],⟨[0,1,2],[]⟩⟩,[(10587,.height 6),(39818,.vote 1 2),(29445,.vote 3 4),(13664,.vote 4 5),(221,.successor 2),(441,.successor 3),(5162,.wait 4 5 4),(662,.successor 5)],0x100000008ae5b2dc10000000876ea6fc1000000076b415801000000060c88c5c100000004e52af88100000003a20fb40100000003007fd701000000025f05f30100000005fb873da10000000459bd1b610000000237e9be01000000014313f181000000000000000,0x120002,5⟩,
  ⟨⟨[0,0,1,5,3,13,63],⟨[0,1,2],[]⟩⟩,[(10152,.height 6),(52388,.vote 1 2),(37460,.vote 3 4)],0x100000007f128480100000007f128480100000006ceb4d00100000005ac4158010000000489cde00100000005ac4158010000000489cde00100000003675a68010000000489cde00100000003675a68010000000244e6f001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,15,3],⟨[0,1,2],[]⟩⟩,[(4763,.height 6),(31365,.vote 1 2),(28225,.vote 3 4),(13269,.vote 4 5),(19957,.vote 5 6),(911,.both 4 5),(1511,.nested 5 6)],0x1000000049cbd9a710000000467ee9d810000000407bf35010000000357641b8100000002ddc26a2100000002a00d9831000000022709faf100000001aff0c8e10000000129ffd8c100000000ba14b8010000000157605e71000000011f6c550100000000af8442210000000071cf70310000000055d62ef1000000003bc758e10000000037f59061000000000000000,0xc70888007c7a278001f7030182,10⟩,
  ⟨⟨[0,0,1,5,3,15,5],⟨[0,1,2],[]⟩⟩,[(9377,.height 6),(39624,.vote 1 2),(23877,.vote 3 4),(6491,.vote 4 5),(11570,.vote 5 6),(3387,.wait 4 5 4),(5673,.nested 5 6)],0x100000008606a5be1000000088d35dee100000007739fd301000000062380536100000004f7bc764100000003d2993d81000000034fccbe41000000027bd919810000000211e95c1100000000d3f1d00100000004d375b6e10000000423d89301000000033db1fb61000000027be70641000000013df0364100000000d3f5798100000000d3fc1341000000000000000,0x40c042,6⟩,
  ⟨⟨[0,0,1,5,3,15,7],⟨[0,1,2],[]⟩⟩,[(4962,.height 6),(30614,.vote 1 2),(29549,.vote 3 4),(14309,.vote 4 5),(18904,.vote 5 6),(625,.both 4 5),(1037,.nested 5 6)],0x100000004cf7d621100000004ba157e810000000447a0f501000000039e27f281000000031a3ce3e100000002e111ba51000000026c67651100000001ea37e921000000012d5f7d4100000000e0971e0100000000c5447d0100000000787789e1000000003aed9a11000000002909ad210000000026642fa1000000000000000,0x1c22100f1ca1c001e30182,9⟩,
  ⟨⟨[0,0,1,5,3,15,13,3],⟨[0,1,2],[]⟩⟩,[(7732,.height 7),(40280,.vote 1 2),(4051,.vote 3 4),(13072,.vote 5 6),(26404,.vote 6 7),(1662,.both 4 5),(2659,.nested 5 6),(4139,.both 6 7)],0x100000006f199ad4100000006e0f7019100000006082ff6f100000005f42fd9c1000000050af1a041000000051cc87ff100000004666a580100000003cf43d0a1000000032cbb33710000000224183fa10000000336f246610000000280c00ad10000000196587a6100000001965d0e4100000000df0021e100000003061914d1000000028c2f6f7100000001fe7129b100000001a0c7f8710000000159e9e1710000000132436b0100000000ff3adec1000000006617fbe100000000ff35340100000000661373410000000066171cc1000000000000000,0x3602020000000c6d40000c600031000,7⟩,
  ⟨⟨[0,0,1,5,3,15,13,5],⟨[0,1,2],[]⟩⟩,[(16446,.height 7),(38132,.vote 1 2),(4842,.vote 5 6),(9824,.vote 6 7),(5767,.wait 1 2 1),(8543,.nested 5 6),(11106,.nested 6 7),(5340,.slope 4 5)],0x100000009863054a10000000d980a196100000009491776210000000b7abdc76100000007603c5de100000007bbda58a1000000081788ce2100000006c77509e100000005f7c020410000000394a4a501000000063845bbe100000002fbcdc0a100000002fbcdc0a100000002fbe4a40100000001318ea801000000085386ad7100000004e49cf20100000006c7c3e0c10000000394892dc1000000044bd772c100000003948b028100000002fbdb7c41000000013187550100000003332c0d010000000098b5048100000001317c588100000001318ea801000000000000000,0x20408400,5⟩,
  ⟨⟨[0,0,1,5,3,15,13,7],⟨[0,1,2],[]⟩⟩,[(2173,.height 4),(7607,.height 7),(44386,.vote 1 2),(4840,.vote 3 4),(13508,.vote 5 6),(22104,.vote 6 7),(1738,.nested 5 6),(3643,.both 6 7)],0x10000000816d62b51000000081d0d5b110000000706b0724100000006e15ef50100000005bd21b98100000005ea9403f1000000051899d1e1000000044b64dc61000000039430f30100000002609ce7a100000003c644a7e100000002e031325100000001ca11831100000001ca1aaad100000000f224ade1000000033e1dbac1000000026da158f100000001c91971510000000174f6d2c10000000136d54051000000007c538be10000000136d07b41000000007c4fbb01000000007c570e01000000000000000,0x34210208000bc80004002000,6⟩,
  ⟨⟨[0,0,1,5,3,15,13,13],⟨[0,1,2],[]⟩⟩,[(10034,.height 7),(48889,.vote 1 2),(6904,.vote 3 4),(9442,.vote 5 6),(9855,.vote 6 7),(2596,.both 4 5),(5034,.nested 5 6),(6697,.nested 6 7),(550,.slope 4 5)],0x100000008578d13010000000873db5d010000000733045bc10000000797cc5081000000062fbc02c100000005aa7ba70100000004e56a6f010000000479b6d28100000003baba3481000000023cd92b810000000421e898e10000000333ebec0100000001dd62316100000001dd5909a100000000bef1d601000000049c04f88100000003936d95c1000000023ce1508100000001dd5d9d8100000000bef57f81000000025f247a0100000001b607d70100000000bef6518100000000beeefe81000000000000000,0x84604403010008002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,5,3,15,13,15],⟨[0,1,2],[]⟩⟩,[(1709,.height 4),(7368,.height 7),(51396,.vote 1 2),(4756,.vote 3 4),(13532,.vote 5 6),(17008,.vote 6 7),(1367,.nested 5 6),(2865,.both 6 7)],0x100000007bb557e7100000007c33c2d7100000006b7a38f7100000006a656be210000000598ddc1e100000005de3823c1000000050b6b4bc1000000044e7222a10000000396ba1391000000027d3114e1000000039681daa100000002b9eadd3100000001cb5c542100000001cb60e801000000010db68ba100000001e8ded93100000001254e7fc100000000f471b6810000000061c3fda100000000f474df210000000061c684810000000061ca2e01000000000000000,0x421888200e4460082005d4000002,7⟩,
  ⟨⟨[0,0,1,5,3,15,13,19],⟨[0,1,2],[]⟩⟩,[(4487,.height 6),(2493,.height 7),(38411,.vote 1 2),(35948,.vote 3 4),(11023,.vote 4 5),(5646,.vote 5 6),(1994,.nested 5 6)],0x10000000684e7fd81000000068c098d4100000005bd34f1810000000503c50501000000042dced981000000040db9a76100000003661f770100000002c9379e4100000001db8084010000000164a0630100000002c92acd01000000023a87e8810000000164973b4100000000d5f9d501000000008ea68e01000000029e68c181000000021e08fc8100000001abec5701000000008ea68e01000000008e9f3b01000000000000000,0x9000c32d084030002,7⟩,
  ⟨⟨[0,0,1,5,3,15,13,23],⟨[0,1,2],[]⟩⟩,[(4372,.height 6),(2429,.height 7),(37691,.vote 1 2),(36215,.vote 3 4),(11699,.vote 4 5),(5651,.vote 5 6),(1943,.nested 5 6)],0x1000000065a1cca4100000006610fa8e1000000059788c74100000004e2da8181000000041260c1410000000412629601000000034fce930100000002b6ecb22100000001cf4b8401000000015b78a30100000002b6e64981000000022beb1041000000015b740f2100000000d07b9501000000008afd0e010000000210233f4100000001a0f38081000000008afd0e01000000008af96481000000000000000,0x2800655a108040002,7⟩,
  ⟨⟨[0,0,1,5,3,15,13,31],⟨[0,1,2],[]⟩⟩,[(1707,.height 6),(2538,.height 7),(31898,.vote 1 2),(32132,.vote 3 4),(14673,.vote 4 5),(10499,.vote 5 6),(5794,.vote 6 7),(759,.nested 5 6)],0x100000004c0906e0100000004c34750a100000004471d1f0100000003d317954100000003543681010000000343ed314100000002ca79e241000000025674588100000001a14f0e010000000158b2300100000001c550958100000001618edd4100000000f9644ca100000000d9d69a01000000009139bc0100000000a2c7248100000000363eb801000000003649b481000000000000000,0x2024000053034c14119008aa6910002,8⟩,
  ⟨⟨[0,0,1,5,3,15,13,47],⟨[0,1,2],[]⟩⟩,[(6,.height 6),(4321,.height 7),(34017,.vote 1 2),(31093,.vote 3 4),(20994,.vote 4 5),(4818,.vote 5 6),(4745,.vote 6 7),(6,.both 4 5)],0x100000005421ae68100000005420ac02100000004c64bc6a1000000044a72f62100000003cead86e100000003ce457c810000000352a5898100000002d708d16100000001eff2bd4100000001eed7b00100000002e574b9810000000269db3c4100000001728e6ac100000000f7fc998100000000f73fe6010000000000e3cd31000000000057e40100000000005e59c1000000000000000,0x40001050400084002,7⟩,
  ⟨⟨[0,0,1,5,3,15,13,63],⟨[0,1,2],[3]⟩⟩,[(78941,.vote 1 2),(9197,.vote 6 7),(27,.wait 6 7 6),(11835,.late 3 8)],0x100000009c267164100000008c2bc9b610000000869e1b83100000007808e8811000000070cfe78f1000000088580d5410000000732e6b44100000005e05f1fe100000005e05f1fe100000004d960f49100000005e33a74e1000000054751800100000003f57d200100000003f57d200100000002a3a8c0010000000001b09b41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,15,13,63],⟨[0,1,2,3],[]⟩⟩,[(4949,.height 6),(4949,.height 7),(75805,.vote 1 2),(14296,.vote 3 4)],0x100000006158325010000000587eb960100000004fa540701000000046cbc780100000005e650a00100000004cb21820100000003aff2640100000003aff2640100000002c3f5cb0100000002c3f5cb0100000002365e3c0100000001a8c6ad0100000001a8c6ad01000000011b2f1e01000000011b2f1e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,15,13,77],⟨[0,1,2],[]⟩⟩,[(29384,.height 7),(32417,.vote 5 6),(14692,.gap 4 6),(11753,.nested 5 6),(11753,.successor 6)],0x100000014082972c100000015ac80dec10000001263d206c10000001750ca8f210000001263c9c9610000000d76cbc2c10000000bd27456c10000000bd26ed8810000000b6263fc0100000005411c25010000001471391fb10000000fc343f4410000000907de12e10000000907ebce8100000003f0da9a010000000b7e50ba210000000835a760610000000348a3db810000000348aed801000000000000000,0x1800000,5⟩,
  ⟨⟨[0,0,1,5,3,15,13,79],⟨[0,1,2],[]⟩⟩,[(28970,.height 7),(33368,.vote 5 6),(14485,.gap 4 6),(11588,.nested 5 6),(11588,.successor 6)],0x100000013bfe9f701000000155e55460100000012217ea80100000016fcc0950100000012217ea8010000000d463cbb010000000ba7d16c010000000ba7d16c010000000b394e6801000000052e24300100000014b890c0010000000f8a6c900100000008e74e328100000008e74e328100000003e29b24010000000818188b01000000033cd69e01000000033cd69e01000000000000000,0x3000000,5⟩,
  ⟨⟨[0,0,1,5,3,15,13,95],⟨[0,1,2],[]⟩⟩,[(27841,.height 7),(6167,.vote 1 2),(34175,.vote 5 6),(7954,.wait 1 2 1),(15909,.nested 5 6),(7954,.successor 6)],0x100000014e4305a4100000019c446e281000000138ec87341000000182b51464100000011c799f60100000012ab3b46c10000001155d35fc10000000f8ea4e28100000008e3d0a48100000006aadb91010000001534d314810000000ed11471410000000b1ccdf56100000006aaea37010000000471f17a010000000471e67d81000000000000000,0x240000,4⟩,
  ⟨⟨[0,0,1,5,3,15,13,111],⟨[0,1,2],[]⟩⟩,[(22210,.height 7),(8849,.vote 1 2),(45223,.vote 5 6),(847,.successor 2),(1694,.successor 3),(11012,.wait 4 5 4),(10165,.nested 5 6)],0x10000000ff189c9c1000000110f0ab6410000000e98ed92c10000000f0a24b1e10000000c9405b9a10000000a8f1a04c100000009367dcdc100000007dde36b810000000a7d28b581000000052ca75401000000115e4251810000000d94d9704100000007d33ecf8100000009921a6bc100000004f6ddcc0100000002b1375701000000000000000,0x4000000000000000,5⟩,
  ⟨⟨[0,0,1,5,3,15,13,127],⟨[0,1,2],[]⟩⟩,[(21637,.height 7),(32428,.vote 1 2),(45935,.vote 5 6)],0x1000000135850f801000000135850f80100000010ed46d90100000010ed46d9010000000e823cba0100000010ed46d9010000000e823cba010000000c17329b0100000009ac287c0100000007411e5d010000000c17329b0100000009ac287c0100000007411e5d0100000007411e5d0100000004d6143e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,5,3,15,15,3],⟨[0,1,2],[]⟩⟩,[(7121,.height 7),(44646,.vote 1 2),(4388,.vote 3 4),(12283,.vote 5 6),(22922,.vote 6 7),(1823,.both 4 5),(2917,.nested 5 6),(3900,.nested 6 7)],0x100000006ab55b9a1000000065c0380a100000005bfdf7971000000054871aeb100000004b522f8d100000004c73cbbf10000000413c3e8f10000000378fda5e100000002e4ca28f100000001e0a6e00100000002646bfa610000000172606a5100000001725bd67100000000b84e9e01000000036df3f2a100000002dea5017100000002300fcfd100000001e60243f1000000018eb0bff1000000015011cbe10000000118059df1000000007009a4010000000117f7b5d1000000006ffe83e1000000006ffada61000000000000000,0x280080000006362000090005000,7⟩,
  ⟨⟨[0,0,1,5,3,15,15,5],⟨[0,1,2],[]⟩⟩,[(14248,.height 7),(41252,.vote 1 2),(6253,.vote 5 6),(11602,.vote 6 7),(4996,.wait 1 2 1),(7401,.nested 5 6),(9622,.nested 6 7),(4626,.slope 4 5)],0x100000008950d11810000000bc36dbf4100000008601b9a010000000998cbd10100000006b8955c410000000707fdbac10000000757661941000000063439b181000000052b8b83c1000000031a2257010000000295b372610000000295b372610000000295c12e010000000108b3ac01000000071c453941000000043d4cea010000000575fd2101000000031a20824100000003b8f13f41000000031a1ead810000000295ca55c10000000108baff0100000000844ed9810000000108a8af810000000108b3ac01000000000000000,0x280804000,5⟩,
  ⟨⟨[0,0,1,5,3,15,15,7],⟨[0,1,2],[]⟩⟩,[(8196,.height 7),(46066,.vote 1 2),(5330,.vote 3 4),(12547,.vote 5 6),(17509,.vote 6 7),(2184,.both 4 5),(3495,.nested 5 6),(4672,.nested 6 7)],0x10000000764492581000000074818854100000006969ed30100000006078ab4e10000000560a70f210000000529ea35c1000000049f53b1c100000003ef7f0d810000000347887bc1000000021978c60100000002c0fef5c100000001a3cd9de100000001a3bfe24100000000c9a5180100000003700a7301000000029ee53b2100000001dd91ddc100000001928fc581000000014f6bbfc100000000862e9601000000014f70c42100000000863299810000000086279d01000000000000000,0x10030001690000000000,6⟩,
  ⟨⟨[0,0,1,5,3,15,15,13],⟨[0,1,2],[]⟩⟩,[(8327,.height 7),(50909,.vote 1 2),(5534,.vote 3 4),(12447,.vote 5 6),(14306,.vote 6 7),(1789,.both 4 5),(2862,.nested 5 6),(3826,.nested 6 7)],0x1000000079232bb71000000079679dbc100000006a032e3e1000000069874137100000005aad850910000000590cdb19100000004d5bff391000000044e4b602100000003969a32a10000000270fd8f0100000002cbf489e100000001cb43dda100000001cb4d056100000001018c9e010000000292419b7100000002256c27910000000149a586210000000112baa7a1000000006de453010000000112b15811000000006ddce021000000006de43321000000000000000,0x84622080391180100ba800002,7⟩,
  ⟨⟨[0,0,1,5,3,15,15,15],⟨[0,1,2],[]⟩⟩,[(7508,.height 7),(50117,.vote 1 2),(2922,.vote 3 4),(15249,.vote 5 6),(19528,.vote 6 7),(987,.both 4 5),(1579,.nested 5 6),(2111,.nested 6 7)],0x100000006dc271e5100000006d6f6c9f10000000603458d6100000005ff1ee3810000000546dbe8e100000005ad03c2f100000004f27287f10000000454593961000000035c28ee2100000002a646ea8100000002459c661100000001ae0ba2c100000001ae12f5c10000000134d19e01000000012f264e1100000000b5e45f6100000000979570f1000000003ca3ae8100000000978d19d1000000003c9d0261000000003ca0abe1000000000000000,0x410c430400172218050037a80040802,7⟩,
  ⟨⟨[0,0,1,5,3,15,15,19],⟨[0,1,2],[]⟩⟩,[(3834,.height 6),(2130,.height 7),(36639,.vote 1 2),(36069,.vote 3 4),(13879,.vote 4 5),(5745,.vote 5 6),(1704,.nested 5 6)],0x10000000591fdb6010000000585cd980100000004e75c120100000004308a5001000000039218ca010000000376ac868100000002e7772601000000026165dc01000000019643e8010000000130b2ee0100000001e784b0010000000130b2ee0100000000b6d1c2010000000079e12c01000000023cd5820100000001cf247401000000016da384010000000079e12c010000000079e12c01000000000000000,0x148200cab9a100300002,7⟩,
  ⟨⟨[0,0,1,5,3,15,15,23],⟨[0,1,2],[]⟩⟩,[(3680,.height 6),(2044,.height 7),(36526,.vote 1 2),(35859,.vote 3 4),(14130,.vote 4 5),(6125,.vote 5 6),(1636,.nested 5 6)],0x10000000558a0a701000000054ced0c0100000004b4dcd3010000000405656401000000036d552b01000000036d4dd80100000002c98a04010000000248dd57810000000185dcb001000000012465840100000001d3fa3f01000000012477d38100000000af701c010000000074f5680100000001bc846301000000015eeede010000000074f568010000000075040e01000000000000000,0x19020194728200600002,7⟩,
  ⟨⟨[0,0,1,5,3,15,15,31],⟨[0,1,2],[3]⟩⟩,[(64034,.vote 1 2),(24,.vote 3 4),(10074,.vote 5 6),(8245,.vote 6 7),(3916,.nested 5 6),(8811,.late 3 7),(4895,.late 3 8)],0x10000000a10ddbc0100000009098457d10000000888bbfe0100000007b60e1441000000071c9ca9010000000984d1af0100000007fcaff1010000000690909c0100000003d4545b010000000348484e0100000003a5a5ac0100000002bc3c410100000001a42427010000000118181a010000000348484e010000000118181a010000000118181a01000000000000000,0x803000,5⟩,
  ⟨⟨[0,0,1,5,3,15,15,31],⟨[0,1,2,3],[]⟩⟩,[(5262,.height 6),(2924,.height 7),(68951,.vote 1 2),(10465,.vote 3 4),(5650,.vote 5 6),(4409,.vote 6 7),(2339,.nested 5 6)],0x100000006031484410000000518e076410000000518e07641000000043f673e8100000005af6c804100000004c538724100000003ebbf3a81000000024989760100000001f5e17201000000022daff1c100000001a243802100000000faf80c0100000000a750080100000001f5cf228100000000a741620100000000a74c5e81000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,5,3,15,15,47],⟨[0,1,2],[3]⟩⟩,[(59875,.vote 1 2),(17522,.vote 3 4),(3403,.vote 4 5),(1498,.vote 5 6),(4346,.both 4 5),(2013,.successor 5),(4665,.late 3 7),(6678,.late 3 8)],0x100000009a03110610000000861a6a971000000085286de410000000686f4ce11000000063ca860f100000004f23d0a81000000042a0d7b8100000003a49928a100000004b13ccb61000000029b55670100000003a63a01c100000001905e1b41000000029b5d4b51000000010aeef601000000029b5d4b51000000010aeef601000000010af54641000000000000000,0x9000,5⟩,
  ⟨⟨[0,0,1,5,3,15,15,47],⟨[0,1,2,3],[]⟩⟩,[(2934,.height 6),(4201,.height 7),(68585,.vote 1 2),(20280,.vote 3 4),(2734,.both 4 5),(1266,.successor 5)],0x10000000592dc9d7100000004cf5a01810000000437deeb91000000039b74ab5100000003018221810000000283983e81000000022fa69ce100000002f3a6252100000001a3c89981000000022fbb770100000000fbda59c100000001a3d9f9f100000000a7f12a0100000001a3c7aa7100000000a7e2840100000000a7f06ac1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,15,15,63],⟨[0,1,2],[3]⟩⟩,[(56847,.vote 1 2),(23194,.vote 3 4),(8059,.vote 5 6),(3846,.wait 6 7 6),(8053,.late 3 8)],0x100000006c6508401000000062b953b6100000005dfea95010000000513e1c46100000004b3971b810000000585588c01000000049ef29d0100000003c2deed4100000003226688c10000000259cc73a100000001e173f401000000016916f701000000016916f70100000000f0b9fa0100000000f0b66281000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,5,3,15,15,63],⟨[0,1,2,3],[]⟩⟩,[(3938,.height 6),(3938,.height 7),(77716,.vote 1 2),(14408,.vote 3 4)],0x100000005480148010000000466abbc010000000466abbc01000000038556300100000004b1c8400100000003d072b40100000002ef1d280100000002ef1d2801000000023355de0100000001c2ab18010000000152005201000000015200520100000000e1558c0100000000e1558c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,15,15,79],⟨[0,1,2],[]⟩⟩,[(22278,.height 7),(9298,.vote 1 2),(34043,.vote 5 6),(10744,.both 4 5),(17190,.nested 5 6),(6446,.successor 6)],0x10000000ff2cf5b01000000110f9af1810000000ea8d1d1010000000fc59942410000000ea8c7b1c10000000acaddd4010000000980e04a010000000980da5001000000093bdd4e810000000458f01c010000000d0ab7748100000007a54f7c0100000007a558a3c10000000389ea10010000000671def7c10000000293ef20010000000293f67301000000000000000,0x180000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,5,3,15,15,95],⟨[0,1,2],[]⟩⟩,[(21703,.height 7),(10761,.vote 1 2),(7763,.vote 4 5),(34970,.vote 5 6),(6201,.wait 1 2 1),(12402,.nested 5 6),(6201,.successor 6)],0x1000000118ae138e1000000155d09429100000010ec0be80100000012edfcee810000001007125a410000000e8d8d74810000000d8372e5810000000c20a3990100000006ee10280100000005328c1e010000000c6aea7d8100000008a99d59c100000005328c1e01000000037708140100000003770f6701000000000000000,0x3200000,5⟩,
  ⟨⟨[0,0,1,5,3,15,15,111],⟨[0,1,2],[]⟩⟩,[(16619,.height 7),(29403,.vote 1 2),(31291,.vote 5 6),(1254,.successor 2),(2508,.successor 3),(8536,.wait 4 5 4),(8835,.nested 5 6),(1553,.successor 6)],0x10000000c1e5a6b410000000cfba99e410000000b133536010000000a93b0c061000000098280e9a100000007f1d63b4100000006e6b4004100000005db8ff08100000007cf685e0100000003c54f240100000009f5452341000000059c9ea88100000006d16a5b81000000035e155c0100000002163fba01000000000000000,0x80000000000,6⟩,
  ⟨⟨[0,0,1,5,3,15,15,127],⟨[0,1,2],[]⟩⟩,[(17116,.height 7),(43805,.vote 1 2),(222,.vote 4 5),(38856,.vote 5 6)],0x10000000f524e1b810000000f5529cc010000000d6a3346010000000d6d6043010000000b83aeef010000000d63d94c010000000b7a27f801000000099076a40100000007a6c5500100000005bd13fc0100000007b04c470100000005bd13fc0100000005bd13fc0100000003d362a801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,15,19],⟨[0,1,2],[]⟩⟩,[(9583,.height 6),(39811,.vote 1 2),(42553,.vote 3 4),(3262,.vote 4 5),(4791,.slope 5 6)],0x100000004d1d0ef0100000004d1d0ef0100000003bfa4f20100000002ad78f501000000019b4cf801000000019b45a5010000000112335001000000008920fb01000000019b4cf80100000001123350010000000224495401000000019b36ff01000000011224aa01000000000000000,0x618000,6⟩,
  ⟨⟨[0,0,1,5,3,15,23],⟨[0,1,2],[]⟩⟩,[(9708,.height 6),(45664,.vote 1 2),(39775,.vote 3 4),(4854,.slope 5 6)],0x100000004e1ddd20100000004e1ddd20100000003cc1e4e0100000002b65eca0100000001a09f4601000000022b7f08010000000115bf8401000000008adfc20100000001a09f46010000000115bf840100000001a09f46010000000115bf8401000000000000000,0x300400,6⟩,
  ⟨⟨[0,0,1,5,3,15,31],⟨[0,1,2],[]⟩⟩,[(8443,.height 6),(47244,.vote 1 2),(40089,.vote 3 4),(2,.vote 4 5),(4222,.slope 5 6)],0x1000000043ef5b801000000043ef5b801000000034d675701000000025bd8f601000000016a4a9501000000025bd8f601000000016a4a95010000000078bc3401000000016a4a950100000000f1870e0100000000f195b401000000000000000,0x641c00,7⟩,
  ⟨⟨[0,0,1,5,3,15,47],⟨[0,1,2],[]⟩⟩,[(6108,.height 6),(34489,.vote 1 2),(34398,.vote 3 4),(16723,.vote 4 5),(828,.successor 2),(1656,.successor 3),(3313,.wait 4 5 4),(2485,.successor 5)],0x10000000543bc7c6100000004920229e1000000047467a28100000003052099e100000002d5bdeec100000002064d8c01000000019ea5e701000000013705950100000002065420b100000000cf4f4a0100000000cf5a69c1000000000000000,0xb02402,6⟩,
  ⟨⟨[0,0,1,5,3,15,63],⟨[0,1,2],[]⟩⟩,[(8132,.height 6),(52115,.vote 1 2),(39753,.vote 3 4)],0x1000000065c9bd401000000065c9bd4010000000573f34801000000048b4abc0100000003a2a23001000000048b4abc0100000003a2a2300100000002b9f9a40100000002b9f9a40100000001d1511801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,5,3,19],⟨[0,1,2],[]⟩⟩,[(21939,.height 5),(6222,.vote 1 2),(33240,.vote 3 4),(8648,.both 1 2),(4642,.successor 2),(17297,.both 3 4),(8013,.successor 4)],0x10000000e01ed4fe10000000c7364e7710000000ae509f8e10000000639b13ed100000004ab4c09a10000000a603a6b4100000007c8276281000000031cda240100000004ab52d2d1000000031cdef7a1000000000000000,0xd300,5⟩,
  ⟨⟨[0,0,1,5,3,23],⟨[0,1,2],[]⟩⟩,[(23829,.height 5),(36745,.vote 3 4),(16736,.both 1 2),(15506,.both 3 4),(7183,.successor 4)],0x10000000d05ac71c10000001281c614a10000000d05ab09c10000000998c1cea10000000594b84f41000000094d38bcf1000000094d35119100000003b87de40100000003b8795d41000000000000000,0xd60,5⟩,
  ⟨⟨[0,0,1,5,3,31],⟨[0,1,2],[]⟩⟩,[(19401,.height 5),(20089,.vote 1 2),(60510,.vote 3 4)],0x10000000d026702010000000d026702010000000ad755d70100000008ac44ac01000000068133810100000008ac44ac0100000006813381010000000456225601000000000000000,0x900,4⟩,
  ⟨⟨[0,0,1,5,5,3],⟨[0,1,2],[]⟩⟩,[(2850,.height 3),(7293,.height 5),(42964,.vote 1 2),(18073,.vote 3 4),(26165,.vote 4 5),(2655,.both 4 5)],0x100000006491bd2e1000000058fb1aaf10000000526ea45e1000000034024089100000002cc321b2100000002e29b6c4100000002258a8a710000000193aa723100000001148dfc6100000002812adf9100000001e94050c100000000a316226100000000a3140c01000000000000000,0x2106,7⟩,
  ⟨⟨[0,0,1,5,5,5],⟨[0,1,2],[3]⟩⟩,[(9057,.height 3),(16302,.height 5),(29720,.vote 1 2),(11547,.vote 3 4),(8534,.vote 4 5),(17595,.both 1 2),(7245,.nested 4 5)],0x10000000b0ba1570100000013f42a6a110000000c0eb7e3e10000000cde5c00b10000000612b1b5810000000c67ed55d1000000050f9d3f0100000007cecc7d5100000002063ee6010000000cde4e45110000000612a6b90100000007cebec1b1000000020633e98100000007cecc7d5100000002063ee6010000000438cb17e1000000000000000,0x56,5⟩,
  ⟨⟨[0,0,1,5,5,7],⟨[0,1,2],[3]⟩⟩,[(909,.height 3),(34035,.vote 1 2),(11314,.vote 3 4),(11328,.vote 4 5),(10702,.wait 1 2 1),(4639,.nested 3 4),(10571,.both 4 5),(16502,.late 3 6)],0x1000000083f3865c10000000caf8a115100000008ff19a3e10000000770115b81000000047f8e6ba100000006b1127ff100000003bf91247100000003b3728d31000000017fd541e1000000047f99de41000000017fe3e7e1000000017fd20e81000000000000000,0x5422,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,5,5,13],⟨[0,1,2],[3]⟩⟩,[(8157,.height 4),(65931,.vote 1 2),(84,.vote 4 5),(11247,.both 1 2),(14581,.late 3 6)],0x100000008ee6a16610000000d73b54b2100000008b821c8010000000a5f51bc41000000065df4110100000008b5b4374100000004e37f4d01000000065a53f061000000034254de01000000048ed8fc6100000001d2bf4e0100000001d2bb1581000000000000000,0x6,5⟩,
  ⟨⟨[0,0,1,5,5,15],⟨[0,1,2],[3]⟩⟩,[(67363,.vote 1 2),(14458,.vote 4 5),(40,.both 4 5),(18139,.late 3 6)],0x10000000b12fb5f01000000094576d761000000090c1ae68100000007c6d088d1000000077e4b020100000006bad32391000000061188a38100000004fab69c61000000040bcd23010000000002750101000000000000000,0x4,5⟩,
  ⟨⟨[0,0,1,5,5,21],⟨[0,1,2],[3]⟩⟩,[(34455,.height 5),(1689,.vote 1 2),(22926,.both 1 2),(11397,.successor 2),(19689,.nested 3 4),(9844,.successor 4)],0x1000000111015a7410000001b121798510000000fc9fd254100000012561d3c21000000084052650100000018c129f6610000000dc0a650e10000000dc0a2daf1000000058040b2010000000dc0a76ed10000000580445b8100000005804196c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,5,23],⟨[0,1,2],[3]⟩⟩,[(28018,.height 5),(11389,.vote 1 2),(17573,.vote 3 4),(10116,.both 1 2),(18745,.nested 3 4),(9373,.successor 4),(4786,.late 3 6)],0x10000001254afe54100000018ef0c9c910000001254b158810000000d264fc2b100000007db27f50100000013f440d6410000000d17d96ce100000009feeb34c1000000053cbb8a01000000053cbf3381000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,5,29],⟨[0,1,2],[3]⟩⟩,[(32529,.height 5),(7773,.vote 1 2),(24308,.both 1 2),(16086,.successor 2),(12869,.nested 3 4),(6435,.successor 4)],0x10000000f7aebf121000000183ac08c610000000c906c3c6100000013712833c100000008bfb9240100000017a2f69c810000000c5820eb810000000e94d280a100000005d51c540100000005d525ac81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,5,31],⟨[0,1,2],[3]⟩⟩,[(20652,.height 5),(60691,.vote 1 2),(2892,.both 1 2),(1914,.successor 2),(1531,.nested 3 4),(765,.successor 4),(11555,.late 3 6)],0x100000011ad1d8ee100000011b641bcd10000000e298abba10000000e0e3742310000000a8aa19c010000000e972b60d10000000af831b4810000000a8ab7a3610000000707202c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,7,3,3],⟨[0,1,2],[]⟩⟩,[(8714,.height 6),(27808,.vote 1 2),(16103,.vote 3 4),(22024,.vote 4 5),(12497,.vote 5 6),(2713,.both 3 4),(4340,.nested 4 5),(5802,.nested 5 6)],0x100000007b8bdd0c10000000643407e7100000006824cfee100000004453907d100000003e7c770a1000000034131d48100000001f3e8130100000004049d6591000000034112e75100000001a085bd4100000001a0980cc100000000a6a0400100000004caecb0c100000003e7cbfee100000001f3e6b0a100000001a0a1348100000000a6a793010000000283a22e4100000001f3d545e100000000a6978aa100000000a6a630a1000000000000000,0xe64001400,6⟩,
  ⟨⟨[0,0,1,5,7,3,5],⟨[0,1,2],[]⟩⟩,[(3490,.height 3),(8911,.height 6),(30994,.vote 1 2),(18597,.vote 3 4),(16701,.vote 4 5),(6114,.vote 5 6),(6550,.gap 1 2),(2792,.nested 4 5),(5852,.both 5 6)],0x100000007ccc90f810000000aae11bb2100000007ccd06281000000070fd4588100000004ae0f458100000003e66150a1000000025701348100000003828d6aa100000003e66f286100000001f32f8a6100000001f32f8a6100000000c7a62f81000000072ba5e56100000004ae37a48100000004550eb24100000002571cb70100000001f341d9e100000000c7b4d581000000025719240100000000c7b30c0100000000c7b30c01000000000000000,0x431b40433400,7⟩,
  ⟨⟨[0,0,1,5,7,3,7],⟨[0,1,2],[]⟩⟩,[(8236,.height 6),(38265,.vote 1 2),(16281,.vote 3 4),(17586,.vote 4 5),(7230,.vote 5 6),(2436,.both 3 4),(3898,.nested 4 5),(6067,.both 5 6)],0x100000006d59e8aa100000005cebb46c100000005d85991a100000003ed3800410000000381cc73e100000002ec2503e100000001c0e1aca1000000039eb0780100000002ec3bc67100000001761cc6710000000176139eb10000000095a08ee10000000381d7562100000001c0eac7410000000176139eb10000000095a08ee100000001c0f5a9810000000095a9a9810000000095a25681000000000000000,0x1b000335000,7⟩,
  ⟨⟨[0,0,1,5,7,3,13],⟨[0,1,2],[]⟩⟩,[(4770,.height 5),(2650,.height 6),(36590,.vote 1 2),(19835,.vote 3 4),(24795,.vote 4 5),(9239,.vote 5 6),(2120,.nested 4 5)],0x1000000063828c60100000005fb816e010000000554b53c010000000452ee0601000000038dce28010000000212b8420100000001c6e7140100000002f62bcc01000000025e897001000000017b15e60100000000e3738a010000000097a25c01000000024035c40100000001c6e714010000000097a25c010000000097a25c01000000000000000,0xcc00c7202202,8⟩,
  ⟨⟨[0,0,1,5,7,3,15],⟨[0,1,2],[]⟩⟩,[(6065,.height 6),(34604,.vote 1 2),(18583,.vote 3 4),(25486,.vote 4 5),(9909,.vote 5 6),(1729,.nested 4 5),(3624,.both 5 6)],0x100000005884aab410000000530b88dc100000004c6c87b0100000003d5adc7c10000000343c41a8100000001e07b9a8100000001b181e9010000000291f96301000000020e4d8041000000015c3afc2100000000d9222981000000009aeaa7010000000173042581000000007bac9b01000000007baaef81000000000000000,0x1860070f004602,9⟩,
  ⟨⟨[0,0,1,5,7,3,23],⟨[0,1,2],[]⟩⟩,[(44,.height 5),(6251,.height 6),(45732,.vote 1 2),(26996,.vote 3 4),(12038,.vote 4 5),(8899,.vote 5 6),(41,.both 3 4)],0x1000000065064c841000000064f226af1000000059c76f7e100000004e6c25c510000000433eac4a100000002d5717be100000002cde34c01000000042f0dd941000000037c624ce100000002165aa1a1000000016ab8d7410000000165af620100000000064b93410000000002848801000000000284baa1000000000000000,0x400202438000,7⟩,
  ⟨⟨[0,0,1,5,7,3,31],⟨[0,1,2],[]⟩⟩,[(3373,.height 5),(3373,.height 6),(35189,.vote 1 2),(22246,.vote 3 4),(28213,.vote 4 5),(7606,.vote 5 6)],0x1000000060809700100000006080970010000000547084201000000048607140100000003c505e60100000002a38421010000000243038a010000000243038a0100000001e282f301000000012181c501000000012181c50100000000c1012e0100000000c1012e01000000000000000,0x2900460002,7⟩,
  ⟨⟨[0,0,1,5,7,3,35],⟨[0,1,2],[]⟩⟩,[(3290,.height 3),(38207,.height 6),(6353,.vote 4 5),(452,.successor 1),(17685,.gap 3 5),(16780,.nested 4 5),(17232,.successor 5)],0x100000020a3f5fa0100000019bbf68e0100000019a89f6201000000105b9f4001000000104eb807010000000fa098d50100000007083dd1010000001b8b2b7cc10000001518e565010000000bb87f71010000000bb87f710100000004b032fa010000001068b26b010000000bb87f710100000004b032fa0100000004b032fa01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,5,7,3,39],⟨[0,1,2],[]⟩⟩,[(3369,.height 3),(38080,.height 6),(6690,.vote 4 5),(408,.successor 1),(17560,.gap 3 5),(16743,.nested 4 5),(17151,.successor 5)],0x10000002095eab36100000019aebcef41000000199d466a210000001053a949410000001048027f810000000f97d2bd0100000007044b13010000001c115f9101000000150d07acc10000000bb1e64b210000000bb1eadf0100000004ad9126010000000bb1e64b2100000004ad8d7c8100000004ad912601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,7,3,47],⟨[0,1,2],[]⟩⟩,[(36240,.height 6),(32697,.vote 4 5),(20709,.nested 4 5),(10354,.successor 5)],0x10000001cede879c1000000197533ee410000001724b8840100000016909cddc100000014402173810000000b9258988100000008adc188010000001912999f0100000013496256410000000e770a35e100000008add02e0100000005c935740100000005c9391d81000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,5,7,3,55],⟨[0,1,2],[]⟩⟩,[(33741,.height 6),(8145,.vote 3 5),(14092,.vote 4 5),(10282,.wait 1 2 1),(22494,.gap 3 5),(11247,.successor 5)],0x1000000181906050100000018fcba0f01000000155e3f4d010000000eee862f810000000c6aff3e010000001198e8d601000000078aacee01000000137d2a900100000010c263d801000000078aacee010000000c91cae20100000005071df40100000005071df401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,7,3,63],⟨[0,1,2],[]⟩⟩,[(29671,.height 6),(9428,.vote 3 5),(60901,.vote 4 5)],0x10000001736424301000000173642430100000013e55d5e0100000013e55d5e0100000010947879010000000ed82eae0100000009f2aeaf0100000010947879010000000d4393940100000009f2aeaf0100000009f2aeaf0100000006a1c9ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,5],⟨[0,1,2],[3]⟩⟩,[(221,.height 3),(49730,.vote 1 2),(12281,.vote 3 4),(11975,.vote 4 5),(3385,.gap 1 2),(4140,.both 3 4),(6801,.nested 4 5),(11467,.late 3 6)],0x1000000068c7fe941000000074cdc8fc10000000641d9c781000000042bf099e10000000320f21701000000029b6d05e1000000010afd9c0100000003a664edc10000000320e0f38100000001907693e1000000010af6df01000000010af33581000000000000000,0x446,6⟩,
  ⟨⟨[0,0,1,5,7,7],⟨[0,1,2],[3]⟩⟩,[(39043,.vote 1 2),(24884,.vote 3 4),(24929,.vote 4 5),(979,.both 3 4),(1567,.nested 4 5),(8597,.late 3 6)],0x10000000651e92081000000051521c4d1000000056b4621a100000003a93cccd10000000360b2e361000000020a8841c1000000019242840100000000b47e95a1000000003c2ddb61000000003c22dee1000000000000000,0x120622,6⟩,
  ⟨⟨[0,0,1,5,7,13,3],⟨[0,1,2],[]⟩⟩,[(2913,.height 4),(2913,.height 5),(5085,.height 6),(53439,.vote 1 2),(4659,.vote 4 5),(30992,.vote 5 6)],0x10000000751f854010000000779f043010000000619cdc70100000006951d2901000000054010cf8100000003d1709c0100000002ec9d82010000000320e2db01000000023c0fc1010000000122f74e0100000002ee130b01000000024764250100000001f40cb20100000000fa06590100000000a6aee60100000000a6aee601000000000000000,0x2002,6⟩,
  ⟨⟨[0,0,1,5,7,13,5],⟨[0,1,2],[3]⟩⟩,[(9226,.height 4),(15152,.height 6),(34164,.vote 1 2),(16014,.vote 5 6),(16607,.wait 1 2 1),(7381,.nested 5 6),(1455,.late 3 7)],0x10000000c0787600100000015736964c10000000d0f7e72c100000011b205f9d10000000a4f98ffe1000000083faf6e41000000062fc31d810000000b824107910000000527ca3601000000020fea7c010000000d40b1aa2100000006dfbefec10000000b824685d10000000527cec9e10000000317e53841000000020fee25810000000710e739a1000000020fea7c01000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,5,7,13,7],⟨[0,1,2],[3]⟩⟩,[(44093,.vote 1 2),(17761,.vote 5 6),(15259,.wait 1 2 1),(7629,.late 3 5),(7629,.late 3 6),(7629,.late 3 7)],0x100000009f2657101000000107fd202810000000accb88e010000000d8c7b1b910000000886aca60100000006d223b801000000051d9aca010000000853184ca1000000044356530100000001b488ee0100000005af1dc4010000000443565301000000028ecd650100000001b488ee0100000001b488ee01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,13,13],⟨[0,1,2],[3]⟩⟩,[(9090,.height 4),(668,.height 5),(46790,.vote 1 2),(4392,.vote 5 6),(16495,.wait 1 2 1),(6737,.nested 5 6),(15827,.late 3 7)],0x10000000b6be75d01000000132195ddc10000000c3fc33401000000105bf8d64100000009e105cf4100000007788122a100000005d0c3f6610000000a5e665d21000000051455be010000000208224c010000000a5e55e26100000005144802610000000208174f8100000006214dc4210000000208224c01000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,5,7,13,15],⟨[0,1,2],[3]⟩⟩,[(50846,.vote 1 2),(4858,.vote 5 6),(17718,.wait 1 2 1),(8859,.late 3 5),(8859,.late 3 6),(8859,.late 3 7)],0x10000000b75280fc100000012e83603110000000c729d50c10000000f527351c100000009b99ade0100000007beb05c0100000005c3c5da0100000009aa9cb02100000004f34a450100000001faea820100000004f34a450100000001faea820100000001faea8201000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,5,7,13,23],⟨[0,1,2],[3]⟩⟩,[(58481,.vote 1 2),(9566,.vote 5 6),(10651,.wait 1 2 1),(10651,.late 3 6),(10651,.late 3 7)],0x10000000ab68c49010000000eaf334b810000000ab68c49010000000bc6296cc1000000085517c7010000000985d2080100000007245d8601000000061617a10100000003922ec301000000026174820100000003922ec3010000000261748201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,13,31],⟨[0,1,2],[3]⟩⟩,[(63529,.vote 1 2),(12157,.wait 1 2 1),(12157,.late 3 6),(12157,.late 3 7)],0x10000000bf4c4a40100000010460e49b10000000bf4c4a4010000000ce900e621000000090ec384010000000982b3b10100000006cb12a30100000006f2662701000000041371950100000002b7a10e0100000002b7a10e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,13,45],⟨[0,1,2],[3]⟩⟩,[(8386,.height 4),(42197,.vote 1 2),(16176,.wait 1 2 1),(297,.successor 3),(8087,.both 4 5),(24857,.late 3 7)],0x1000000102138f961000000164626430100000010213bdd11000000145de760c10000000de07f3d0100000008800c51b10000000697c4c461000000120ba4ed210000000bb6aa9731000000058e543601000000080d3a9e5100000003d09aa961000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,5,7,13,47],⟨[0,1,2],[3]⟩⟩,[(3306,.height 4),(30410,.vote 1 2),(1811,.vote 4 5),(17113,.wait 1 2 1),(527,.successor 3),(14334,.both 4 5),(32500,.late 3 7)],0x10000001241832cc1000000186e6095010000001241873221000000165783bf81000000102aadaa4100000009e640ab6100000007cf6dbec1000000160584c0d10000000e4da5e0f10000000743aa3801000000042da748c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,13,63],⟨[0,1,2],[3]⟩⟩,[(63325,.vote 1 2),(18265,.wait 1 2 1),(18410,.late 3 7)],0x10000000843277e0100000010d330f6a10000000a499256010000000e351d2051000000083adb7801000000083adb7801000000062c249a010000000b97094a01000000062c249a01000000041d6dbc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,15,3],⟨[0,1,2],[]⟩⟩,[(8410,.height 6),(53852,.vote 1 2),(5004,.vote 4 5),(26244,.vote 5 6),(89,.successor 3),(2434,.both 4 5),(3966,.nested 5 6)],0x10000000681b4dfc10000000656f02741000000057c6461e10000000582ea8d0100000004bb7447c1000000035bfa4a2100000002921d864100000001f8bfae1100000000fe49a80100000002916dbe41000000020b42146100000001c0974fc100000000e042262100000000958a3641000000009582e341000000000000000,0x6,7⟩,
  ⟨⟨[0,0,1,5,7,15,5],⟨[0,1,2],[3]⟩⟩,[(8036,.height 4),(8826,.height 6),(43640,.vote 1 2),(12964,.vote 5 6),(14465,.wait 1 2 1),(6429,.nested 5 6),(5639,.late 3 7)],0x10000000a7a52ce01000000120705cf910000000b603e0ec10000000edf87fec100000008fb22cbe1000000072f50de4100000005637c3181000000047d8f1c0100000001cbd2d8010000000b47e6e2a100000005fcc586c1000000097c0f76c1000000047d93afe100000002b1c1c24100000001cbd6818100000001cbd2d801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,15,7],⟨[0,1,2],[3]⟩⟩,[(41951,.vote 1 2),(11555,.vote 5 6),(10825,.wait 1 2 1),(244,.successor 3),(6644,.both 4 5),(10825,.nested 5 6),(17957,.late 3 7)],0x1000000094c8955810000000d98c37b410000000a18929d810000000b1b5e764100000007f879c7a1000000066054978100000004c843e00100000003fc43c1a1000000019818a801000000055048a58100000003fc3c23a1000000026416f381000000019812900100000001981d8c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,15,13],⟨[0,1,2],[3]⟩⟩,[(7705,.height 4),(56598,.vote 1 2),(1793,.vote 5 6),(13870,.wait 1 2 1),(6164,.nested 5 6),(13870,.late 3 7)],0x10000000957acfb610000000fc6a6f2410000000a080eca610000000d5f3a8941000000080d02688100000005fbf69e01000000049b3a5301000000044e47d68100000001b8f0dc010000000895fc0241000000044e35870100000001b8e2360100000001b8e23601000000000000000,0x2,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,3,5,15,31,63,191,0,0,0,0] [0,0,1,5,7,15,13,0,0,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated5) (Vetted.all validated6)) (Vetted.join (Vetted.all validated7) (Vetted.all validated8))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.all validated10)) (Vetted.join (Vetted.all validated11) (Vetted.all validated12)))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated13) (Vetted.all validated14)) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))) (Vetted.join (Vetted.join (Vetted.all validated17) (Vetted.all validated18)) (Vetted.join (Vetted.all validated19) (Vetted.all validated20))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.all validated22)) (Vetted.join (Vetted.all validated23) (Vetted.all validated24))) (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.all validated26)) (Vetted.join (Vetted.all validated27) (Vetted.all validated28)))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated29) (Vetted.all validated30)) (Vetted.join (Vetted.all validated31) (Vetted.all validated32))) (Vetted.join (Vetted.join (Vetted.all validated33) (Vetted.all validated34)) (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37)))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,15,31,63,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,63,255],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,3,5,15,31,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,31,127],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,3,5,15,47],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,5,15,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,63,127],false⟩ [⟨[0],[1]⟩]]],.leaf ⟨[0,0,1,3,5,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,31],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,3,7,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,33],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,35],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,37],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,1,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,3],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,7,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,5,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,37],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,55],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,5,63],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,7,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,55],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,7,63],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,7,11,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,11,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,43],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,11,63],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,7,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,7,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,15,63],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,3,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,7,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,11,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,11,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,11,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,11,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,11,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,11,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,11,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,11,27],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,11,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,15,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,15,31],false⟩ [⟨[0],[1]⟩]]],.split [.split [.leaf ⟨[0,0,1,5,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,29],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,1,31],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,5,2,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,2,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,13],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,18],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,2,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,5,3,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,3,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,7],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,5,3,13,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,3,13,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,13],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,45],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,13,63],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,5,3,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,3,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,13],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,15,63],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,5,3,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,3,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,5,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,5,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,13],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,29],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,5,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,5,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,13],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,5,7,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,7,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,13],false⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,3,5,15,31,63,191,0,0,0,0] [0,0,1,5,7,15,13,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,3,5,15,31,63,191],⟨[0],[1]⟩⟩,[(54975,.vote 6 7),(124,.gap 6 7),(44901,.late 1 9)],0x10000003223a2da010000002f7172c9210000002d1f021b010000002d1f021b01000000281a615c01000000281a615c010000002315c09d01000000281a615c010000002315c09d010000001e111fde010000001e14ac120100000019100b53010000001407de60010000000f06c9d5010000000a17724e010000000a09417e010000000007186801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,63,255],⟨[0],[1]⟩⟩,[(54125,.vote 6 7),(4421,.nested 0 1),(4421,.gap 6 7),(37032,.late 1 9)],0x100000026962feb0100000026ea77698100000023c3fd1b01000000229cdae8010000001fa07ea3010000001fa07ea3010000001b7d002b010000001ea385e5010000001b7d002b01000000175981b30100000017d7fe120100000013b47f9a010000000f1284c3010000000b6d82aa010000000d677426010000000846fcf001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,95],⟨[0],[1]⟩⟩,[(22978,.vote 5 6),(595,.successor 4),(16186,.both 5 6),(8816,.wait 5 6 5),(51425,.late 1 8)],0x10000002be664704100000028c7691861000000261e9988c10000002649284f410000002078da73410000002056cea1410000001ae23eb26100000022de0249810000001d2fc03f8100000017dd39b9c10000000ece3ec4210000000bc93e9d4100000015eab96e510000000b7e8fe601000000060a047241000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,31,127],⟨[0],[1]⟩⟩,[(48039,.vote 0 1),(32033,.vote 5 6),(2813,.successor 0),(1407,.successor 2),(15708,.late 1 8)],0x10000000f1e5339010000000f2bb694810000000d9291bf010000000d6a41ec010000000bd11a45010000000c721ef9010000000a37f29e010000000c49ddcc010000000a8874f80100000008c70c24010000000705a3500100000005443a7c0100000005443a7c010000000382d1a801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,47],⟨[0],[1]⟩⟩,[(53660,.vote 0 1),(21261,.vote 3 4),(16918,.vote 4 5),(2111,.both 4 5),(6050,.late 1 7)],0x100000005aeca84c10000000551cb6a010000000501b2fec10000000517e511b100000004665d218100000003a783f2c100000003034d4121000000027450543100000002039e3b3100000001975c8c610000000252d168f1000000015a2f0c010000000081abae61000000000000000,0x440000120000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,63,1],⟨[0],[]⟩⟩,[(51463,.height 7),(48537,.nested 6 7)],0x100000032682686410000002fb1d2b8c10000002b4c9e5a810000002b4c9e5a810000002431162ec10000002431162ec10000001d158e03010000002431162ec10000001d158e030100000015fa05d74100000015fa05d7410000000ede7dab8100000000a76d54010000002f76ba8c4100000028aee90a8100000028aee90a8100000021e71788c100000021e71788c10000001b1f46070100000021e71788c10000001b1f460701000000145774854100000014577485410000000d8fa30381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,63,2],⟨[0],[1]⟩⟩,[(49272,.nested 6 7),(50728,.late 1 8)],0x10000002e210178010000002e99e157010000002a99e04c010000002780ede981000000238e1d9a01000000238e1d9a010000001c825ae80100000020cd4626010000001c825ae801000000157698360100000015769836010000000e6ad5840100000000535020010000002d22f8c701000000294c9fcc01000000226a852a01000000226a852a010000001b886a88010000001b886a880100000014a64fe60100000014a64fe6010000000dc4354401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,3],⟨[0],[1]⟩⟩,[(48616,.nested 6 7),(51384,.late 1 8)],0x10000002eda9a7d510000002c85f231010000002b39682401000000282b046481000000241f91ee01000000241f91ee010000001d05bbb80100000021681cd2010000001d05bbb80100000015ebe5820100000015ebe582010000000ed20f4c01000000009e62e00100000028bfdca40100000021f537de0100000021f537de010000001b2a9318010000001b2a931801000000145fee5201000000145fee52010000000d95498c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,5],⟨[0],[1]⟩⟩,[(47234,.nested 6 7),(52766,.late 1 8)],0x1000000301686f4510000002c193adfc1000000295eaa73010000002c897dbd010000002551fff98100000022ae4fe6810000001e1a8236010000002551fff9810000001e1a82360100000016e304728100000016e30472810000000fab86af01000000013c8b28010000002797511d0100000020fe18ed810000001a64e0be0100000020fe18ed810000001a64e0be0100000013cba88e8100000013cba88e810000000d32705f01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,7],⟨[0],[1]⟩⟩,[(47322,.nested 6 7),(52678,.late 1 8)],0x10000002f417305810000002c012764c10000002947c13701000000297a869721000000253e7cdb8100000022998a84810000001e08e27e0100000022998a84810000001e08e27e0100000016d348208100000016d34820810000000f9dadc3010000000132790801000000210dd53f810000001a717766010000001a7177660100000013d5198c8100000013d5198c810000000d38bbb301000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,11],⟨[0],[1]⟩⟩,[(47400,.nested 6 7),(52600,.late 1 8)],0x10000002e2341a4010000002b6433830100000028abd5b00100000027be834b0100000022161eb801000000252d315e010000001df943780100000021341964010000001b53337c0100000016c555920100000016c55592010000000f9167ac0100000001298be001000000211bc7ce010000001a7c9fd80100000013dd77e20100000013dd77e2010000000d3e4fec01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,15],⟨[0],[1]⟩⟩,[(33164,.vote 6 7),(20565,.nested 6 7),(46271,.late 1 8)],0x10000002b79ec410100000028c649e8e10000002661b614810000002635956361000000212246670100000021534e48410000001cba92ff0100000020c036a4810000001b9463b78100000016fba86e4100000016fba86e41000000113cbddd8100000005bee8bc010000000b7dd8cb01000000089e629841000000089e62984100000005beec6581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,21],⟨[0],[1]⟩⟩,[(57572,.vote 3 4),(13900,.vote 6 7),(8778,.nested 6 7),(19750,.late 1 8)],0x1000000145b063781000000132b70cf410000001225f8e5810000001225f8e5810000000ff0eb93810000000ddb42c1410000000ba6356f410000000eb7023f810000000c432bee0100000009cf559c810000000951c39d81000000075b7f4b010000000273d2a8010000000621a0f38100000004e7b3f60100000003adc6f8810000000273d9fb01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,23],⟨[0],[1]⟩⟩,[(48254,.vote 0 1),(24459,.vote 6 7),(8396,.nested 6 7),(18891,.late 1 8)],0x10000001197f723010000001069933ce10000000f6f7a9d010000000f8a80b4410000000d5f0381010000000d40fcbc810000000b2482eb810000000d9b110a010000000bbaa4c20100000009621d680100000008ea0256010000000709960e010000000258875a0100000004b10eb4010000000384cb07010000000258875a01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,3,5,15,63,31],⟨[0],[1]⟩⟩,[(55821,.vote 0 1),(21187,.vote 6 7),(7075,.nested 6 7),(15918,.late 1 8)],0x10000000ec243b7c10000000dca35cec10000000cf77928010000000cff105cf10000000b336de3c10000000b2afec561000000096393db610000000b444c2081000000097ce1368100000007e81102c10000000782db964100000005ee0b628100000001fa00220100000002f710adc100000001fa0b1e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,63,47],⟨[0],[1]⟩⟩,[(52994,.vote 4 5),(6470,.vote 6 7),(5666,.gap 4 5),(17435,.late 1 7),(17435,.late 1 8)],0x10000001fad2b44010000001e3746cbc10000001c69a2c8010000001bc787c2010000001883ff460100000019261a4c01000000154076ca0100000013fc40be0100000010b8b842010000000d752fc6010000000fe9ecce010000000ad3c2500100000003e5a38201000000071cab4f0100000003e5a38201000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,63],⟨[0],[1]⟩⟩,[(82114,.vote 0 1),(4471,.vote 6 7),(6707,.late 1 7),(6707,.late 1 8)],0x10000000bfe34e6810000000b300406410000000a7e6dd4810000000a7e6dd48100000008fea6c28100000008fea6c281000000077edfb08100000008fea6c281000000077edfb08100000005ff189e8100000005ff189e81000000047f518c81000000017fc71201000000017fc71201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,63,127],⟨[0],[1]⟩⟩,[(3077,.height 0),(66746,.vote 0 1),(18723,.vote 4 5),(11454,.late 1 8)],0x10000000b85506a010000000b85517ec10000000a3d9cd0010000000a3d9cd00100000008f5e9360100000008f5e9360100000007ae359c0100000007ae359c010000000666820201000000051ece6801000000051ece680100000003d71ace01000000028f673401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,21],⟨[0],[1]⟩⟩,[(49163,.vote 0 1),(21530,.vote 3 4),(290,.successor 1),(2822,.successor 2),(7887,.both 3 4),(5065,.successor 4),(13242,.late 1 6)],0x100000009237837610000000795422fa1000000074f91b49100000008399a6d210000000665aed42100000003a7cda23100000002bde095610000000617a098410000000491b516f100000001d3e4460100000002bdd42c3100000001d3dfcc61000000000000000,0x12000,4⟩,
  ⟨⟨[0,0,1,3,5,23],⟨[0],[1]⟩⟩,[(47479,.vote 0 1),(21591,.vote 3 4),(2979,.successor 2),(8324,.both 3 4),(5346,.successor 4),(14282,.late 1 6)],0x100000009d9c090810000000853c25cc100000007fd6a48c100000008da0a928100000006fdb5a78100000003feb97c4100000002ff07948100000006da99a4e100000004fe4ab02100000001ff52700100000001ff4fb681000000000000000,0x9000,4⟩,
  ⟨⟨[0,0,1,3,5,31],⟨[0],[1]⟩⟩,[(2261,.height 0),(59943,.vote 0 1),(29381,.vote 3 4),(8415,.late 1 6)],0x10000000695491b0100000006954fb46100000005a487ce0100000005a487ce0100000004b3c6810100000003c305340100000002d243e70100000003c305340100000002d243e70100000001e1829a01000000000000000,0x2000000,5⟩,
  ⟨⟨[0,0,1,3,7,1,1],⟨[0],[]⟩⟩,[(18417,.height 6),(35255,.vote 4 5),(18846,.vote 5 6),(209,.successor 2),(5692,.both 3 4),(9274,.nested 4 5),(12307,.nested 5 6)],0x100000010cdaec6410000000f7f43ccc10000000e1ca897410000000e271490810000000b9bb98c410000000a3e0f28810000000831aa5f8100000006d417d1010000000418d63281000000093911ad410000000782d80ca100000007d029f4a100000006254bb601000000048d59f381000000036a085b21000000036a1182e1000000015d9df4010000000aa867fc4100000008a630c74100000008b09cc08100000006d410b64100000005766652810000000418d08381000000036a0cef01000000015d9a4a8100000005e0cbf781000000048d61e7c10000000497cde101000000036a0efc01000000020c649841000000015d9bee81000000015da34181000000000000000,0x1ed00000000,7⟩,
  ⟨⟨[0,0,1,3,7,1,2],⟨[0],[]⟩⟩,[(12668,.height 6),(14845,.vote 0 1),(1810,.vote 3 4),(28664,.vote 4 5),(15985,.vote 5 6),(6750,.nested 0 1),(137,.successor 2),(3719,.both 3 4),(6060,.nested 4 5),(9364,.both 5 6)],0x1000000093a36c8010000000c82868421000000096c60c7d100000007e365f91100000007e36b0c7100000006b155bab1000000055aa30de10000000476331c1100000002ad50d9810000000485f2ea9100000004e8873f8100000003df6d60410000000451aa97e100000002f983ee01000000023b1a66d1000000023b1a66d100000000e4704881000000087e8d3de100000005da9fa5d100000004c3e20eb10000000391ccbcf100000002ad523461000000023b1a66d100000000e4704881000000031fa0e1110000000288c959710000000156b407b100000000e471a36100000000e471a361000000000000000,0x1e7580100020000,7⟩,
  ⟨⟨[0,0,1,3,7,1,3],⟨[0],[]⟩⟩,[(11319,.height 6),(6238,.vote 0 1),(16046,.vote 3 4),(32632,.vote 4 5),(16539,.vote 5 6),(122,.successor 2),(3323,.both 3 4),(5414,.nested 4 5),(8367,.both 5 6)],0x10000000a926a54e10000000a1acc2581000000092b597c5100000009524be1e100000007f933044100000005fae37ab100000004c8b97cc100000003fc9c324100000002645e7521000000056380512100000004628418c100000004ef858e7100000003fc81510100000002a84e485100000001fe3e391100000001fe4760d100000000cc1a9a610000000594e1c5a100000004c8c89ac10000000330865e61000000026469ada100000001fe59b05100000000cc29406100000002ca51645100000002644cd9a100000001321f3d7100000000cc172ce100000000cc1e7fe1000000000000000,0x1f3c3e00000000000000,9⟩,
  ⟨⟨[0,0,1,3,7,1,5],⟨[0],[]⟩⟩,[(11071,.height 6),(15175,.vote 3 4),(38728,.vote 4 5),(21016,.vote 5 6),(2752,.both 3 4),(4403,.nested 4 5),(6854,.both 5 6)],0x10000000a73001ae10000000a173068a1000000090e2350c1000000099c4fe841000000082ed2e341000000062d43cc8100000005258cf9410000000449f57f1100000002c552874100000005bdfbc9e100000004b8c0f50100000004ab30052100000003cb89b6f100000002d81f12310000000224f19ed10000000224f632b1000000010e1fe3c100000004dcc0676100000003f653544100000001fb2d4e0100000001a6a5c5b100000000a912bfc1000000028cfec84100000001fb1b150100000000a907ce8100000000a90b7801000000000000000,0x1f03c3e00001000800000000,9⟩,
  ⟨⟨[0,0,1,3,7,1,7],⟨[0],[]⟩⟩,[(8268,.height 6),(25928,.vote 0 1),(14136,.vote 3 4),(27669,.vote 4 5),(11550,.vote 5 6),(2446,.both 3 4),(3913,.nested 4 5),(6090,.both 5 6)],0x10000000787df92e1000000073648e1210000000677ac576100000006dc68ff0100000005de28f3010000000442b2dae1000000038549178100000002ef2283e100000001c2a8d2c1000000044dc7aa010000000388abafa100000003a2483b4100000002ef1f706100000001e9e0b56100000001778e332100000001779beec100000000963d2841000000038534520100000001c2919ec10000000177899f4100000000962e824100000001c2a8cb410000000096349a4100000000963f96c1000000000000000,0x1f1e1e004000020000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,3,7,1,11],⟨[0],[]⟩⟩,[(7172,.height 6),(41482,.vote 0 1),(7695,.vote 3 4),(28245,.vote 4 5),(8770,.vote 5 6),(2143,.nested 4 5),(4492,.both 5 6)],0x10000000760b57c01000000070a20df810000000655b5b4810000000682835d01000000059c8bf00100000004c006b0c100000003d09d16010000000222203f4100000001f1c9e0810000000354a00f8100000002bb4f67410000000307fc4f41000000026eaba701000000021b6057810000000196e7170100000000ef78e5c100000000ac3e2b8100000002652d188100000001cbe2938100000000994d898100000000e5eb40c10000000099478081000000000000000,0x3dd9c001a600001d1800000000000,7⟩,
  ⟨⟨[0,0,1,3,7,1,15],⟨[0],[]⟩⟩,[(6175,.height 6),(46519,.vote 0 1),(7288,.vote 3 4),(26411,.vote 4 5),(7892,.vote 5 6),(1846,.nested 4 5),(3868,.both 5 6)],0x10000000658af7cc1000000061fcc8c41000000058477e281000000059ad04f4100000004d4cedf010000000406ab2c010000000348cbfe8100000001d61ec94100000001ac8498810000000320479141000000029c41f5c1000000029c41f5c100000002183c5a4100000001da470461000000015e63aba100000000ce252dc10000000094467781000000018bf898010000000083f7a9810000000084094501000000000000000,0x1ee9c0003b4e000001da70000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,1,23],⟨[0],[]⟩⟩,[(8477,.height 6),(8854,.vote 0 1),(11306,.vote 3 4),(45525,.vote 4 5),(20152,.vote 5 6),(103,.successor 2),(2791,.both 3 4),(2791,.both 5 6)],0x10000000847fcd6a100000008365b17410000000752830aa10000000790a8425100000006a6f1bb0100000005501587e100000004a490d6e100000004f755cde1000000034da0b22100000003a095e3110000000300d476c1000000033ef9ae7100000002aafb86d100000001a9d7b36100000001540b6211000000027baae6f1000000015117f96100000001ac99de7100000000ab70bf6100000000ab70bf61000000000000000,0xe0e5c10000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,7,1,31],⟨[0],[]⟩⟩,[(3150,.height 5),(3150,.height 6),(33096,.vote 0 1),(14630,.vote 3 4),(34815,.vote 4 5),(11158,.vote 5 6)],0x10000000656333401000000065633340100000005a1f4a00100000005a1f4a00100000004edb60c010000000439777801000000038538e4010000000276db0601000000021cbbbc010000000276db0601000000021cbbbc01000000021cbbbc0100000001c29c720100000001687d2801000000010e5dde01000000010e5dde0100000000b43e940100000000b43e9401000000000000000,0xe3960080000600000000000,7⟩,
  ⟨⟨[0,0,1,3,7,1,33],⟨[0],[]⟩⟩,[(29512,.height 6),(9031,.wait 3 4 3),(45129,.nested 4 5),(16328,.successor 5)],0x10000001dad4571f1000000178d84a001000000176f5831e1000000173edf63a100000010f4d3f00100000011c1960b410000000c61af358100000003ffcb6c4100000001a1e18a0100000025b26dc0010000001e0fa584f10000001ddf2cb6b100000016304648110000001740aa7241000000107be8a181000000067187ce5100000002f26500010000001b9156c9f10000001567c10ee100000015374840a10000000f019452010000000fe2adf2410000000a971ea18100000002353ad841000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,1,35],⟨[0],[]⟩⟩,[(29116,.height 6),(9090,.wait 3 4 3),(45105,.nested 4 5),(16689,.successor 5)],0x10000001d9597b32100000017619af3810000001759138b01000000172849ab8100000010df930b8100000011a2b736410000000c45accc8100000003ec920c81000000018b97f9010000002527127b810000001d9b0b36610000001d6a4156e100000015d20799e100000016ccbcb64100000010202f2f8100000006400060e100000002c7142201000000156958ce010000000f03df42810000000fdb0a61410000000a9206eb810000000238ec2b81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,1,37],⟨[0],[]⟩⟩,[(28799,.height 6),(8819,.wait 3 4 3),(45245,.nested 4 5),(17137,.successor 5)],0x10000001d7f9eecb1000000172fa1e401000000173d43ad61000000170dee2a2100000010bfbd8a0100000011b1d266410000000c48474d8100000003c4b143410000000175311c0100000024968ae1010000001d1a4da0b10000001ceaf81d710000001562e57c5100000016859561410000000fe228478100000005f4153391000000029b4e14010000001535e3e1210000000efb784a010000000aab8c1f810000000227f61541000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,1,39],⟨[0],[]⟩⟩,[(28560,.height 6),(8868,.wait 3 4 3),(45224,.nested 4 5),(17348,.successor 5)],0x10000001d71676c410000001715b54e0100000017303233810000001700995c8100000010b37dee01000000119d7cb6010000000c364c080100000003ba1563010000000167eaac010000002443e25e010000001cd577c5410000001ca5deee41000000152b8e1fc1000000163ec072010000000faa5a640100000005d7bad4c100000002818e48010000000efd4c32010000000aa73dd401000000022b072f01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,1,43],⟨[0],[]⟩⟩,[(27121,.height 6),(11227,.wait 3 4 3),(44062,.nested 4 5),(17591,.successor 5)],0x10000001d306a2a3100000016da9a2d8100000017233b62a100000016e6f9396100000010cab9e78100000010215b7a810000000b283015010000000419b6f1410000000135d94a0100000022ff930e310000001bf45536a10000001bb8130d61000000149dc4ab810000001406fefc810000000e0fc4870100000005f0a3954100000002214f9c010000000eb3b7f68100000009cd254f01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,1,47],⟨[0],[]⟩⟩,[(26908,.height 6),(11069,.wait 3 4 3),(44144,.nested 4 5),(17880,.successor 5)],0x10000001d21e2675100000016ba26738100000017114e03e100000016d5e4f32100000010b6764b8100000010287edf010000000b280b76010000000400c6dac1000000012724a401000000229c3e4f510000001b9bcbabe10000001b60629b21000000145115b38100000013d58b13010000000de5396a0100000005bba9c2c1000000020496180100000009dc0d3a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,1,55],⟨[0],[]⟩⟩,[(25972,.height 6),(8561,.wait 3 4 3),(45413,.nested 4 5),(20055,.successor 5)],0x10000001cd07a3e9100000015d6c5360100000016894700a1000000165b53fce10000001008a3fe01000000112a9c24410000000bb5e1468100000003075df8c100000000cc6b8b010000001ff4ff6f71000000191613dc8100000018e820d8c100000011fdb884e100000012cea2ff410000000cc22fcc810000000444fbddb1000000015292ce010000000217d049c1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,1,63],⟨[0],[]⟩⟩,[(26035,.height 6),(10029,.wait 3 4 3),(44682,.nested 4 5),(19254,.successor 5)],0x10000001ce0cff75100000016215d998100000016b9dd4c6100000016840937a1000000104fa187810000001075e68b810000000b45836801000000037b29fdc100000000e4bd210100000020e1eab9510000001a0a54546100000019cb3c71d100000012e63107b10000001265161f810000000c840f420100000004b9b5d7c10000000184030e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,7,2],⟨[0],[1]⟩⟩,[(53478,.vote 0 1),(923,.vote 3 4),(8561,.vote 4 5),(8473,.nested 0 1),(196,.successor 2),(5320,.both 3 4),(8669,.nested 4 5),(14380,.late 1 6)],0x1000000073b7b98410000000b79c52181000000083025cb4100000005e629162100000006898fd2e1000000051b3931c100000003d45fa2810000000330f76ec10000000146c93a01000000070204d681000000045bca1d41000000035898c1e100000001ea4220c10000000146cd2e810000000146c98501000000000000000,0x840,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,3,7,3],⟨[0],[1]⟩⟩,[(57247,.vote 0 1),(1692,.vote 3 4),(8208,.vote 4 5),(7516,.nested 0 1),(173,.successor 2),(4719,.both 3 4),(7689,.nested 4 5),(12755,.late 1 6)],0x1000000068833704100000009d8d3ec81000000075c3f9091000000056110abb100000005f200bed1000000048779a8710000000365a45de100000002d4afa6710000000121e0fc0100000003f67bee51000000031d4e48d100000001b2c732710000000121e265e10000000121debc61000000000000000,0x1440,4⟩,
  ⟨⟨[0,0,1,3,7,5,1],⟨[0],[]⟩⟩,[(10945,.height 6),(15861,.vote 3 4),(23625,.vote 4 5),(39709,.vote 5 6),(2081,.both 3 4),(3330,.nested 4 5),(4451,.nested 5 6)],0x10000000aeacd4a210000000aab213da1000000099633f4b10000000a3563918100000008cd59166100000006db803a9100000005da4201a100000004e0877a210000000366feda81000000044fa609c100000003afe9bb9100000002704ec1c10000000270459a01000000017396f40100000003a8da8621000000030e0caab100000003ad3c478100000002fefd466100000001c6efe491000000017f7d25a1000000013f8e1821000000007fd0f28100000001ede0f6c1000000017f8a6ee1000000007fdb40a1000000007fd3eda1000000000000000,0x311820000000000000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,2],⟨[0],[1]⟩⟩,[(12602,.vote 0 1),(15497,.vote 3 4),(16928,.vote 4 5),(16023,.vote 5 6),(6879,.nested 0 1),(3786,.both 3 4),(6057,.nested 4 5),(9428,.both 5 6),(12800,.late 1 7)],0x1000000091ecdefc10000000bf758cac1000000095600082100000009159a95c100000009159cb9410000000642010b610000000573655a41000000048adf86b100000002b9bd3381000000041675c191000000048abd3651000000024564e551000000024572a0f100000000e8994881000000076c5a6041000000053f4e41e100000005733797410000000313e88da100000002b99980c1000000024560517100000000e88aa28100000002b997afc100000000e8843bc100000000e88f3841000000000000000,0xd200000000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,3],⟨[0],[1]⟩⟩,[(10239,.vote 0 1),(15701,.vote 3 4),(18525,.vote 4 5),(17735,.vote 5 6),(4462,.both 3 4),(7139,.nested 4 5),(11113,.both 5 6),(15086,.late 1 7)],0x10000000c8fa968710000000ba7c51d310000000b00ccbc210000000c84d3f3210000000ab4eaf1a10000000760116cc1000000066c8eda61000000055a74eac100000003364825e100000006a1371901000000055a5effd100000002ad2e1cd100000002ad32b0b10000000112132aa1000000062f767c51000000066c9e472100000003a0ce57910000000336555a8100000002ad450031000000011221d0a1000000033638d541000000011211b94100000001121562c1000000000000000,0xd200000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,5],⟨[0],[1]⟩⟩,[(15843,.vote 3 4),(21379,.vote 4 5),(14210,.vote 5 6),(6108,.both 3 4),(9773,.nested 4 5),(13065,.nested 5 6),(19622,.late 1 7)],0x1000000103ec787810000000f1129cf410000000e1a3bd44100000011633ac9010000000ea82d9401000000099dc3f2c100000008cb52340100000007540ec6c10000000465a7b981000000090c5177410000000753fec5e100000003a9fff44100000003a9fb6061000000017731ce010000000acadaaa0100000008cb665c010000000465bcca0100000003aa1243c10000000177441d8100000005a96c42c100000004659a03810000000177348f01000000017730e581000000000000000,0x31008000,5⟩,
  ⟨⟨[0,0,1,3,7,5,7],⟨[0],[1]⟩⟩,[(32706,.vote 0 1),(14504,.vote 3 4),(15159,.vote 4 5),(8755,.vote 5 6),(3409,.both 3 4),(5454,.nested 4 5),(8489,.both 5 6),(11525,.late 1 7)],0x10000000963103da100000008b1e8b0c100000008207fc971000000099058cf21000000082df0f341000000057eb235d100000004e8605bc1000000041704da610000000274369fe10000000510afe8710000000416f6efe1000000020b7ef291000000020b881a5100000000d16c6ca100000004e83f40c100000002741b15e1000000020b75cad100000000d15dc6a1000000027425ece100000000d15f88a100000000d166dba1000000000000000,0xd20000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,11],⟨[0],[1]⟩⟩,[(57620,.vote 0 1),(7838,.vote 3 4),(14787,.vote 4 5),(4294,.vote 5 6),(185,.successor 3),(2400,.nested 4 5),(5030,.both 5 6),(7846,.late 1 7)],0x1000000077427738100000006ee91e901000000068bfd8a41000000070001a6610000000609147a8100000004d01285c100000004060e36c10000000258eebba100000002030c4541000000034fd3bce100000002aeb90fe100000001ad3430b1000000010191c7e100000000abb3a3c100000002771dc8a10000000202f34b8100000000aba4fdc100000000aba95001000000000000000,0x19024190000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,15],⟨[0],[1]⟩⟩,[(53925,.vote 0 1),(8288,.vote 3 4),(17493,.vote 4 5),(7419,.vote 5 6),(1892,.nested 4 5),(3966,.both 5 6),(7017,.late 1 7)],0x100000006d8a26001000000066cc611a1000000060fe05501000000066fb4d6e10000000591136c81000000047e5c3f0100000003d3d097c1000000024424de210000000205dfba4100000002fb7a72610000000260867a6100000001983b76f1000000010e35976100000000bf426ac1000000019609578100000000875ae4c10000000087538e01000000000000000,0x640240034c00000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,23],⟨[0],[1]⟩⟩,[(52481,.vote 0 1),(18888,.vote 3 4),(9337,.vote 4 5),(3859,.both 3 4),(1929,.successor 4),(3859,.both 5 6),(9647,.late 1 7)],0x100000007566aeb1100000006c2216871000000064a879881000000074fe3abb1000000067b30c42100000004124b49a100000003b41df581000000042ab22ef100000002509be131000000039bb71031000000033d89bc11000000016382145100000002509be13100000000ed0b26e100000002509be13100000000ed0b26e100000000ed0b26e1000000000000000,0x200c2000000000,5⟩,
  ⟨⟨[0,0,1,3,7,5,31],⟨[0],[1]⟩⟩,[(45701,.vote 0 1),(16641,.vote 3 4),(21263,.vote 4 5),(8314,.vote 5 6),(2175,.wait 5 6 5),(5907,.late 1 7)],0x1000000062f10006100000005d4439c4100000005860fd761000000059d68d7e100000004ee926ec100000004340f85610000000390e59c81000000029dfec641000000023338ca410000000280a3e8010000000215ddec01000000014051f401000000014051f40100000000d58bf801000000008820da41000000000000000,0x5200000450800000000,6⟩,
  ⟨⟨[0,0,1,3,7,5,37],⟨[0],[1]⟩⟩,[(7803,.gap 3 5),(20488,.nested 4 5),(14145,.successor 5),(17808,.late 1 4),(39756,.late 1 7)],0x100000027cc7712010000002457a15b81000000215d8bbe0100000028120a59810000001f7be34c81000000147fb516010000001314c20c010000001314d805010000000896270d0100000021a189716100000019c28b20010000000e4f9c85810000000e4faed50100000005b979220100000014090e54810000000e4f9c858100000005b96a7c0100000005b9792201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,5,39],⟨[0],[1]⟩⟩,[(8120,.gap 3 5),(20418,.nested 4 5),(14269,.successor 5),(17402,.late 1 4),(39791,.late 1 7)],0x10000002790ba1a010000002421984ba1000000212c6c0f0100000027eeb6c5410000001f6020f9c10000001463cff9010000001303fa64810000001303ef6801000000088e922201000000223a572e0100000019abc162810000000e42fcb5c10000000e42f38e0100000005b4616c010000000e42fcb5c100000005b468bf0100000005b4616c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,3,7,5,47],⟨[0],[1]⟩⟩,[(29632,.nested 4 5),(14816,.successor 5),(1848,.late 1 5),(53704,.late 1 7)],0x10000002df18d0801000000295db9f001000000267e4750010000002b75f2300100000022c4c1c00100000020b2d1b0010000001cf94c2001000000116260e0010000000d09c8a80100000025aa7c90010000001cf94c200100000015baf918010000000d09c8a80100000008b130700100000008b1307001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,5,55],⟨[0],[1]⟩⟩,[(5298,.vote 3 5),(31567,.gap 3 5),(63135,.late 1 7)],0x10000002c1977c281000000284effd5e1000000250b29358100000028924cd2810000002183fe458100000016ee8c1b810000001367612b810000001c394187010000000e1ca46d010000002f09fd060100000024748adc01000000152aeba7010000001a759d69010000000e1c9d1a01000000070e473a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,5,63],⟨[0],[1]⟩⟩,[(44725,.vote 4 5),(5327,.nested 0 1),(5327,.gap 3 5),(44620,.late 1 7)],0x100000024cc31560100000024eaa2c101000000211ee62501000000203a49f9810000001c6e838f810000001af17f4701000000168d50c00100000013f25a90010000000dc4f3b20100000019d38d5f81000000156f5ed8810000000ef5c3ec01000000102694260100000009f92d4801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,7,1],⟨[0],[]⟩⟩,[(7817,.height 6),(39207,.vote 0 1),(13453,.vote 3 4),(12322,.vote 4 5),(15668,.vote 5 6),(2434,.both 3 4),(3894,.nested 4 5),(5205,.nested 5 6)],0x10000000732d26fc100000006e85d2841000000063310aca100000006b5865f4100000005d6bd0841000000041f13f7e10000000380cf7b4100000002eb61a1f100000001c064d18100000002eb6baab10000000175ad9a510000000175b6c211000000009575b801000000044785d7c100000003927ef0a10000000414f4a3410000000380e628410000000213f7f3e100000001c06e53410000000175bb55f1000000009579618100000001c07a03c100000000957b9041000000009582e341000000000000000,0x32400000100000,5⟩,
  ⟨⟨[0,0,1,3,7,7,2],⟨[0],[1]⟩⟩,[(19043,.vote 0 1),(11927,.vote 4 5),(15690,.vote 5 6),(11307,.nested 0 1),(5287,.both 3 4),(8458,.nested 4 5),(11307,.nested 5 6),(16982,.late 1 7)],0x10000000ac83e8f5100000010c3cea7a10000000c747cffd1000000098384ad510000000ac841c67100000008f43f4471000000079c6401610000000657ba085100000003ce38a28100000005b53da3a1000000032bc02071000000032bdb97b10000000144b9e2010000000b0e8a2ea100000007619577d10000000657b72f710000000483b4ad7100000003ce365b61000000032be953510000000144c4de81000000032bcb03310000000144ac9e610000000144c29761000000000000000,0xa000,4⟩,
  ⟨⟨[0,0,1,3,7,7,3],⟨[0],[1]⟩⟩,[(17017,.vote 3 4),(11772,.vote 4 5),(16872,.vote 5 6),(6062,.nested 0 1),(6072,.both 3 4),(9715,.nested 4 5),(12986,.nested 5 6),(19504,.late 1 7)],0x10000000fe177484100000011c21f43410000000f77f95d410000000ea8cd2c410000000e9190b1010000000a48a49b4100000008bdb90f810000000748ccc501000000045edc39010000000748d7768100000003a4690ee100000003a46da2c10000000174f6840100000008e9a40b4100000008bdb6a101000000052f45cd41000000045ed5838100000003a4647b010000000174ef3101000000045ee90e010000000174f721810000000174facb01000000000000000,0x140000,5⟩,
  ⟨⟨[0,0,1,3,7,7,5],⟨[0],[1]⟩⟩,[(12162,.vote 0 1),(16040,.vote 3 4),(19732,.vote 4 5),(14972,.vote 5 6),(4665,.both 3 4),(7464,.nested 4 5),(9978,.nested 5 6),(14986,.late 1 7)],0x10000000c683356210000000b81d88c610000000ac541e7710000000cdcc7bbc10000000b31aa56e1000000075821ccd100000006b7691aa10000000598d3c981000000035bb573010000000598c6255100000002cc6431c100000002cc6431c1000000011e8f600100000007d3428bc100000006b76cd6e1000000035bbafaa100000002cc6d5981000000011e96b301000000035ba8bde1000000011e8d94a1000000011e8d94a1000000000000000,0xd2000000,5⟩,
  ⟨⟨[0,0,1,3,7,7,7],⟨[0],[1]⟩⟩,[(10044,.vote 0 1),(16400,.vote 3 4),(17798,.vote 4 5),(10492,.vote 5 6),(9595,.nested 0 1),(4486,.both 3 4),(7178,.nested 4 5),(9595,.nested 5 6),(14411,.late 1 7)],0x100000009c949f2010000000dbf1745610000000a5b7355e100000009b02388410000000ac3b426c1000000070fface2100000006756d29c10000000561d4b051000000033ab4f6810000000561e15c1100000002b0f33bf100000002b0ea1431000000011392e001000000067568a6c1000000033ab489c100000002b0e5805100000001138f3681000000033abb03410000000113961cc100000001138ec9c1000000000000000,0x34800000,5⟩,
  ⟨⟨[0,0,1,3,7,7,11],⟨[0],[1]⟩⟩,[(57607,.vote 0 1),(5093,.vote 3 4),(7293,.vote 4 5),(3175,.vote 5 6),(6402,.nested 0 1),(244,.successor 3),(3171,.nested 4 5),(6647,.both 5 6),(10366,.late 1 7)],0x1000000077cae29f10000000a2d6180c100000007e138750100000006b965a0a1000000072ac9bc9100000006578ba9410000000550e771610000000319c7fc1100000002a8724a210000000385ae000100000002370147d1000000015429b2b100000000e2cbe161000000034207545100000002a883cd4100000000e2da876100000000e2cebe81000000000000000,0x1208800,5⟩,
  ⟨⟨[0,0,1,3,7,7,15],⟨[0],[1]⟩⟩,[(57329,.vote 0 1),(7190,.vote 3 4),(9614,.vote 4 5),(5364,.vote 5 6),(2508,.nested 0 1),(215,.successor 3),(2794,.nested 4 5),(5855,.both 5 6),(9132,.late 1 7)],0x100000007dc20cfe10000000889637c110000000763418791000000072c8271d100000006dd328e810000000581676c0100000004aee52ce100000002bb5214910000000257716f21000000031f5631b100000001f3984931000000012bbb063100000000c7d55c6100000002576517c100000000c7c6b66100000000c7d7ab01000000000000000,0x3028000,5⟩,
  ⟨⟨[0,0,1,3,7,7,23],⟨[0],[1]⟩⟩,[(51217,.vote 0 1),(17664,.vote 3 4),(7955,.nested 0 1),(5177,.both 3 4),(2398,.successor 4),(3479,.late 1 6),(10033,.late 1 7),(2078,.slope 5 6)],0x1000000072b3565110000000a5baf9a91000000077ab3ce610000000635d6103100000006d4d2e2d1000000045fc43fc100000003c0cb4c1100000005024c07f100000002864e1a010000000458e1e0e100000001dceedda1000000031af8bf41000000013df95e01000000031af8bf41000000013df95e01000000013e00d4a1000000000000000,0x614000000,5⟩,
  ⟨⟨[0,0,1,3,7,7,31],⟨[0],[1]⟩⟩,[(65164,.vote 0 1),(24088,.vote 3 4),(4509,.vote 5 6),(20,.wait 5 6 5),(6220,.late 1 7)],0x1000000058dc65081000000052e33198100000004dbda860100000004dbc466410000000429dd7fc100000003bf306201000000030d497b81000000030d497b81000000027e874e410000000376eac801000000021426780100000002142678010000000162c450010000000001407301000000000000000,0x15230000000000,6⟩,
  ⟨⟨[0,0,1,3,7,7,39],⟨[0],[1]⟩⟩,[(14809,.gap 3 5),(18931,.nested 4 5),(16870,.successor 5),(8855,.late 1 4),(40534,.late 1 7)],0x100000022a68f09810000001faf626da10000001d2187328100000020324f6ee10000001d1756dc21000000121777848100000011a18741c100000011a18cc00100000007ef18f00100000017cd4551c10000000d3924fc210000000d39299001000000054a10a0010000000d3924fc21000000054a0cf681000000054a10a001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,7,47],⟨[0],[1]⟩⟩,[(6850,.vote 4 5),(28662,.nested 4 5),(14331,.successor 5),(50158,.late 1 7)],0x100000028d738dd8100000025d43a3241000000233c30b381000000233c30b38100000020082d9b010000001f3b2bea810000001c0728d20100000010041324010000000c030e5b010000001ab180388100000014052114c10000000c030e5b010000000802099201000000080210e501000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,3,7,7,55],⟨[0],[1]⟩⟩,[(17750,.vote 3 4),(27417,.gap 3 5),(54833,.late 1 7)],0x1000000264cdab9810000002301ffa821000000202c11d681000000233c79f1810000001d1bb10e8100000013ea80108100000010da1f488100000018831c39010000000c418a730100000023a118000100000012625aa90100000016fafa7b010000000c4191c6010000000620d03601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,7,63],⟨[0],[1]⟩⟩,[(50767,.vote 4 5),(4745,.nested 0 1),(4745,.gap 3 5),(39743,.late 1 7)],0x100000020c685a20100000020e1aba9e10000001d8020ba010000001cb47e99810000001952f3028100000017ff8f7701000000141642750100000011c439b4010000000c43a8710100000013179d3f810000000d532b47010000000e62ae1d0100000008e21cda01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,1],⟨[0],[]⟩⟩,[(10142,.height 6),(50079,.vote 0 1),(4577,.vote 4 5),(21354,.vote 5 6),(3564,.nested 0 1),(141,.successor 2),(141,.successor 3),(3847,.both 4 5),(6154,.nested 5 6)],0x100000007dca88b6100000009807124e1000000079371de61000000069a3633a100000006281f14d100000006ab195ad10000000539666eb10000000390ac713100000002ac8afc6100000002f8adee41000000023a8abcb100000000e431f80100000003d9c7af610000000402a9fe61000000031e86ac61000000031e8889910000000390b219a100000002ac8b1e2100000001562f853100000000e4270c610000000156507ab100000000e43d0561000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,2],⟨[0],[1]⟩⟩,[(14936,.vote 4 5),(26225,.vote 5 6),(13382,.nested 0 1),(315,.successor 2),(315,.successor 3),(8560,.both 4 5),(13696,.nested 5 6),(22571,.late 1 7)],0x10000000f049f890100000016146d89e100000010dc8533010000000ce4ccc9010000000de2bfb9010000000ee097b5010000000be6d8620100000007ef4d610100000005f3725801000000069cbd680100000004f584d38100000001fbd4e2010000000d272f90e100000008ed31ab0100000006f156a20100000007ef2e9e0100000005f359bc0100000002f9b92c0100000001fbc8940100000002f9b92c0100000001fbc89401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,11,3],⟨[0],[1]⟩⟩,[(15225,.vote 4 5),(21839,.vote 5 6),(8992,.nested 0 1),(373,.successor 2),(373,.successor 3),(10159,.both 4 5),(16254,.nested 5 6),(26786,.late 1 7)],0x100000013bf3ebf21000000175e9e2821000000140271816100000010d75f3a61000000107a822e1100000011a7e3efa10000000e1fef9521000000096a8f6ab1000000070ff2c36100000007d8d8844100000005e2a9edf1000000025aa558010000000a97dc2161000000083d3f7a11000000096aa13ba1000000070fff8d210000000387f20eb1000000025aa813610000000387fd0b31000000025aaf6661000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,11,5],⟨[0],[1]⟩⟩,[(59216,.vote 0 1),(5511,.vote 4 5),(14303,.vote 5 6),(4163,.nested 0 1),(153,.successor 3),(4163,.both 5 6),(4316,.late 1 5),(8174,.late 1 7)],0x1000000085b4c0fc100000009eca48fd10000000821e7c011000000073573555100000006b9f0d2e1000000072ae9576100000005bf767c4100000003dbfe63a100000002e50068a1000000034ef64ba100000002697a981100000000f70504e100000003605f277100000003605f277100000002e4e365c1000000017271d77100000000f6f65ee100000000f6f6a801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,7],⟨[0],[1]⟩⟩,[(59820,.vote 0 1),(4677,.vote 4 5),(9728,.vote 5 6),(10310,.nested 0 1),(5155,.late 1 5),(5155,.late 1 6),(5155,.late 1 7)],0x1000000086572ca010000000d796d02a100000009cb41e901000000073e7a180100000007d1f671010000000857c5d001000000068b928881000000049be2c8010000000374ea16010000000408666f0100000002e16dbd010000000126f8b2010000000408666f010000000374ea160100000001ba750b010000000126f8b2010000000126f8b201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,11],⟨[0],[1]⟩⟩,[(40717,.vote 0 1),(9225,.vote 2 3),(4155,.vote 5 6),(10228,.nested 0 1),(457,.both 2 3),(6678,.both 4 5),(10685,.nested 5 6),(17854,.late 1 7)],0x10000000a85439d810000000f491bb5210000000b8319670100000008cefa98e10000000935805e1100000009826e060100000007e84444010000000580e7b69100000004b3da55910000000557582e910000000401859031000000019a36a60100000005575a01710000000401871541000000019a37dd4100000002674abc81000000019a3433c1000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,3,7,11,15],⟨[0],[1]⟩⟩,[(64623,.vote 0 1),(2951,.vote 4 5),(3829,.vote 5 6),(11439,.nested 0 1),(5720,.late 1 5),(5720,.late 1 6),(5720,.late 1 7)],0x1000000091119a9010000000e91a1a4b10000000a7c454f3100000007c9bdf301000000086d55d501000000089c708c4100000006e325f781000000051d34400100000003d5e7300100000004798db801000000033240a80100000001474d100100000003b0e54f8100000001474d100100000001474d1001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,23],⟨[0],[1]⟩⟩,[(72817,.vote 0 1),(7417,.vote 5 6),(6589,.nested 0 1),(6589,.late 1 6),(6589,.late 1 7)],0x1000000075d20c60100000009e2df51c1000000075d20c60100000006a09d7f0100000006a09d7f0100000005e41a3801000000052796f10100000005e41a3801000000046b13aa0100000002f20d1c01000000023589d5010000000179068e01000000023589d5010000000179068e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,31],⟨[0],[1]⟩⟩,[(78530,.vote 0 1),(7157,.nested 0 1),(7157,.late 1 6),(7157,.late 1 7)],0x100000007ffa256010000000abd0b5bc100000007ffa256010000000709eb04010000000709eb040100000006661b7801000000055516e401000000059958090100000003ffd12b0100000003330dbc0100000002664a4d01000000019986de01000000019986de01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,11,43],⟨[0],[1]⟩⟩,[(28126,.vote 4 5),(859,.successor 2),(859,.successor 3),(23385,.both 4 5),(46770,.late 1 7)],0x100000022b20515210000001fd6d0a3e10000001d9cc8a0a10000001d09539aa100000018318dbff10000001ae73fa1e1000000157bfee9e10000000d5b00a1510000000aa5661ca100000018005b0f5100000013d75fc7410000000a74336c010000000820e6eb51000000056b4c66a1000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,3,7,11,47],⟨[0],[1]⟩⟩,[(29698,.vote 4 5),(841,.successor 3),(22873,.both 4 5),(46587,.late 1 7)],0x100000022981015210000001fd7fd57810000001d874a34a10000001d572adea1000000186a7661f10000001ac8ab90e100000015abdddae10000000d7069d7510000000ab1dd89a10000001b7394a7f100000013e069a5410000000a69bac201000000057d0028a1000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,3,7,11,63],⟨[0],[1]⟩⟩,[(11708,.vote 0 1),(52649,.vote 4 5),(3802,.nested 0 1),(31842,.late 1 7)],0x10000001b681d7d010000001b9e8ac04100000018e90c6a01000000180f7f0e01000000155a0aa401000000155a0aa40100000011cb08de010000000e3c0718010000000aad0552010000000e3c0718010000000aad055201000000071e038c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,3,7,15,1],⟨[0],[]⟩⟩,[(9797,.height 6),(51164,.vote 0 1),(6428,.vote 4 5),(22947,.vote 5 6),(133,.successor 3),(3625,.both 4 5),(5906,.nested 5 6)],0x100000008920772a1000000083f7217210000000755330ca1000000074d96cea100000006167acb7100000006675f90c10000000537e2ffe1000000037a8c7fd1000000029bee4ba1000000022ca4afc100000000dea5120100000004a820a1a100000003da9ec4a100000003d30286a1000000030b390c71000000035c1dd1c1000000029bf3c9e1000000014defd2d100000000dea427a100000000deab7aa1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,15,2],⟨[0],[1]⟩⟩,[(13015,.vote 0 1),(27741,.vote 5 6),(13793,.nested 0 1),(311,.successor 3),(8465,.both 4 5),(13793,.nested 5 6),(22881,.late 1 7)],0x10000000de15e8961000000153d5a6c210000000fda1fc5410000000bd95989610000000cdd5084f10000000cecc8e2110000000a27ff74f1000000082004d2110000000618069d210000000513fd708100000002080500010000000d1d466c2100000008be0e454100000006c54184f100000006d4b9e2110000000513f2f4f1000000030bf852110000000207fc9d210000000207f8f3a1000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,3,7,15,3],⟨[0],[1]⟩⟩,[(379,.vote 0 1),(29112,.vote 5 6),(16416,.nested 0 1),(370,.successor 3),(10075,.both 4 5),(16416,.nested 5 6),(27231,.late 1 7)],0x10000001084c8aa21000000185c445c6100000012dd98c2010000000e19f1d0210000000f4f60fe110000000f61d01bd10000000c164506b100000009ab5f28f100000007408c0fe1000000060b228351000000026ad6da010000000a67a8c701000000080edc701100000008214b8dd1000000060b2be5b100000003a04607f1000000026ade5be1000000026ade5be1000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,3,7,15,5],⟨[0],[1]⟩⟩,[(45345,.vote 0 1),(9029,.vote 4 5),(17263,.vote 5 6),(4314,.nested 0 1),(165,.successor 3),(4479,.both 4 5),(7298,.nested 5 6),(12106,.late 1 7)],0x100000008e024aca10000000a7770fba100000008a7549b61000000080f7054610000000785df5611000000078145a6410000000672ac8d21000000044c7becb1000000033954c36100000002afcdfff100000001131db00100000003c2f9946100000003c2f76e110000000339537d21000000019cb1b4b10000000113196361000000011320b661000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,15,7],⟨[0],[1]⟩⟩,[(51326,.vote 0 1),(12834,.vote 5 6),(8344,.nested 0 1),(188,.successor 3),(5121,.both 4 5),(8344,.nested 5 6),(13842,.late 1 7)],0x10000000859ba83210000000c0e7008410000000907c10701000000072b0f3b6100000007c8500531000000075a5452710000000624e7561100000004ea5158d100000003afc271a1000000031273ab01000000013a991c01000000041884b131000000031268901100000001d7d292d1000000013a9039a1000000013a9039a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,15,11],⟨[0],[1]⟩⟩,[(49448,.vote 0 1),(4780,.vote 4 5),(6475,.vote 5 6),(9147,.nested 0 1),(5717,.both 4 5),(9147,.nested 5 6),(15285,.late 1 7)],0x10000000934e691e10000000d667058010000000a0dd67561000000080271336100000008648d68710000000987c9609100000007a9194d7100000004e1e4c651000000041d98f0a1000000036dfd9da1000000015f381c01000000054c91d881000000041d7dd361000000015f28b8a1000000015f2c6221000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,15,15],⟨[0],[1]⟩⟩,[(60900,.vote 0 1),(3067,.vote 4 5),(2384,.vote 5 6),(7833,.nested 0 1),(4895,.both 4 5),(7833,.nested 5 6),(13088,.late 1 7)],0x100000007b209d1910000000b4960cc91000000086bd8f51100000006aba3bf1100000006ffb0b541000000075cf5c7c100000006331f4ee100000003fe33b4e100000003561e28d100000002efb7dd71000000012cb18a01000000037369d6d1000000012cc0a9e1000000012cae5a61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,15,23],⟨[0],[1]⟩⟩,[(81028,.vote 0 1),(5849,.vote 5 6),(1129,.nested 0 1),(5997,.late 1 6),(5997,.late 1 7)],0x1000000086b1cfc01000000084edeeec1000000075f54bd01000000071ebaa70100000006082e0f0100000006082e0f0100000004b1076101000000055c9ab8010000000405740a010000000202ba0501000000015726ae010000000202ba0501000000015726ae01000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,3,7,15,31],⟨[0],[1]⟩⟩,[(78648,.vote 0 1),(2065,.vote 5 6),(6429,.nested 0 1),(6429,.late 1 6),(6429,.late 1 7)],0x100000007a9f9a0010000000a5d59c0c100000007e7496d0100000006776a9f0100000006776a9f0100000006752f5501000000050550870100000005602a958100000003f04bc7810000000227ce3501000000016fdece01000000016fdece01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,7,15,47],⟨[0],[1]⟩⟩,[(38941,.vote 0 1),(4671,.vote 4 5),(8309,.nested 0 1),(4630,.successor 3),(12939,.both 4 5),(8309,.successor 5),(22200,.late 1 7)],0x10000000eb1e3746100000012437d63610000000f4fbed4e10000000c6b5eb2e10000000c6b577ed10000000bb075d1c10000000addeb22a10000000635b302f100000004a84668e100000007c30d9ad1000000031ad97201000000031acb09e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,15,63],⟨[0],[1]⟩⟩,[(4146,.height 0),(80419,.vote 0 1),(15435,.late 1 7)],0x10000000c133137010000000c132c01e10000000a5997e6010000000a5997e601000000089ffe9501000000089ffe950100000006e665440100000006e6654401000000052ccbf301000000052ccbf301000000037332a201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,7,23],⟨[0],[1]⟩⟩,[(52439,.vote 0 1),(13974,.vote 3 4),(2388,.nested 0 1),(3005,.successor 2),(8397,.both 3 4),(5392,.successor 4),(14406,.late 1 6)],0x10000000966f5d421000000091104dfe1000000080f20aeb1000000070d203141000000070d2a256100000004078c05910000000305a18121000000050979d3610000000203c904010000000203cba521000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,3,7,31],⟨[0],[1]⟩⟩,[(2733,.height 0),(68176,.vote 0 1),(18919,.vote 3 4),(10173,.late 1 6)],0x100000007f55cf10100000007f55fc52100000006d24faa0100000006d24faa0100000005af426301000000048c351c01000000036927d501000000036927d50100000002461a8e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,11,1],⟨[0],[]⟩⟩,[(22154,.height 5),(21662,.vote 2 3),(34332,.vote 4 5),(301,.successor 1),(8196,.both 2 3),(13355,.nested 4 5)],0x1000000109dacce4100000010957611010000000ea63bf4c10000000ab7465d4100000008bfcf91410000000c0a0c524100000007aa308e8100000004eaaa20a100000001f77b9a0100000008bfbe664100000007c40b59c100000004d0d38f4100000003d51a9041000000071f57514100000003bb395a8100000001f772e681000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,3,11,2],⟨[0],[1]⟩⟩,[(63805,.vote 0 1),(10826,.vote 2 3),(164,.both 2 3),(11726,.nested 4 5),(13479,.late 1 6)],0x10000000a08d4d0c10000000a8e2968610000000988888b010000000704ddf44100000005dc233701000000042d8ba481000000040f52e5010000000078748b0100000000644eb60100000008fcee90610000000829750e0100000004e15e7001000000035adb4e010000000346b57901000000000a12ea81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,11,3],⟨[0],[1]⟩⟩,[(17671,.vote 2 3),(12650,.vote 4 5),(13948,.both 2 3),(6461,.successor 3),(17148,.nested 4 5),(32121,.late 1 6)],0x10000001582d3904100000016e119424100000016a60401210000000e1a2fd8c10000000d6316268100000010bbe4d7e10000000a0a57d001000000085deae5610000000358c30e010000000bb6b9d68100000005052e8381000000085dfd34e10000000358d1b4010000000358c5a981000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,3,11,5],⟨[0],[1]⟩⟩,[(57191,.vote 0 1),(9888,.vote 2 3),(19262,.vote 4 5),(6829,.late 1 5),(6829,.late 1 6)],0x10000000aa00d9e4100000009dd5e3a4100000009288d140100000007a1cae601000000061b08b8010000000557a7a1010000000494468a01000000024a2345010000000186c22e01000000030d845c01000000024a2345010000000186c22e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,11,7],⟨[0],[1]⟩⟩,[(38005,.vote 0 1),(18518,.vote 2 3),(17837,.vote 4 5),(8547,.nested 0 1),(8547,.late 1 5),(8547,.late 1 6)],0x1000000098d50fa010000000ebc03b8410000000b76612c0100000007a440c80100000007a440c80100000006afb8af0100000005bb30960100000002dd984b0100000001e910320100000002dd984b0100000001e9103201000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,3,11,11],⟨[0],[1]⟩⟩,[(35460,.vote 2 3),(7966,.vote 4 5),(18858,.gap 2 3),(18858,.late 1 5),(18858,.late 1 6)],0x100000016692e43010000001640f7b581000000144da625010000000dfb0dcb010000000bdf85ad01000000144da625010000000bdf85ad010000000a89a896010000000437103c010000000a89a896010000000437103c010000000437103c01000000000000000,0x1200,5⟩,
  ⟨⟨[0,0,1,3,11,15],⟨[0],[1]⟩⟩,[(68751,.vote 0 1),(4267,.vote 2 3),(16730,.vote 4 5),(62,.late 1 5),(10191,.late 1 6)],0x100000008b88370010000000857cda92100000007d0109a0100000006dc7f160100000005b727df0100000005b561c5010000000491d0a801000000036ab357010000000247223a0100000000038c3401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,11,27],⟨[0],[1]⟩⟩,[(1887,.height 2),(26373,.vote 2 3),(22579,.wait 2 3 2),(49162,.late 1 6)],0x10000001fc8f1c4410000001f54a4b6e10000001cd0660f4100000013e6b59b0100000010ee29e6010000001d0f03ace1000000107b9bba010000001529c50a110000000afd127c0100000005f124bf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,11,31],⟨[0],[1]⟩⟩,[(9709,.height 0),(54149,.vote 2 3),(36142,.late 1 6)],0x10000001c463766010000001c463830c1000000183c2f7c01000000143227920100000010281fa80100000010281fa8010000000c1e17be010000000c1e17be0100000008140fd401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,15,1],⟨[0],[]⟩⟩,[(8781,.height 5),(77859,.vote 0 1),(5557,.vote 4 5),(7803,.nested 4 5)],0x1000000063726984100000005c78727c100000005041ce90100000005041ce90100000003d11339c100000003d11339c1000000029e098a810000000037f62c01000000057348fe41000000045c3a6501000000045c3a650100000003452bcbc100000003452bcbc1000000022e1d3281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,15,2],⟨[0],[1]⟩⟩,[(73711,.vote 0 1),(1464,.vote 4 5),(8575,.nested 0 1),(7502,.nested 4 5),(8749,.late 1 6)],0x100000002bb34950100000008160c862100000005073b400100000002b13fc10100000003d743168100000003d743168100000002a74aed0100000000475a9a01000000071c4f6b2100000004312b72010000000324e095810000000324e09581000000021895b901000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,15,3],⟨[0],[1]⟩⟩,[(70979,.vote 0 1),(10092,.nested 0 1),(8700,.nested 4 5),(10228,.late 1 6)],0x1000000032cb3c20100000008fddc258100000005e2d7f4010000000324eb9201000000047ffdab01000000047ffdab01000000031d23620100000000576ed00100000004dc8b840100000003a568a30100000003a568a301000000026e45c201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,15,5],⟨[0],[1]⟩⟩,[(63494,.vote 0 1),(19258,.vote 4 5),(5307,.nested 4 5),(11941,.late 1 6)],0x10000000873b1078100000007a929ca81000000070b13d4610000000769f9590100000005ee6171c100000005a276a1410000000472c98a81000000017b99bc0100000002f72c25010000000239611bc1000000017b961281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,15,7],⟨[0],[1]⟩⟩,[(58882,.vote 0 1),(13215,.vote 4 5),(6565,.nested 0 1),(6565,.nested 4 5),(14772,.late 1 6)],0x100000008aec27d410000000b4fb1e3a100000008b69079a1000000075663eb8100000007565e6d4100000006f874adc10000000580c8318100000001d59bba0100000002c0591c4100000001d590bd81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,15,11],⟨[0],[1]⟩⟩,[(9906,.vote 0 1),(35992,.vote 2 3),(13618,.vote 4 5),(9526,.nested 0 1),(9526,.nested 4 5),(21432,.late 1 6)],0x10000000d0a48d48100000012ac5cf4810000000ee74634810000000a610488810000000a1cece4810000000aa532258100000007fbe2dd0100000002a9444c0100000003fe07678100000002a95a4501000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,3,15,15],⟨[0],[1]⟩⟩,[(69721,.vote 0 1),(5505,.vote 4 5),(8258,.nested 0 1),(8258,.late 1 5),(8258,.late 1 6)],0x100000008ebdd30810000000c63ee3001000000093a9e5281000000076217868100000007621786810000000762178681000000058990ba8100000001d886cc0100000001d886cc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,15,31],⟨[0],[1]⟩⟩,[(4058,.height 0),(80835,.vote 0 1),(15107,.late 1 6)],0x10000000a2149d6010000000a214643e1000000087112dd01000000087112dd0100000006c0dbe40100000006c0dbe4010000000510a4eb0100000003606df201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,1,1],⟨[0],[]⟩⟩,[(20686,.height 5),(15535,.vote 1 2),(19740,.vote 3 4),(11866,.vote 4 5),(7095,.both 1 2),(3287,.successor 2),(8722,.nested 3 4),(13070,.nested 4 5)],0x100000013938202210000000d405b79b10000000cc45885610000000e78269e710000000a36a907010000000882f42df1000000051b582d01000000095cde482100000005ac9dd17100000007a90edd91000000044171184100000004418315b100000001b3ca80010000000bea72c22100000006cf13c5610000000882e1de71000000051b498701000000044179edf100000001b3c32d0100000005f547a4a1000000028dabd4e1000000044179edf100000001b3c32d0100000001b3d19161000000000000000,0x348,5⟩,
  ⟨⟨[0,0,1,5,1,2],⟨[0],[]⟩⟩,[(9111,.height 4),(5062,.height 5),(28540,.vote 1 2),(34215,.vote 3 4),(19023,.vote 4 5),(4049,.nested 3 4)],0x10000000be137a2c100000009f4d7a981000000087c4f7341000000075aae8d8100000006c9db5b8100000003f5c65e010000000364f32c0100000005174bcc8100000003c56bd3c100000003c56f7d4100000002d4123e6100000001b27996010000000121a66401000000056e3e198100000004868915410000000364e82f810000000121a6640100000001b2691b4100000001219b6781000000000000000,0x1d40700e000,7⟩,
  ⟨⟨[0,0,1,5,1,3],⟨[0],[]⟩⟩,[(9493,.height 4),(5274,.height 5),(29104,.vote 1 2),(34157,.vote 3 4),(17752,.vote 4 5),(4219,.nested 3 4)],0x10000000c60a95e410000000a5fa4f88100000008d75573c100000007a98f6c810000000712ab7e8100000004203b82010000000389579401000000054df8618100000003ede8d14100000003edea09c100000002f26f122100000001c4abca01000000012dc7dc0100000004b719f1c1000000038953ea81000000012dc7dc0100000001c4a64bc1000000012dc43281000000000000000,0x640603800,7⟩,
  ⟨⟨[0,0,1,5,1,5],⟨[0],[]⟩⟩,[(220,.height 4),(9425,.height 5),(26313,.vote 1 2),(30005,.vote 3 4),(33826,.vote 4 5),(114,.both 1 2),(98,.nested 3 4)],0x1000000099fbc1e41000000088539e3a100000007757b92c10000000682e3de010000000666e1390100000004529823c1000000043d9628010000000557b49f4100000003346f2fc1000000023ad47c91000000022952640100000002294ed881000000021b4d86010000000022f7a4510000000014f8a70100000000117ab6910000000006fb1c01000000001183de510000000007026f01000000000700a941000000000000000,0x20000,5⟩,
  ⟨⟨[0,0,1,5,1,7],⟨[0],[]⟩⟩,[(10627,.height 4),(5904,.height 5),(30983,.vote 1 2),(33560,.vote 3 4),(14202,.vote 4 5),(4723,.nested 3 4)],0x10000000ddb2cc8410000000b9cdfe88100000009e5b351c10000000893e0c68100000007eaf69681000000049e67500100000003f57d2001000000074205fde1000000049e60e761000000046613c1c1000000034c8e5c2100000001fabe90010000000151d4600100000003f57976810000000151d460010000000151d0b681000000000000000,0xd030e020,7⟩,
  ⟨⟨[0,0,1,5,1,13],⟨[0],[]⟩⟩,[(4887,.height 4),(6996,.height 5),(19234,.vote 1 2),(44459,.vote 3 4),(17763,.vote 4 5),(4552,.both 1 2),(2109,.successor 2)],0x10000000ac61fd301000000080b099081000000077f34f90100000008fadbc9c1000000066789ae0100000006a3d89ec1000000043843da01000000049aecec01000000026ba4fc0100000003f489588100000001dfcb26010000000351e86441000000019050780100000002bb0f72c10000000117a2ea0100000001179ca501000000000000000,0x10218080180,7⟩,
  ⟨⟨[0,0,1,5,1,15],⟨[0],[]⟩⟩,[(457,.height 4),(8874,.height 5),(23875,.vote 1 2),(40145,.vote 3 4),(26649,.vote 4 5)],0x10000000948823b01000000083d8bf201000000073295a9010000000725827e0100000006279f6001000000050f95ec010000000411b2ce0100000005f352b40100000003f78c780100000003f78c780100000002f9a95a0100000002f9a95a0100000001fbc63c01000000001a265601000000000000000,0x400c0000,6⟩,
  ⟨⟨[0,0,1,5,1,17],⟨[0],[]⟩⟩,[(25149,.height 5),(24563,.wait 1 2 1),(37425,.nested 3 4),(12862,.successor 4)],0x100000016ff55bb01000000097a380f810000000be51f64410000001647188af10000000c1770dc8100000007a3f05a41000000018110a9010000001c95480c9100000010e26497c10000001b716748f10000000ff2faeb810000000af083531100000002bf115a01000000152a711c010000000a31c2c1410000001493bbe7f10000000a74d83781000000060157b541000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,1,19],⟨[0],[]⟩⟩,[(23618,.height 5),(23088,.wait 1 2 1),(38191,.nested 3 4),(15103,.successor 4)],0x10000001750d6cd410000000965ad45810000000c17c6ebc100000015a441bea10000000bdbe7298100000006d54ba5010000000111f165010000001b9c0238810000000f9a6ca1c10000001926e774a10000000e7a18fc81000000087fdfbf0100000001e73b72010000000ad85804c10000000aaba21881000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,1,21],⟨[0],[]⟩⟩,[(25041,.height 5),(24459,.wait 1 2 1),(37479,.nested 3 4),(13020,.successor 4)],0x10000001705f8df810000000978c286810000000be8af41c1000000163b9adbb10000000c133c338100000007955c9641000000017939d3010000001dd99b502100000010f51f83c10000001b480b1db10000000fd866b8810000000ad559cc9100000002afd8de0100000014906cf2b10000000a78b4fc8100000005fad55f41000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,1,23],⟨[0],[]⟩⟩,[(23713,.height 5),(23180,.wait 1 2 1),(38143,.nested 3 4),(14964,.successor 4)],0x100000017546bf4c10000000966ef89810000000c14a141c100000015ae6e0be10000000bdf9f4f8100000006e234c4010000000118dddb010000001bdc4f1bc10000000fb17bf3c1000000194b48bde10000000e91718c810000000899b76a0100000001f49f2e010000000aa8333081000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,1,29],⟨[0],[]⟩⟩,[(26278,.height 5),(25757,.wait 1 2 1),(36861,.nested 3 4),(11104,.successor 4)],0x100000016a226b5810000000977285e810000000bad97154100000016bb61c7510000000c3a426f810000000839d3e4c100000001cff188010000001e9f14103100000010797494410000001badd895e10000000f62e627810000000c1c6b65710000000364436401000000064c1286c1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,5,1,31],⟨[0],[]⟩⟩,[(24337,.height 5),(23839,.wait 1 2 1),(37831,.nested 3 4),(13993,.successor 4)],0x1000000172476348100000009656407810000000bf612fdc100000015eeb7d3710000000bf2ef28810000000735144e4100000001447f4a010000001baf2086a10000000f268638c1000000191f2b0e710000000e09b77481000000094bdc9a41000000024fe37001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,2,1],⟨[0],[]⟩⟩,[(2046,.height 3),(5815,.height 5),(11568,.vote 0 1),(32776,.vote 1 2),(24519,.vote 3 4),(21237,.vote 4 5),(127,.both 1 2),(59,.successor 2),(1852,.both 4 5)],0x100000006c9f2e7a100000005d738d83100000004fbe7d56100000004c30fefc10000000414e1678100000002f509c3e10000000246de588100000002a94537510000000206d5a54100000001b35038e100000000ea8dbb8100000002aa751be100000001c6f7c521000000018e1fdf81000000015538350100000000aaa76f210000000071c2e18100000000aa9091610000000071b27201000000000000000,0xc07188710820000,8⟩,
  ⟨⟨[0,0,1,5,2,2],⟨[0],[1]⟩⟩,[(2192,.height 0),(52163,.vote 0 1),(21671,.vote 1 2),(2071,.vote 3 4),(5586,.vote 4 5),(3231,.wait 3 4 4),(4928,.nested 4 5),(8159,.late 1 6)],0x100000006023b1e2100000005c0026b6100000005097f5a61000000045ea2202100000003f559bed1000000028bc58621000000022ab2f24100000002e38adec1000000026843ac0100000001ce32c10100000000b8e11a0100000003801094b100000002dedc0c61000000022726fdd100000000b8f0be410000000171c56f61000000011551a70100000000b8e11a01000000000000000,0x23024000,5⟩,
  ⟨⟨[0,0,1,5,2,3],⟨[0],[1]⟩⟩,[(41487,.vote 0 1),(27356,.vote 1 2),(9765,.vote 3 4),(7135,.vote 4 5),(2630,.wait 3 4 4),(4670,.both 4 5),(6957,.late 1 6)],0x100000005f6cbefc100000004cbdffc210000000468b6c1c100000003b2acafc10000000386f952c100000002249781c100000001c37e74c1000000020d9254e100000001f5a75a2100000001783df671000000009680fac10000000259f3542100000001c376628100000000967c7f4100000000e1bc160100000000967d6401000000000000000,0x1ac00400,5⟩,
  ⟨⟨[0,0,1,5,2,5],⟨[0],[1]⟩⟩,[(25408,.vote 0 1),(27707,.vote 1 2),(17952,.vote 3 4),(8555,.vote 4 5),(279,.successor 0),(660,.wait 1 2 1),(3433,.both 3 4),(6395,.both 4 5),(9611,.late 1 6)],0x100000007e8088b4100000006677ac86100000005ce82784100000005c415747100000004f1444941000000034b7f14f10000000278a7524100000002b2a20141000000028312bc61000000020f3d98a100000000d2ea9de100000002e1e04be10000000278846fa1000000013c348a4100000000d2d2168100000000d2e042a1000000000000000,0xc03000,6⟩,
  ⟨⟨[0,0,1,5,2,7],⟨[0],[1]⟩⟩,[(30902,.vote 0 1),(34209,.vote 1 2),(14575,.vote 3 4),(5642,.vote 4 5),(2591,.both 3 4),(4827,.both 4 5),(7254,.late 1 6)],0x1000000062994e88100000004fa237161000000048a81248100000003f320895100000003baf7428100000002492724f100000001dd7e2a01000000022df14471000000020de140b1000000018de9a7d1000000009f2ccbe100000001dd70dee1000000009f249241000000009f27ba61000000000000000,0x31060000,6⟩,
  ⟨⟨[0,0,1,5,2,13],⟨[0],[1]⟩⟩,[(1797,.height 0),(33877,.vote 0 1),(34763,.vote 1 2),(16947,.vote 3 4),(5928,.vote 4 5),(3344,.late 1 5),(3344,.late 1 6)],0x100000005fac30001000000053b703201000000047c124001000000047c12400100000003bcb9e00100000002fd618001000000023e09200100000001de628201000000017eb0c001000000011f04900100000000bf586001000000011f04900100000000bf586001000000000000000,0x4080400,5⟩,
  ⟨⟨[0,0,1,5,2,15],⟨[0],[1]⟩⟩,[(32059,.vote 0 1),(35944,.vote 1 2),(16746,.vote 3 4),(5512,.vote 4 5),(1237,.nested 0 1),(2748,.wait 4 5 4),(5755,.late 1 6)],0x1000000050ab76d8100000004b43c7561000000040831c981000000035d21eb81000000035c2b0001000000025a9c478100000002041d6d0100000001ae2b836100000001581fb401000000010217c70100000000ac0fda0100000000abfdb901000000000000000,0x8080400,5⟩,
  ⟨⟨[0,0,1,5,2,18],⟨[0],[1]⟩⟩,[(9160,.height 0),(8281,.height 3),(34624,.vote 3 4),(620,.successor 1),(13218,.wait 3 4 4),(34097,.late 1 6)],0x1000000196f572fc10000001bd66f022100000017083b5dc100000014a1286dc1000000123a0db8010000000b04cae9c1000000089db26c810000001609a4094100000013a280ab010000000f88892a01000000079f0bc601000000099c6382a1000000073546230100000004ce2ec201000000000000000,0x30200000,6⟩,
  ⟨⟨[0,0,1,5,2,19],⟨[0],[1]⟩⟩,[(26202,.vote 3 4),(737,.successor 1),(737,.successor 2),(20045,.both 3 4),(6094,.late 1 4),(46185,.late 1 6)],0x10000002031da2c210000001fe4e9b0510000001d30d0db610000001a2ff25eb1000000172eee20610000000e2c370d910000000b2b3cf4210000001e33df72f100000019575987910000001469ae2f610000000a52ba16010000000902c409910000000601d14321000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,2,23],⟨[0],[1]⟩⟩,[(19153,.vote 3 4),(26305,.both 3 4),(52609,.late 1 6),(1933,.slope 1 2)],0x100000020565629a100000020fb8863510000001e430900e10000001bf851667100000018d07c9be10000000f58c4c6d10000000c30e9dea1000000243441cf510000001ec27b9fb10000001696a86d810000000bc24fa601000000064fd0b1a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,2,31],⟨[0],[1]⟩⟩,[(10307,.height 0),(51326,.vote 3 4),(38368,.late 1 6)],0x10000001e040560010000001e04067e0100000019ba4dc00100000019ba4dc00100000015709620010000001126de80010000000cdd26e0010000001570973e010000001126de80010000000cdd26e00100000008936f4001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,1],⟨[0],[]⟩⟩,[(9617,.height 5),(28486,.vote 1 2),(27779,.vote 3 4),(26769,.vote 4 5),(101,.successor 2),(2756,.both 3 4),(4491,.nested 4 5)],0x10000000919ebcf410000000797f21f4100000006ad9bc2c10000000644b410010000000571ac3e8100000003d85bb90100000002f9bca10100000002be068041000000023b0775a100000001254fe40100000003f2044d4100000002ab0424c100000002421c72010000000201bc928100000000fb13ff0100000000af1cd90100000000f53c064100000000a382e081000000000000000,0x141838000,7⟩,
  ⟨⟨[0,0,1,5,3,2],⟨[0],[1]⟩⟩,[(30936,.vote 0 1),(36698,.vote 1 2),(14353,.vote 3 4),(8351,.vote 4 5),(68,.successor 2),(1853,.both 3 4),(2910,.nested 4 5),(4831,.late 1 6)],0x10000000450b056e100000003874b793100000003385da4e1000000029e91ac3100000002937fd56100000001863c1d110000000149be7c21000000016e68bcc10000000112d0b361000000006deba60100000001cf9ce13100000001b7a4dfe10000000149bce361000000006de7302100000000a4e2e791000000006dee8321000000000000000,0xc1890e22200000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,5,3,3],⟨[0],[1]⟩⟩,[(30722,.vote 0 1),(35695,.vote 1 2),(15248,.vote 3 4),(10107,.vote 4 5),(52,.successor 2),(1415,.both 3 4),(2222,.nested 4 5),(4539,.late 1 6)],0x100000004266d4fa10000000347768851000000031fba55a100000002aa485c91000000028982862100000001a3955931000000015d12d46100000001566f97b1000000010ea727b10000000084946e01000000014fb2d4a100000000fbc53c210000000053e9f861000000007de9e7b10000000053f14b61000000000000000,0x3030421c2082000200,7⟩,
  ⟨⟨[0,0,1,5,3,5],⟨[0],[1]⟩⟩,[(29871,.vote 0 1),(31465,.vote 1 2),(16161,.vote 3 4),(6823,.vote 4 5),(525,.both 1 2),(2676,.both 3 4),(4986,.both 4 5),(7493,.late 1 6)],0x1000000064628e32100000004d7f41b110000000494fda6e1000000047ee8a30100000003da7276c10000000291aed92100000001ed3efb41000000020356d5b1000000019aff46f100000000a46bdc41000000023f6f202100000001ed2ee20100000000f6a1328100000000a46742c100000000a4605c81000000000000000,0x310e000,7⟩,
  ⟨⟨[0,0,1,5,3,7],⟨[0],[1]⟩⟩,[(32938,.vote 0 1),(35555,.vote 1 2),(15096,.vote 3 4),(7648,.vote 4 5),(1355,.both 3 4),(2525,.both 4 5),(4884,.late 1 6)],0x10000000451c4e1410000000372cdd941000000033a4de94100000002eb21951100000002ae926d4100000001cdf7bd31000000017678934100000001802499c1000000011e0b2c4100000000919a3b2100000000f9c3bbe10000000053441d0100000000533b81e1000000000000000,0xc30938020000,7⟩,
  ⟨⟨[0,0,1,5,3,13,1],⟨[0],[]⟩⟩,[(16033,.height 6),(38675,.vote 1 2),(6127,.vote 3 4),(22808,.vote 5 6),(380,.both 1 2),(235,.successor 2),(117,.successor 3),(4348,.wait 4 5 4),(9777,.nested 5 6),(1500,.slope 4 5)],0x10000000f3e10a1410000000c72dc08c10000000b0c2524c10000000a1d7a7e4100000008f3293b01000000080492e2c1000000069292ff2100000006fdda19810000000597d958410000000431ed898100000004a93a03c1000000037eeaad410000000165f8a00100000008f332650100000006273f888100000005743e4c8100000004c13feec1000000040e5301010000000313a56f2100000002cbf039810000000218ebc8410000000165fc49810000000218f2c2010000000165f65101000000000000000,0x804000,5⟩,
  ⟨⟨[0,0,1,5,3,13,2],⟨[0],[1]⟩⟩,[(4338,.vote 0 1),(20913,.vote 1 2),(29320,.vote 3 4),(13555,.vote 4 5),(16546,.vote 5 6),(2519,.wait 4 5 4),(5274,.wait 5 6 6),(7535,.late 1 7)],0x100000008269f356100000006e29d45610000000677773b610000000623cfb3e1000000058af95c810000000474a7b9e100000003b1fd9ec10000000314550a810000000276ab75c100000001d901e10100000001fe0500d1000000018a2d1eb1000000009daeb78100000003ce33afe100000003b1e501a100000003143e7e8100000001d8f17841000000013b48e40100000000ec76ab01000000009da47201000000009da89441000000000000000,0x3028000000001cc48018000003a081002040000,8⟩,
  ⟨⟨[0,0,1,5,3,13,3],⟨[0],[1]⟩⟩,[(18699,.vote 1 2),(34061,.vote 3 4),(14437,.vote 4 5),(12145,.vote 5 6),(3395,.wait 4 5 4),(7108,.wait 5 6 6),(10155,.late 1 7)],0x10000000afc26daa1000000092155356100000008b713f8a10000000846553c2100000007785ad8810000000601425a2100000004fae8984100000004266c57010000000351f15781000000027d76580100000002af5aafb100000002133bc0d100000000d480590100000004fad268210000000426597481000000027d678d4100000001a8eb4c01000000013eb0790100000000d475a60100000000d47c4141000000000000000,0x20a0000032100600000,7⟩,
  ⟨⟨[0,0,1,5,3,13,5],⟨[0],[1]⟩⟩,[(22598,.vote 1 2),(2447,.vote 3 4),(25482,.vote 5 6),(612,.wait 1 2 1),(334,.successor 3),(9101,.both 4 5),(14829,.nested 5 6),(24598,.late 1 7)],0x100000012f6ee7ca10000001104e7f0710000000fe3e72441000000111b06c5910000000e1a6619310000000dd47a89310000000aeb1553b100000009e0ba2d1100000008bbfe99d1000000068d06f2a100000007476afe410000000575885fe1000000022efc9601000000099981a7a1000000078d705731000000074784c73100000005759ddcb100000003468722d1000000022f0dc6a10000000346963b91000000022f0a1d21000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,5,3,13,7],⟨[0],[1]⟩⟩,[(18608,.vote 1 2),(34277,.vote 3 4),(15560,.vote 4 5),(13461,.vote 5 6),(107,.successor 3),(2907,.both 4 5),(5921,.wait 5 6 6),(9158,.late 1 7)],0x100000009e60e9291000000084d292f6100000007da082e9100000007a7e9d00100000006e0db8c810000000595c40a0100000004a2b454e100000003ca43de71000000032a5faa51000000026492076100000002883d153100000001ee75ce0100000000d90095c1000000037cd935810000000217b293a1000000010bde33f100000000b290dbe100000000b290dbe1000000000000000,0x1050000064403001804082000,7⟩,
  ⟨⟨[0,0,1,5,3,13,13],⟨[0],[1]⟩⟩,[(39611,.vote 0 1),(40150,.vote 1 2),(4294,.vote 3 4),(2651,.vote 5 6),(170,.both 1 2),(2489,.both 4 5),(3982,.nested 5 6),(6653,.late 1 7)],0x1000000062349fc1100000004f2cb694100000004a52bdd91000000045c583b4100000003ea9b230100000003ba7ebbf100000002fc4734d1000000028e122011000000021ff347d100000001ca8865a100000001fd859361000000017e282e410000000098d5fa0100000001fd8f46d1000000017e3043d10000000098dc71a100000000e54f1c910000000098e3c4a1000000000000000,0x800400,5⟩,
  ⟨⟨[0,0,1,5,3,13,15],⟨[0],[1]⟩⟩,[(37460,.vote 0 1),(39782,.vote 1 2),(7696,.vote 3 4),(2949,.vote 4 5),(2799,.vote 5 6),(1645,.both 4 5),(3064,.both 5 6),(4605,.late 1 7)],0x100000004fb5d3811000000042d5eb1a100000003f3dd2a1100000003cb079761000000036ca7958100000002e1fc7361000000025e3c6c6100000001c8275191000000017377a191000000012f206221000000014de2db9100000000fca2e4a10000000065102101000000012f0c0961000000006500202100000000650bc921000000000000000,0x10010040000,6⟩,
  ⟨⟨[0,0,1,5,3,13,19],⟨[0],[1]⟩⟩,[(32998,.vote 1 2),(42876,.vote 3 4),(8062,.late 1 6),(13397,.late 1 7),(2667,.slope 5 6)],0x100000011fca510010000000e4cd83ae10000000d30c03e010000000bfdcab3010000000acacdd50100000009852b67c1000000077f53a801000000081a36890100000006e740fe0100000005401bcc0100000004cbf378010000000398f69a010000000265f9bc0100000004cbd62c010000000398e0a1010000000265eb1601000000000000000,0x4010000,6⟩,
  ⟨⟨[0,0,1,5,3,13,23],⟨[0],[1]⟩⟩,[(32295,.vote 1 2),(40929,.vote 3 4),(5031,.wait 1 2 1),(10873,.late 1 6),(10873,.late 1 7)],0x100000011354fe1410000000ccdf2c7410000000c3dfe3f010000000ece7ea0610000000aefb613010000000b68a407010000000819dc340100000009682460010000000819dc34010000000613652701000000061731ec4100000003a53cb101000000026e28760100000003a53cb101000000026e287601000000000000000,0x100302000,6⟩,
  ⟨⟨[0,0,1,5,3,13,31],⟨[0],[1]⟩⟩,[(30528,.vote 1 2),(43416,.vote 3 4),(4229,.wait 1 2 1),(5587,.late 1 6),(12689,.late 1 7),(3551,.slope 5 6)],0x10000000e76512ac10000000ac2d1bf810000000a49db94010000000c71b8bb210000000930f666010000000917a8599100000006259c3d010000000740fd67810000000628183981000000041d36cd81000000051e71d4c10000000310522201000000020ae16c01000000020ae16c01000000000000000,0x200000,6⟩,
  ⟨⟨[0,0,1,5,3,13,45],⟨[0],[1]⟩⟩,[(21640,.vote 1 2),(24754,.vote 3 4),(15704,.vote 4 5),(1007,.both 1 2),(622,.successor 2),(311,.successor 3),(11523,.wait 4 5 4),(24439,.late 1 7)],0x1000000191e1736f1000000149686471100000013a2a04781000000131d6c23f100000010d164e1810000000e002bff010000000b2eee8241000000085dbbe76100000006f519ea01000000058c7823010000000c816ccf610000000a5982fa110000000576692a010000000439ce870100000002d132d141000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,5,3,13,47],⟨[0],[1]⟩⟩,[(26333,.vote 1 2),(23805,.vote 3 4),(14873,.vote 4 5),(11310,.wait 4 5 4),(23680,.late 1 7)],0x100000018372587410000001457a9e501000000133c84af410000001264f188010000001078ad15010000000d782146410000000af0fde081000000082d1fd80100000006cb37420100000005694eac010000000ddd479a610000000a128f4aa1000000054afb000100000002c3de0881000000000000000,0x200002,6⟩,
  ⟨⟨[0,0,1,5,3,13,63],⟨[0],[1]⟩⟩,[(4884,.height 0),(42364,.vote 1 2),(34572,.vote 3 4),(18181,.late 1 7)],0x1000000124976970100000010414ca3210000000e392359010000000e1f882c010000000c30f9ba010000000a28d01b010000000820a67c010000000a28d01b010000000820a67c0100000006187cdd010000000820a67c0100000006187cdd010000000410533e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,5,3,15,1],⟨[0],[]⟩⟩,[(13231,.height 6),(41448,.vote 1 2),(11820,.vote 3 4),(20679,.vote 5 6),(4368,.wait 4 5 4),(8016,.nested 5 6),(438,.slope 4 5)],0x10000000d118e6c810000000adf499d8100000009a9cd7a81000000098c7f4f8100000007ea342381000000075cd4700100000005b4acd50100000005d3e8b60100000004a9886f01000000037f28280100000002ea102881000000012a679a0100000007d2b996010000000595603e010000000578121301000000046afab40100000003dd9da20100000002caa9d4010000000254b1e80100000001bf856e01000000012a58f401000000012a722001000000000000000,0x100400c0402020,6⟩,
  ⟨⟨[0,0,1,5,3,15,2],⟨[0],[1]⟩⟩,[(10756,.vote 1 2),(34705,.vote 3 4),(17065,.vote 4 5),(17794,.vote 5 6),(3615,.wait 4 5 4),(6055,.nested 5 6),(10009,.late 1 7)],0x10000000b844dc26100000009edb324210000000947958c6100000008738b36e100000007f436dc010000000636d300e1000000054d797b41000000046b3849010000000388fa31c100000002a6bc1a810000000235a165d100000000e23fec010000000582738821000000054d75e661000000046b372c0100000002a6b9b74100000001c478850100000001535a63c100000000e23c428100000000e2413241000000000000000,0x604040000008000000000,6⟩,
  ⟨⟨[0,0,1,5,3,15,3],⟨[0],[1]⟩⟩,[(2796,.vote 1 2),(35620,.vote 3 4),(18231,.vote 4 5),(18021,.vote 5 6),(4653,.wait 4 5 4),(7794,.nested 5 6),(12884,.late 1 7)],0x10000000d41a12ce10000000c584e0d010000000bf1f804610000000ae10864e10000000a3d1ee08100000007ffcdece100000006d36c98c100000005b0341601000000048cf733810000000369ba510100000002d81752710000000123408c0100000006d3558e6100000005b01cb0810000000369aaf4c1000000024672720100000001b4d5d581000000012339390100000001233882c1000000000000000,0x30020000000,5⟩,
  ⟨⟨[0,0,1,5,3,15,5],⟨[0],[1]⟩⟩,[(25980,.vote 1 2),(6506,.vote 3 4),(22630,.vote 5 6),(5116,.wait 4 5 4),(13810,.nested 5 6),(22682,.late 1 7),(3275,.slope 4 5)],0x100000012fba4f3810000000f5f5a67810000000e40cc39c10000000ee40713810000000c0ce868c10000000bddec0a8100000008ffefff810000000924b04f0100000007ee98c38100000005f2f37d0100000004f511d9c100000001fba8f00100000007f33be4c10000000619f1b20100000005eaf13a81000000040ac9a78100000002f9726b8100000001fba19d0100000001fb988b01000000000000000,0x200c0800,5⟩,
  ⟨⟨[0,0,1,5,3,15,7],⟨[0],[1]⟩⟩,[(21302,.vote 1 2),(33011,.vote 3 4),(13407,.vote 4 5),(12510,.vote 5 6),(3632,.wait 4 5 4),(6083,.nested 5 6),(10055,.late 1 7)],0x10000000b3ad14e410000000976d60ba100000008fb774441000000087d75bfc100000007fd8d5381000000063e1bb5c10000000553b0390100000004195a0881000000038d18e1c100000002a9d31e8100000002383f770100000000e347980100000004706ef38100000002a9d971010000000154e5e5c100000000e343ee8100000000e3519401000000000000000,0x60000602060000,7⟩,
  ⟨⟨[0,0,1,5,3,15,13],⟨[0],[1]⟩⟩,[(38783,.vote 0 1),(41738,.vote 1 2),(7731,.vote 3 4),(2309,.vote 5 6),(1790,.both 4 5),(2864,.nested 5 6),(4785,.late 1 7)],0x1000000046f8bfb51000000039954ba91000000035dbf3551000000035e94406100000002d11535f100000002bb8a3d210000000225aeeee100000001dceb8a6100000001873b81610000000149cb38c10000000112d77771000000006deba6010000000171c74b210000000112e1cfe1000000006df3ecc1000000006df3ecc1000000000000000,0x88c444000,6⟩,
  ⟨⟨[0,0,1,5,3,15,15],⟨[0],[1]⟩⟩,[(28392,.vote 0 1),(32391,.vote 1 2),(19730,.vote 3 4),(7978,.vote 4 5),(5394,.vote 5 6),(1007,.both 4 5),(1611,.nested 5 6),(3497,.late 1 7)],0x100000003f7e550b1000000035bf98621000000032fcbbab10000000319af688100000002c9a0d681000000025195d28100000001fd4b0e210000000196841971000000014f46cb710000000115ad6ae100000000d437a871000000006beaf40100000000b98a3221000000003dd782e1000000003ddb2c61000000000000000,0x4014040100a8080200400400000,6⟩,
  ⟨⟨[0,0,1,5,3,15,19],⟨[0],[1]⟩⟩,[(61289,.vote 3 4),(1205,.late 1 6),(25406,.late 1 7),(12100,.slope 5 6)],0x10000001107d3b9010000000f6ec7e0e10000000e0e7af0010000000e0e7af0010000000b15222701000000081bc95e010000000522709501000000052269420100000003a5c08701000000022917cc010000000476102a0100000002f9601c0100000005f2a2ec010000000475fa310100000002f9517601000000000000000,0xc10000000,5⟩,
  ⟨⟨[0,0,1,5,3,15,23],⟨[0],[1]⟩⟩,[(63212,.vote 3 4),(975,.late 1 6),(24201,.late 1 7),(11613,.slope 5 6)],0x10000001005137d010000000e821674010000000d34c8f5010000000d34c8f5010000000a647e6d01000000079433e50100000004c3e95d01000000062c0ea101000000035bc4190100000001f39ed50100000004386fcc0100000002d04a880100000004386fcc0100000002d04a8801000000000000000,0x6020000000,6⟩,
  ⟨⟨[0,0,1,5,3,15,31],⟨[0],[1]⟩⟩,[(19552,.vote 1 2),(53795,.vote 3 4),(1371,.late 1 6),(17312,.late 1 7),(7970,.slope 5 6)],0x10000000e5693f8010000000b20dee3e10000000a298736010000000a29873601000000081300d50100000005fc7a740100000003e5f4130100000005fc7a740100000003e5f4130100000001cf6db2010000000321d48e0100000002168db40100000002167f0e01000000000000000,0x800000000,6⟩,
  ⟨⟨[0,0,1,5,3,15,47],⟨[0],[1]⟩⟩,[(25384,.vote 1 2),(30182,.vote 3 4),(21604,.vote 4 5),(7379,.wait 4 5 4),(15451,.late 1 7)],0x100000010015984210000000d45fcf6610000000c8d3c82210000000c3e06aba10000000abf608b8100000008c9e9a9a10000000723a89e410000000555d2e101000000046ee1c9010000000387f0b10100000006926f6f1100000003741d020100000001cdd5bd41000000000000000,0x80000,6⟩,
  ⟨⟨[0,0,1,5,3,15,63],⟨[0],[1]⟩⟩,[(4146,.height 0),(20681,.vote 1 2),(59738,.vote 3 4),(15435,.late 1 7)],0x10000000f8663d9010000000dccc552e10000000c133137010000000c133137010000000a5997e601000000089ffe950100000006e6654401000000089ffe950100000006e6654401000000052ccbf301000000052ccbf301000000037332a201000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,5,3,19],⟨[0],[1]⟩⟩,[(25111,.vote 3 4),(882,.successor 1),(882,.successor 2),(23991,.both 3 4),(576,.late 1 4),(48558,.late 1 6)],0x10000001f06221c610000001e5384af310000001c2df4b0210000001955e92e11000000167dc09a210000000df58ab2b10000000b1d6bcf6100000019130032b100000014ad5887b10000000ada82d40100000008884948b100000005b02a6561000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,3,23],⟨[0],[1]⟩⟩,[(18869,.vote 3 4),(1055,.wait 1 2 1),(24931,.both 3 4),(4604,.successor 4),(45259,.late 1 6),(5282,.slope 1 2)],0x10000001aaf91ba810000001b8f39a0110000001aa57f02a1000000197b3169d1000000167d82a3a10000000d8454d2b10000000a869f2be1000000188b8a402100000012d6244b9100000009164c3a0100000005fb6a68e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,3,31],⟨[0],[1]⟩⟩,[(9347,.height 0),(55857,.vote 3 4),(34796,.late 1 6)],0x10000001b38a69c010000001b38a141810000001755211801000000175521180100000013719b94010000000f8e1610010000000baa908c010000000f8e1610010000000baa908c0100000007c70b0801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,5,1],⟨[0],[]⟩⟩,[(21768,.height 5),(16392,.vote 1 2),(14096,.vote 3 4),(18886,.vote 4 5),(8311,.both 1 2),(563,.successor 2),(7137,.nested 3 4),(12847,.nested 4 5)],0x100000012e17ceea10000000de98c2a710000000ce6034f6100000010cadbf7d10000000bd6aad48100000009f86f01d100000005fb6f1e8100000008f92e8e5100000004fc2d5ae100000004fc387f3100000001fe76b60100000009e866bba100000005eb63d26100000009d03c7ad100000005db46b28100000004fc463ad100000001fe81b28100000004fc3d131100000001fe7a5f8100000001fe834961000000000000000,0x8088,5⟩,
  ⟨⟨[0,0,1,5,5,2],⟨[0],[1]⟩⟩,[(3275,.height 3),(26346,.vote 0 1),(31833,.vote 1 2),(14248,.vote 3 4),(14943,.vote 4 5),(205,.wait 1 2 1),(3050,.both 4 5),(6101,.late 1 6)],0x1000000077e6fb0010000000613dac9810000000564d6434100000004c207c9e10000000464515141000000028fdf9ee1000000023229f0c10000000270adbb6100000001d481495100000001191d15e100000000bb68324100000003263a008100000002d4e99361000000023218ba8100000000bb598c4100000000bb65a201000000000000000,0x8810080,6⟩,
  ⟨⟨[0,0,1,5,5,3],⟨[0],[1]⟩⟩,[(24108,.vote 0 1),(27192,.vote 1 2),(15784,.vote 3 4),(13816,.vote 4 5),(418,.wait 1 2 1),(2971,.nested 3 4),(6227,.both 4 5),(9483,.late 1 6)],0x100000007fe00f1210000000641a12b1100000005dd2377a1000000056529ed3100000004faff02e100000002e7b0ea51000000027d7f06a100000002c44d8dc10000000213406331000000013eb889f100000000d47face100000002f5649a91000000027d7ffc4100000000d47face100000000d480a281000000000000000,0xa0180840,6⟩,
  ⟨⟨[0,0,1,5,5,5],⟨[0],[1]⟩⟩,[(133,.height 3),(10431,.height 5),(29308,.vote 1 2),(27514,.vote 3 4),(29313,.vote 4 5),(122,.wait 1 2 1),(3179,.nested 4 5)],0x10000000a18e8d84100000008e6869cc100000007bbc71ec100000006c9cd110100000006ab421b01000000043836630100000004214e2a8100000001c1442de100000001ae2ef40100000001ae3bf301000000019ef6780100000001e546eb8100000001ce5eb30100000000f2a6b58100000000e3613a8100000000130eba6100000000079c3e010000000007a2bd81000000000000000,0x21800,6⟩,
  ⟨⟨[0,0,1,5,5,7],⟨[0],[1]⟩⟩,[(23927,.vote 0 1),(32801,.vote 1 2),(13741,.vote 3 4),(9365,.vote 4 5),(482,.gap 1 2),(3130,.nested 3 4),(6561,.both 4 5),(9992,.late 1 6)],0x1000000084b84dc01000000068643e301000000060fc5ac0100000005af60e911000000053f75cb21000000030faece71000000029fc044e100000002ea4fbf41000000022fbd75c1000000014fdcb6d100000000dfeac1a1000000029fb5864100000000dfeac1a100000000dfe00301000000000000000,0xc4610,7⟩,
  ⟨⟨[0,0,1,5,5,13],⟨[0],[1]⟩⟩,[(44684,.vote 0 1),(43425,.vote 1 2),(4976,.vote 4 5),(36,.both 1 2),(39,.late 1 5),(6839,.late 1 6)],0x100000005abe3a981000000047bf9c80100000004220630810000000365c91b81000000035f26cc0100000002c7072b4100000002c17fe9010000000250864141000000024afeff01000000018bc0df01000000018754aa0100000000058dbda100000000023b4a010000000002361a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,5,15],⟨[0],[1]⟩⟩,[(4948,.height 4),(41170,.vote 0 1),(48933,.vote 1 2),(4948,.late 1 6)],0x1000000070122f8010000000599f3d48100000004cae20801000000046c81e00100000003afc1900100000003afc1900100000002c3d12c01000000023640f00100000001a8b0b40100000001a8b0b401000000011b207801000000011b207801000000000000000,0x210,5⟩,
  ⟨⟨[0,0,1,5,5,21],⟨[0],[1]⟩⟩,[(8227,.height 0),(17503,.height 3),(13919,.vote 3 4),(22986,.wait 1 2 1),(6111,.nested 3 4),(628,.successor 4),(30625,.late 1 6)],0x10000001f73671bc1000000170572d6e100000014361fce410000001f7364ae0100000014361df9810000001374aabc4100000008f8db9b010000001aea8f3b010000000f67d4aaa10000000f67dad56100000006b4712e010000000e0c948d01000000059e9f5a81000000059ea44981000000000000000,0x100,5⟩,
  ⟨⟨[0,0,1,5,5,23],⟨[0],[1]⟩⟩,[(17174,.vote 3 4),(755,.wait 1 2 1),(25253,.nested 3 4),(12626,.successor 4),(44192,.late 1 6)],0x10000001f6200beb10000001d8c6976c10000001b58f57bc10000001ca3172bd100000018b1ac63810000000e57700b110000000a9546380100000017bbe3346100000011a39205e10000000ac495d341000000070e389401000000070e3c3d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,5,29],⟨[0],[1]⟩⟩,[(12324,.height 0),(21911,.wait 1 2 1),(19889,.nested 3 4),(45876,.late 1 6)],0x10000002048e41961000000183fe5a6a100000015923e2721000000214a687bb100000015e5bc0de100000015a5e3cb610000000aef82ce0100000021514a932100000014f0240b81000000138381d3510000000a410bb801000000055b5c2441000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,5,31],⟨[0],[1]⟩⟩,[(9414,.height 0),(32449,.vote 1 2),(23091,.vote 3 4),(35045,.late 1 6)],0x10000001f497a06810000001b5ed10aa100000017742f888100000017742f888100000013898a49810000000faa94fc010000000bbfefbd010000000faa94fc010000000bbfefbd010000000bbfefbd0100000007d54a7e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,5,7,1],⟨[0],[]⟩⟩,[(14306,.height 5),(31250,.vote 1 2),(17028,.vote 3 4),(23137,.vote 4 5),(366,.both 1 2),(5351,.both 3 4),(8562,.nested 4 5)],0x10000000d10f071810000000ab199e4210000000960c8cd0100000008fcce581100000007b42784210000000522be38f100000003da1192610000000335b507310000000148aca0010000000749e7a18100000004e26c9d01000000047e72281100000003da21a42100000001ed0ea8f10000000148b852610000000148b0ff61000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,5,7,2],⟨[0],[1]⟩⟩,[(31621,.vote 0 1),(35922,.vote 1 2),(9009,.vote 3 4),(11484,.vote 4 5),(2269,.both 3 4),(3630,.nested 4 5),(6066,.late 1 6)],0x1000000055d4ecac1000000046c7abe810000000402355ec10000000354aa553100000003443cdf6100000001f005f81100000001a2201c21000000015c74cce1000000008b639801000000023eec5e81000000021a58cac100000001a2121761000000008b58ec21000000008b603f21000000000000000,0x108000,5⟩,
  ⟨⟨[0,0,1,5,7,3],⟨[0],[1]⟩⟩,[(34161,.vote 0 1),(36518,.vote 1 2),(8641,.vote 3 4),(9637,.vote 4 5),(2094,.both 3 4),(3350,.nested 4 5),(5598,.late 1 6)],0x100000004f359ea0100000003e52e724100000003b307f6010000000312dfa6a10000000303b77a4100000001c9bf2be10000000181dc67c10000000141928d710000000080a1b00100000001f0d20e010000000181d26a4100000000809907c10000000080a05ac1000000000000000,0x208000,5⟩,
  ⟨⟨[0,0,1,5,7,5],⟨[0],[1]⟩⟩,[(28597,.vote 0 1),(31341,.vote 1 2),(9670,.vote 3 4),(9990,.vote 4 5),(280,.gap 1 2),(3816,.both 3 4),(6105,.nested 4 5),(10201,.late 1 6)],0x1000000089e11534100000006d566a7e100000006565c9d4100000006688efe41000000057e3ef20100000003a97301c100000002bf1bfc810000000249f8b74100000000ea60000100000003343efe4100000002bf1ef201000000015f8301c100000000ea5bfc8100000000ea66f901000000000000000,0x808,5⟩,
  ⟨⟨[0,0,1,5,7,7],⟨[0],[1]⟩⟩,[(37743,.vote 0 1),(37293,.vote 1 2),(7925,.vote 3 4),(5096,.vote 4 5),(2265,.both 3 4),(3624,.nested 4 5),(6055,.late 1 6)],0x10000000526f52641000000041ca639a100000003cc7cdc41000000035314b3f10000000342b317e100000001ef15c75100000001a1560ca1000000015bca9f41000000008b1a5a0100000001a16409e1000000008b2158a1000000008b2158a1000000000000000,0x9100,5⟩,
  ⟨⟨[0,0,1,5,7,13],⟨[0],[1]⟩⟩,[(44475,.vote 0 1),(46003,.vote 1 2),(1775,.vote 4 5),(118,.both 1 2),(1726,.both 4 5),(5904,.late 1 6)],0x1000000047ecbd1810000000376832c21000000032bf95a01000000033de6d1c1000000028cf1caa10000000297b53da100000002049bfd61000000016a3aea6100000000f6537cc1000000009f058621000000006a0584c1000000000000000,0x90d100,6⟩,
  ⟨⟨[0,0,1,5,7,15,1],⟨[0],[]⟩⟩,[(20716,.height 6),(31585,.vote 1 2),(20204,.vote 5 6),(7482,.wait 1 2 1),(7482,.wait 4 5 4),(12532,.nested 5 6)],0x100000011fca94f010000000da0d836810000000c7fda478100000010751a43510000000b95bad1410000000d8fe76d210000000925604d610000000751154701000000057cd1ca010000000492b794e100000001d44ad00100000009c158a7010000000618d46f8100000009e7402e410000000618da6141000000081306fd210000000492a5456100000002be5a3f0100000001d43c2a0100000001d4480d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,15,2],⟨[0],[1]⟩⟩,[(7746,.vote 0 1),(33294,.vote 1 2),(31002,.vote 5 6),(191,.successor 3),(5207,.both 4 5),(8485,.nested 5 6),(14074,.late 1 7)],0x10000000ccde8a4210000000a9f9a122100000009a8968821000000092e6f344100000007e9a6fd110000000779d319b1000000063f37a3d100000004ff592af100000003bf8720e1000000031f906031000000013fce1e0100000005a0619a210000000549451f21000000042a3ca311000000031fb458d100000001dfd5dff1000000013feae4e1000000013fd89561000000000000000,0x40004000000,5⟩,
  ⟨⟨[0,0,1,5,7,15,3],⟨[0],[1]⟩⟩,[(28693,.vote 1 2),(27212,.vote 5 6),(3191,.gap 1 2),(280,.successor 3),(7618,.both 4 5),(12413,.nested 5 6),(20592,.late 1 7)],0x100000012057443410000000dc7b4c2810000000d6b2ba3410000000e4a2fe0410000000b93dd63210000000ba6cace010000000923e4fd01000000074ff53ce1000000057bf898c10000000491f0349100000001d401920100000007052624410000000617d8ad210000000491e1100100000002bdf14fe100000001d3f574c100000001d3f1cb41000000000000000,0x2020000,5⟩,
  ⟨⟨[0,0,1,5,7,15,5],⟨[0],[1]⟩⟩,[(13453,.vote 1 2),(13437,.vote 5 6),(10758,.wait 1 2 1),(11312,.wait 4 5 4),(19119,.nested 5 6),(214,.late 1 5),(31706,.late 1 7)],0x100000019b03b9d8100000012c6cfcb01000000125403bf010000001918f2aff100000011d175fc4100000014ae1b31610000000e112809a10000000b40ea09c10000000870affc81000000070896e88100000002d03be2010000000f0d9e9c010000000960c256410000000c3d678b6100000007089254a100000004385454c100000002d038388100000002d03cd801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,7,15,7],⟨[0],[1]⟩⟩,[(37942,.vote 1 2),(26161,.vote 5 6),(246,.successor 3),(6686,.both 4 5),(10894,.nested 5 6),(18071,.late 1 7)],0x10000000fd50350410000000cba38e9a10000000bcafb66410000000bca03ac810000000a28fbfc2100000009995194e10000000805617121000000066ab616e100000004d00259c10000000402b54c71000000019aabd6010000000558f87a210000000402b3da210000000268087fe1000000019aaaadc1000000019ab200c1000000000000000,0x200080004,6⟩,
  ⟨⟨[0,0,1,5,7,15,13],⟨[0],[1]⟩⟩,[(25618,.vote 0 1),(40608,.vote 1 2),(2706,.vote 4 5),(5729,.vote 5 6),(4805,.both 4 5),(7688,.nested 5 6),(12846,.late 1 7)],0x10000000b4748b6e100000009124c09a100000008683ae2e100000008731603210000000702cea5f100000007ca2d0d310000000637de5751000000041a669811000000037570602100000002e1deab21000000012724a4010000000454bf2131000000035602bd5100000001272718210000000127271821000000000000000,0x8,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,3,5,15,31,63,191,0,0,0,0] [0,0,1,5,7,15,13,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.join (Vetted.all validated39) (Vetted.all validated40))) (Vetted.join (Vetted.join (Vetted.all validated41) (Vetted.all validated42)) (Vetted.join (Vetted.all validated43) (Vetted.all validated44)))) (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47))) (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.all validated49)) (Vetted.join (Vetted.all validated50) (Vetted.all validated51)))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H3_R1.H2 := by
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
