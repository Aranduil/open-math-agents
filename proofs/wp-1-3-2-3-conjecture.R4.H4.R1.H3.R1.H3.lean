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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,5,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,7,31],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,5,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,5,15],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,0],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,16],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,18],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,0,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,2],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,3,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,7],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,5,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,5,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,15,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,5,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,5,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,5],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,7,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,7],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,47],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,1],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve]],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,5,7,15,13,0,0,0,0,0,0] [0,0,1,7,7,15,15,63,1,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,5,7,15],⟨[],[0]⟩⟩,[(8770,.height 5),(8770,.height 6),(22195,.vote 1 2),(60265,.vote 2 3)],0x10000001055dca4010000000c6a370c010000000a74644001000000087e91740100000008a005e8010000000688bea80100000006dc61ca0100000004e68efe0100000002f0bc320100000001f5d2cc0100000001f5d2cc01000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,5,7,23],⟨[],[0]⟩⟩,[(694,.height 4),(39544,.height 6),(10365,.vote 4 5),(12405,.wait 2 3 2),(25280,.both 4 5),(11711,.successor 5)],0x1000000208b5195410000001beacf49e100000018e272dd0100000015c623e20100000018e25ee98100000015c61dbb010000000c71367cc10000000954ee1d010000000f8d7a0e8100000006389df6010000000638907c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,7,31],⟨[],[0]⟩⟩,[(29982,.height 6),(70018,.vote 2 3)],0x10000001ace55d00100000017748b1601000000141ac05c0100000010c0f5a20100000010c0f5a2010000000d672ae8010000000d672ae8010000000a0d602e010000000a0d602e0100000006b3957401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,13],⟨[],[0]⟩⟩,[(39256,.height 5),(41995,.vote 2 3),(18749,.wait 2 3 2)],0x100000018d140f3c100000016868b32c10000000fa66053010000000d5baa920100000016f64df6210000000d295e980100000010b2a13a7100000008c63f10010000000495751ec1000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,5,15],⟨[],[0]⟩⟩,[(24380,.height 5),(4781,.vote 1 2),(70838,.vote 2 3)],0x100000013dfccce8100000010591ab8010000000d9f9644010000000ae611d0010000000ae611d001000000082c8d5c01000000082c8d5c01000000057308e801000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,7,0],⟨[],[0]⟩⟩,[(51302,.height 5),(48698,.nested 4 5)],0x1000000240d6363810000001cf54f9e010000001cf54f9e0100000015dd3bd88100000015dd3bd8810000000ec528130100000000950088010000002203e187810000001b364e06010000001b364e06010000001468ba84810000001468ba84810000000d9b270301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,0,1],⟨[0],[]⟩⟩,[(13617,.height 4),(10203,.height 5),(47083,.vote 3 4),(20487,.vote 4 5),(6878,.nested 3 4),(1732,.both 4 5)],0x1000000114be5b58100000011449cef010000000e69ec0c810000000e69ec0c810000000b87f2638100000005c3ff118100000009948c8dc100000007afdb8381000000084c9a77810000000667e96d410000000667e96d4100000004cdf089e100000001ebffb081000000099be6f38100000007afed22c100000007afed22c100000005c3f3520100000001ebffb08100000003d7e7e20100000002e1ede98100000002e1ede98100000001ebf3f101000000000000000,0x7000,6⟩,
  ⟨⟨[0,0,1,7,0,2],⟨[0],[]⟩⟩,[(25483,.height 5),(16268,.vote 4 5),(11703,.nested 0 1),(24070,.nested 3 4),(22476,.both 4 5)],0x10000000dec544da100000014ec9dbb010000000dc3c9d5810000000ac79c280100000009e006448100000002187f228100000013cb6bb8c10000000cd7c939a100000013d812a7010000000cb0e7754100000009b4b9c7c100000008cecc9801000000010a96dd8100000010c24245010000000a1eb9ce4100000006c041ac01000000000351678100000010b84e0e810000000a166e4b8100000006b99edd01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,0,3],⟨[0],[]⟩⟩,[(29753,.height 5),(14087,.vote 4 5),(29051,.nested 3 4),(27108,.both 4 5)],0x100000013db2e376100000013f7aebe010000000fd4a74ac10000000f62a530410000000b3f9dbd0100000002158aa181000000172d75028100000012c9566d6100000012e5d6f4010000000ec43999010000000e52377e810000000a309a238100000001095b38810000000c33e8050100000008238c13810000000002d430810000000c2cd58bc1000000081de3b281000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,0,5],⟨[0],[]⟩⟩,[(14640,.height 4),(8133,.height 5),(50195,.vote 3 4),(20525,.vote 4 5),(6507,.nested 3 4)],0x1000000105c73a701000000105c73a7010000000da25e8bc10000000da25e8bc10000000ae849708100000005741f3a0100000009de6f7da100000007ffbe88c1000000082e478f21000000065ce252e1000000060f534841000000048b7d16a100000001d15fbe0100000007458f72c100000005742a368100000001d15fbe0100000002ba2017c100000001d16aba81000000000000000,0x1c000,6⟩,
  ⟨⟨[0,0,1,7,0,7],⟨[0],[]⟩⟩,[(14228,.height 4),(7905,.height 5),(50913,.vote 3 4),(20630,.vote 4 5),(6324,.nested 3 4)],0x10000000fe6c724010000000fe6c724010000000d40509e010000000d40509e010000000a99da1801000000054ced0c0100000009b7cd710100000007f3798b0100000007f3798b01000000062f25a501000000062f25a501000000046ad1bf0100000001c453e601000000054cde660100000001c445400100000001c453e601000000000000000,0x1c000,6⟩,
  ⟨⟨[0,0,1,7,0,15],⟨[0],[]⟩⟩,[(7209,.height 4),(7209,.height 5),(60303,.vote 3 4),(25278,.vote 4 5)],0x10000000b47841a010000000b47841a0100000009ab03840100000009ab038401000000080e82ee0100000004d581c20100000004d581c201000000040741770100000004074177010000000339012c010000000339012c01000000026ac0e101000000019c809601000000019c809601000000000000000,0x1c000000,6⟩,
  ⟨⟨[0,0,1,7,0,16],⟨[0],[]⟩⟩,[(33302,.height 5),(49671,.nested 3 4),(17027,.successor 4)],0x10000001e041406010000001e041406010000001700e119c10000001700e119c10000000ffdae2d8100000001f74855010000002f6d498e4100000026ab484f0100000026ab484f010000001de9470fc10000001de9470fc1000000152745d08100000003a343520100000022b1ddef410000001bc17e59010000001bc17e590100000014d11ec2c100000014d11ec2c10000000de0bf2c81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,0,17],⟨[0],[]⟩⟩,[(33003,.height 5),(49673,.nested 3 4),(17325,.successor 4)],0x10000001df2c4df010000001df2c4df0100000016ef959c4100000016ef959c410000000fec66598100000001e607d4010000002ef61532c1000000264516330100000026451633010000001d941733410000001d9417334100000014e318338100000003811a34010000001bc1c7970100000014d155b14100000014d155b1410000000de0e3cb81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,7,0,18],⟨[0],[]⟩⟩,[(32519,.height 5),(49676,.nested 3 4),(17806,.successor 4)],0x10000001dd68f31010000001dd68f310100000016d370690100000016d37069010000000fd051a10100000001ca1411010000002e355b6e01000000259fdcd601000000259fdcd6010000001d0a5e3e010000001d0a5e3e010000001474dfa6010000000349e276010000001bc235740100000014d1a817010000000de11aba01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,0,19],⟨[0],[]⟩⟩,[(32322,.height 5),(49677,.nested 3 4),(18001,.successor 4)],0x10000001dcaf8e2010000001dcaf8e20100000016c7e6eb4100000016c7e6eb410000000fc4d4f48100000001beb107010000002de7078cc1000000255cb6e501000000255cb6e5010000001cd2663d410000001cd2663d410000001448159581000000033374460100000014d1c38e410000000de12d0981000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,0,21],⟨[0],[]⟩⟩,[(31933,.height 5),(49680,.nested 3 4),(18387,.successor 4)],0x10000001db432ce010000001db432ce0100000016b131520100000016b13152010000000fae2fd60100000001a82cde010000002d4c5afe0100000024d81b240100000024d81b24010000001c63db4a010000001c63db4a0100000013ef9b700100000003071bbc0100000014d215f4010000000de163f801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,0,23],⟨[0],[]⟩⟩,[(31495,.height 5),(49683,.nested 3 4),(18822,.successor 4)],0x10000001d9a9ef4010000001d9a9ef4010000001697adf2c10000001697adf2c10000000f94bcf181000000018edaef010000002c9e0e05410000002442acbf010000002442acbf010000001be74b78c10000001be74b78c1000000138bea328100000002d527a6010000000de19ae681000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,0,31],⟨[0],[]⟩⟩,[(30912,.height 5),(49701,.nested 3 4),(19388,.successor 4)],0x10000001d765085010000001d765085010000001673bb11410000001673bb11410000000f71259d81000000016bfab6010000002a717501c100000022364e770100000022364e770100000019fb27ec4100000019fb27ec4100000011c00161810000000293689801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,1],⟨[],[0]⟩⟩,[(14869,.height 5),(37058,.vote 2 3),(44637,.vote 4 5),(3436,.nested 4 5)],0x10000000cb7c972010000000b581c26010000000964f9d40100000007d425860100000007d425860100000006122a3601000000028e33960100000002666799010000000170a48f010000000170a48f0100000000f5c30a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,2],⟨[],[0]⟩⟩,[(19377,.height 5),(50241,.vote 1 2),(13157,.vote 4 5),(8612,.nested 1 2),(8612,.nested 4 5)],0x10000000d3be15d010000000905eb1c810000000e6fde9401000000099fe9b8010000000737ef4a010000000737ef4a010000000267fa6e010000000737ef4a01000000039bf7a5010000000267fa6e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,3,0],⟨[],[0]⟩⟩,[(34401,.height 6),(33086,.nested 4 5),(32514,.nested 5 6)],0x10000001bd6a5630100000016ee6cfac10000001764c01e0100000013909f080100000011b7527b010000000de33165010000000288561f010000000eebae22810000000a1671f501000000006bf99a0100000019f0c22e01000000153e8692c100000015b4d9b6010000001216b56d01000000103d68e0010000000c9f44970100000001b062eb010000000dddbe2181000000093e7ec101000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,3,0],⟨[0],[]⟩⟩,[(22446,.height 5),(26285,.vote 3 4),(30664,.vote 4 5),(7359,.nested 3 4),(13247,.nested 4 5)],0x100000011fdd9986100000012182af6010000000f6bde4c010000000f0298d5810000000c564c2b81000000062b27ea8100000006da8b35410000000523e8dd21000000020e5efa010000000ba6e3628100000009c45db06100000009deaf0e01000000083991e10100000007d04c6a81000000062b2f3d81000000020e69f681000000031588f8c1000000020e5b5081000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,7,3,1],⟨[],[0]⟩⟩,[(32332,.height 6),(19450,.vote 4 5),(18536,.vote 5 6),(10601,.nested 4 5),(19081,.nested 5 6)],0x10000001cde162ec100000019ea64d8a100000018ff59a4810000001636a05e01000000159efa588100000011c54c5c8100000008e2a4598100000009df7432c1000000076796b0e100000002f63a72010000000e117b10a10000000bd8d3cf010000000b412dc98100000008e29d068100000002f62f758100000004715d294100000002f63e1b81000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,7,3,2],⟨[],[0]⟩⟩,[(30697,.height 6),(25545,.vote 4 5),(15576,.vote 5 6),(10065,.nested 4 5),(18116,.nested 5 6)],0x10000001b11fdc2410000001756f4eda100000018bee42d8100000015170ed0410000001383ece8c100000010df3e5181000000086f9d5401000000095fa95ac10000000707be8ee100000002cfe3fe010000000d7f5435810000000b3f70d741000000086f92578100000002cfd558010000000437db7b4100000002cfe7a781000000000000000,0x4,3⟩,
  ⟨⟨[0,0,1,7,3,3],⟨[],[0]⟩⟩,[(29314,.height 6),(28853,.vote 4 5),(14923,.vote 5 6),(9611,.nested 4 5),(17300,.nested 5 6)],0x100000019b08b94c10000001649c8d8e100000016aa069a810000001423d3f7c100000012a2dcf141000000101caa4e81000000080e56fc0100000008f376614100000006b6993e2100000002af7254010000000abdc3d1c1000000080e53528100000002af725401000000040725ffc100000002af6eaa81000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,3,5],⟨[],[0]⟩⟩,[(21677,.height 6),(33817,.vote 4 5),(23481,.vote 5 6),(6791,.nested 4 5),(14234,.both 5 6)],0x10000001278f035e10000001004a8ac01000000101cf204a10000000dff4436010000000d9e1ed3810000000b62826dc100000005b14480c100000006683c901100000004be5b87f100000001e5c1804100000006f9f992a100000005b13ded0100000001e5c1804100000001e5baec81000000000000000,0x6000,5⟩,
  ⟨⟨[0,0,1,7,3,7],⟨[],[0]⟩⟩,[(19635,.height 6),(28782,.vote 4 5),(20592,.vote 5 6),(11946,.nested 1 2),(6152,.nested 4 5),(12893,.both 5 6)],0x10000000f5e4f3b810000000b1e57d4c100000011eeca16110000000cadb298a10000000973e9af810000000a4feee9a10000000527f4c96100000005cdd3f8d1000000044c09896100000001b80125210000000527eb7a4100000001b7f27f2100000001b8067c01000000000000000,0x8000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,7,3,15],⟨[],[0]⟩⟩,[(8390,.height 6),(52256,.vote 1 2),(24197,.vote 4 5),(10435,.vote 5 6),(715,.nested 1 2),(4007,.wait 5 6 5)],0x100000008683c30e1000000068d883a7100000006f930bd0100000005e0c35ba100000005a258036100000004e5f84e8100000002f062344100000001f5983401000000017832270100000000facc1a0100000000faca0041000000000000000,0x621000000,5⟩,
  ⟨⟨[0,0,1,7,3,19],⟨[],[0]⟩⟩,[(8308,.height 4),(53207,.height 6),(25657,.nested 4 5),(12828,.successor 5)],0x100000032476cb7810000002b1e0f68810000002bd5936381000000271c24854100000022cf1221810000001e15a343410000000d89b33d010000001e15b592c1000000169047b8e100000009068142010000000d89c76141000000090684eb81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,3,23],⟨[],[0]⟩⟩,[(10942,.height 4),(53004,.height 6),(24036,.nested 4 5),(12018,.successor 5)],0x100000033fb538e410000002c74e0a3810000002d70eb5801000000284f2a8b0100000023ab4c4e010000001e898b81010000000dbddb4a0100000020106ea48100000016e72a758100000009293cdc0100000009294b8201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,3,31],⟨[],[0]⟩⟩,[(56736,.height 6),(43264,.vote 4 5)],0x100000032b9d700010000002c629c20010000002c629c2001000000260b614001000000260b6140010000001fb42660010000001305b0a001000000195ceb80010000001305b0a0010000000cae75c001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,5,0],⟨[],[0]⟩⟩,[(34326,.height 6),(33201,.nested 4 5),(32473,.nested 5 6)],0x10000001b6f42b64100000016d87fe1a10000001661c3754100000011a36c7c81000000137e5e2e010000000dd28e5c81000000027aeeb9810000000ef32796410000000a1ac79381000000006a078e01000000199220b741000000153061a9a100000014b9a53d410000001030520b81000000120b43bd010000000c9477b28100000001a6df9d810000000dea14b3410000000946b87781000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,5,0],⟨[0],[]⟩⟩,[(20853,.height 5),(19053,.vote 3 4),(34112,.vote 4 5),(6837,.wait 1 2 1),(6837,.nested 3 4),(12307,.nested 4 5)],0x100000010e4d3a6910000000e53ae64410000000c6aa75a010000000fff9620410000000b7622ea8100000005bb0fa08100000008514707a100000004c68871e100000001e9018c010000000a449e4d810000000940cd769100000006afa8344100000005bb21f001000000095010b64100000005bb1e468100000001e90c8881000000048971610100000001e9053581000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,7,5,1],⟨[],[0]⟩⟩,[(35505,.height 6),(11898,.vote 4 5),(13211,.vote 4 6),(6792,.vote 5 6),(11641,.nested 4 5),(20954,.nested 5 6)],0x10000001e7218c8910000001b4ea5d5c100000019de1599e1000000167c27226100000017421b19410000001241bc22a100000009450dd4c10000000d027b264100000009c1dbe78100000003409d6a010000000f730819210000000c5c06d8410000000d028d75c100000009c1ea8d810000000340a4bd0100000004e0f19d410000000340a11381000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,7,5,2],⟨[],[0]⟩⟩,[(20453,.height 6),(32872,.vote 4 5),(27569,.vote 5 6),(6171,.nested 4 5),(12935,.both 5 6)],0x10000001185f3e1c10000000f3b13c6910000000f5b68a7d10000000cf70b1c210000000d4f51fca10000000ada044d6100000005829bbc21000000061e0b4a61000000048575ebd100000001e4958d6100000007c91272510000000656ffad51000000052c43a54100000001b970a16100000001b9626281000000000000000,0x6000,5⟩,
  ⟨⟨[0,0,1,7,5,3],⟨[],[0]⟩⟩,[(17144,.height 6),(18569,.vote 2 3),(25320,.vote 4 5),(22339,.vote 5 6),(5371,.nested 4 5),(11258,.both 5 6)],0x1000000106ce678610000000e9a1495810000000c97e9a8610000000ac517c5810000000b11ecf601000000090103f5c100000004807fe0c10000000511326b1100000003c0639cf1000000018025be41000000058493aba1000000048092bb010000000180346441000000018029f281000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,7,5,5],⟨[],[0]⟩⟩,[(12305,.height 4),(22148,.height 6),(19671,.vote 2 3),(5772,.vote 4 5),(8112,.vote 5 6),(22148,.wait 2 3 2),(9844,.nested 5 6)],0x100000016de82a001000000157e761d010000000eb43823010000000d542ba00100000019069db1810000000eb430d001000000083c4d57810000000f7c21d08100000006e02c3f8100000002c00a6001000000106a958f0100000007d7f3a50100000002c0190601000000098a57000100000002c0190601000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,7,5,7],⟨[],[0]⟩⟩,[(19105,.height 6),(19544,.vote 2 3),(20495,.vote 4 5),(10702,.vote 5 6),(11623,.gap 2 3),(5985,.nested 4 5),(12545,.both 5 6)],0x10000000e4dedee410000000d77de20410000000a08bb88410000000932abba410000000eef31bb610000000a08b6e1a10000000504615ae1000000083eacf7d1000000042e4257e100000001ac2073a100000005045586c100000001ac2073a100000001ac149f81000000000000000,0x8400,5⟩,
  ⟨⟨[0,0,1,7,5,15,0],⟨[],[0]⟩⟩,[(47756,.height 7),(6283,.wait 5 6 5),(45960,.nested 6 7)],0x10000002a385e1d61000000239c22ddd10000002393b49e810000001cf4a9f4810000001d1662f1c100000016667bc9210000000fb694a0810000001813e6fc0100000012289e63010000000c3d55ca010000000256c64f410000000066c49801000000283687256100000021cdae31d100000021c53ff2810000001b599794810000001b7b5091c100000014fecbb5210000000e8246d88100000016df9934010000001127b2e7010000000b6fcc9a0100000001893d1f41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,5,15,0],⟨[0],[]⟩⟩,[(26191,.height 6),(48284,.vote 5 6),(7110,.wait 4 5 4),(15913,.nested 5 6),(2502,.slope 4 5)],0x10000001496c2560100000014c0d4dbc10000001161aeac01000000112b22e9310000000e159d23810000000ac9c1e9810000000b7cb3d30100000009308e074100000006e4683b8100000005be586921000000024c1ca4010000000d8fd205410000000b56ba27810000000b90624bc100000009574a6e010000000920beab310000000731473781000000050b7a4f8100000004985de7010000000372466d41000000024c2ef381000000024c2a1681000000000000000,0x300000000,5⟩,
  ⟨⟨[0,0,1,7,5,15,1],⟨[],[0]⟩⟩,[(47272,.height 7),(7810,.wait 5 6 5),(44918,.nested 6 7)],0x10000002773e834c100000023db4f1561000000214e45ac810000001d471685010000001d7101a48100000016d24e4c4100000010339af401000000172fe0f60100000011859553810000000bdb49b10100000002f63443810000000086b26c01000000217d2c2f610000001b2c4cd5010000001b5637f48100000014faddd2410000000e9f83b001000000159bc9b2010000001034d745810000000acde4d90100000001e8cf6b81000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,7,5,15,2],⟨[],[0]⟩⟩,[(3345,.height 5),(35894,.height 7),(29224,.vote 6 7),(10789,.wait 5 6 5),(20748,.nested 6 7)],0x1000000216c00f9610000001d095df4610000001f41f9fac10000001a4af03cc10000001882637f110000001570daaa2100000010ed4e52710000000fc480ba010000000d8aa4f0010000000a27fbb4010000000876a73c710000000362a93c0100000011b7550ac10000000e719feac10000000b48def6210000000876a73c710000000513fdda010000000362a93c010000000362a95ac1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,5,15,3],⟨[],[0]⟩⟩,[(37778,.height 7),(25343,.vote 6 7),(9589,.wait 5 6 5),(22971,.nested 6 7),(4318,.slope 5 6)],0x1000000203ef00ed10000001bd1dedb710000001c7ff8680100000018eb6f3a410000001730311d710000001428077d610000000f576972910000000f43af6e810000000d3d0829c100000009edc6948100000008461e6e71000000034f436a010000000d560347410000000a3a3d3f61000000071140e99100000004f6dfa0c1000000034f3fc081000000034f3b54c1000000000000000,0x20,3⟩,
  ⟨⟨[0,0,1,7,5,15,5],⟨[],[0]⟩⟩,[(36222,.height 7),(17359,.vote 6 7),(11047,.wait 2 3 2),(9058,.wait 5 6 5),(22029,.nested 6 7),(4285,.slope 5 6)],0x10000001eb432d3610000001b7d22a78100000016f9c1988100000014297e63810000001aa113fbf1000000134b2915010000000eaa27aac1000000129015d1410000000cb08a96410000000984677b8100000007ee4c9961000000032c2146010000000f869f86f100000009c6c5430100000006bbd47bc1000000090bb1ff4100000004c2376741000000032c24ef81000000032c1c0181000000000000000,0x8,3⟩,
  ⟨⟨[0,0,1,7,5,15,7],⟨[],[0]⟩⟩,[(31102,.height 7),(25229,.vote 6 7),(13371,.gap 2 3),(8584,.wait 5 6 5),(18892,.nested 6 7),(2821,.slope 5 6)],0x1000000198fe50001000000173f10ef91000000129c394c0100000010a0ef93010000001697200ec100000010c25b93010000000cdb8c56810000000f9426cc010000000aeaa5b001000000082ffc440100000006d2aad60100000002baa96c0100000008925f4f010000000608e4c8810000000417fe220100000002baa96c0100000002baac0c01000000000000000,0x8,3⟩,
  ⟨⟨[0,0,1,7,5,15,15],⟨[],[0]⟩⟩,[(12900,.height 7),(10614,.vote 1 2),(54671,.vote 2 3),(894,.vote 5 6),(8376,.vote 6 7),(4825,.both 5 6),(7720,.nested 6 7)],0x10000000e016b20610000000b1f46486100000009ae33dc61000000083d21706100000007fc5015f100000006d63475b100000005f05308910000000505e05b51000000041ed94a5100000003792f68a100000002e4faa0c1000000012866e801000000030b51c49100000001286198a100000001286198a1000000000000000,0x8800,4⟩,
  ⟨⟨[0,0,1,7,5,15,21],⟨[],[0]⟩⟩,[(22782,.height 6),(22782,.height 7),(44485,.vote 4 5),(9951,.wait 2 3 2)],0x100000025c349c461000000215c23b4510000001dc346ab0100000019c86144010000001e7097604100000016ea2f2a0100000010f952580100000017bdff590100000010f95258010000000cbafdc20100000007a3650e01000000051798b4010000000c9e00ea4100000007a3650e01000000051798b401000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,7,5,15,23],⟨[],[0]⟩⟩,[(19099,.height 6),(24433,.height 7),(53801,.vote 4 5),(2667,.slope 6 7)],0x1000000247cf42e010000001f9f7e4a010000001f9f7e4a010000001ac20866010000001ac208660100000015e49282010000000fb85cd1010000001416a68e010000000f3930aa010000000b6ae47f81000000074c30d60100000004dd75e401000000074c30d60100000004dd75e401000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,1,7,5,15,31],⟨[],[0]⟩⟩,[(12407,.height 6),(22432,.height 7),(42730,.vote 4 5),(17419,.gap 2 3),(5013,.slope 6 7)],0x10000001b41433301000000194ed7fc010000001377c2490100000011855e6501000000194ed0a90100000011855712010000000c0b753c0100000014038c6b010000000c3a12d4010000000855525f0100000005d715b30100000003e4b9220100000003e4c7c801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,15,47],⟨[],[0]⟩⟩,[(33685,.height 7),(15910,.vote 2 3),(18229,.vote 5 6),(16088,.gap 2 3),(16088,.wait 5 6 5)],0x10000001b06d78b01000000190f634401000000137f5eed010000001187eaa60100000018f9cdbd810000001187eb0c010000000f9076c5010000000f3a1d7b0100000009aa19240100000007b2a4dd010000000e53fa76010000000787789e0100000003eee95a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,15,63],⟨[],[0]⟩⟩,[(33409,.height 7),(66591,.vote 2 3)],0x1000000219a8d6b010000001ddeb698010000001a22dfc501000000166708f201000000166708f20100000012ab321f010000000eef5b4c0100000012ab321f010000000eef5b4c010000000b338479010000000b338479010000000777ada601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,5,21],⟨[],[0]⟩⟩,[(3678,.height 4),(53563,.height 6),(28506,.nested 4 5),(14253,.successor 5)],0x10000002f4907f08100000029494c8f5100000027b183a801000000214bd60d0100000026132f8a810000001d49d494810000000d2e011e010000001d49d7058100000015f76059c100000008c95614010000000d2e0c1a8100000008c95d6701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,5,23],⟨[],[0]⟩⟩,[(4842,.height 4),(53474,.height 6),(27790,.nested 4 5),(13895,.successor 5)],0x10000003009cf86210000002a04c18da10000002831b2990100000021ad43750100000026ecdd9d810000001d7d2358810000000d4517c3010000001ef6999841000000161ddb6cc100000008d8ba820100000008d8c1d501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,5,31],⟨[],[0]⟩⟩,[(51703,.height 6),(48297,.vote 4 5)],0x10000002e39e0a8010000002872a493010000002872a4930100000022ab687e0100000022ab687e010000001ce42c69010000001155b43f01000000171cf054010000001155b43f010000000b8e782a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,0],⟨[],[0]⟩⟩,[(34101,.height 6),(33597,.nested 4 5),(32302,.nested 5 6)],0x10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,7,7,0],⟨[0],[]⟩⟩,[(27652,.height 5),(46039,.vote 3 4),(26,.nested 3 4),(26283,.nested 4 5)],0x1000000173fc1e701000000173fc1e701000000136ca2fec1000000136ca2fec10000000f99b3b20100000007f316aa8100000000520ddc01000000004e55b60100000019b25f1c4100000016066b0f0100000016066b0f01000000125a7701c1000000125a7701c10000000eaeb2900100000007566b3e810000000001dc1301000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,7,7,1],⟨[],[0]⟩⟩,[(34372,.height 6),(14915,.vote 4 5),(7511,.vote 4 6),(11648,.vote 5 6),(11270,.nested 4 5),(20285,.nested 5 6)],0x10000001dd4ad51a10000001abebd32a1000000199c8f4f2100000016564234e100000016564234e1000000123e6333a1000000097226a181000000092188d0410000000326108a010000000ecc6c6d010000000bf6f9b4410000000bf6f9b441000000097222f8010000000326058d81000000032617dd01000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,7,7,2],⟨[],[0]⟩⟩,[(27175,.height 6),(18276,.vote 4 5),(22844,.vote 5 6),(6758,.nested 1 2),(8910,.nested 4 5),(16038,.nested 5 6)],0x100000017bc47580100000012a62e8d41000000178bb40a81000000122c2344010000000fc40437010000000eefabdd010000000777d2450100000006393246c1000000027d43a6010000000d96a572810000000975b67f010000000777e0eb01000000027d4af901000000027d4af901000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,3],⟨[],[0]⟩⟩,[(18921,.height 6),(19117,.vote 1 2),(14474,.vote 4 5),(18952,.vote 5 6),(11167,.nested 1 2),(6204,.nested 4 5),(11167,.nested 5 6)],0x10000000f40a192410000000b2de62de1000000119349a0810000000ca719984100000009885fb7c10000000a6644870100000005331af08100000004554a458100000001bbaffc01000000069631a641000000053334930100000001bbbaf88100000001bbbea201000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,7,7,5],⟨[],[0]⟩⟩,[(19306,.height 6),(28947,.vote 2 3),(12156,.vote 4 5),(10475,.vote 5 6),(11393,.gap 2 3),(6330,.nested 4 5),(11393,.nested 5 6)],0x10000000eed3f22c10000000e0ada97c10000000a9c8c66c100000009ba27dbc10000000f74f591410000000a9c7bec01000000054e419f81000000046bed8f4100000001c4c91601000000094435c441000000054e20aa0100000001c4af738100000001c4c1c301000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,7,7,7,0],⟨[],[0]⟩⟩,[(33339,.height 7),(30127,.gap 4 6),(4820,.nested 5 6),(31714,.nested 6 7)],0x10000001b19162a41000000167c69f7c1000000167c69f7c100000011dfbdc54100000011dfbdc5410000000d658b41c100000003e73f7ec100000009e99ebcc100000001c413cfc10000000a845648010000000212b842010000000775d8e601000000005cfbb60100000019482b9c4100000014d9fd44c100000014d9fd44c1000000106bceed41000000106bceed410000000c201a44c100000002feca37c100000008d53cf401000000010cadbd01000000096d6326010000000158c0d60100000006bbe17a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,7,0],⟨[0],[]⟩⟩,[(23595,.height 6),(6801,.vote 3 4),(13889,.vote 4 5),(22209,.vote 5 6),(6394,.nested 3 4),(11510,.nested 4 5),(15602,.nested 5 6)],0x100000015f8a0c90100000015f8a0c90100000012e5f9ba8100000012e5f9ba81000000105361e0010000000ab826710100000008eebe7e81000000055c0f8f0100000008eed9f5c10000000477718ec100000004775f3f4100000001c95cf601000000101c7709810000000dee7e76010000000dee7e76010000000bc085e2810000000bc085e2810000000a129c8301000000055c0f8f01000000047756178100000001c955a301000000055c1e350100000001c964490100000001c955a301000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,7,7,7,1],⟨[],[0]⟩⟩,[(25461,.height 7),(121,.vote 6 7),(25149,.nested 4 5),(25149,.nested 5 6),(24120,.nested 6 7)],0x100000015554469610000001362d932610000001209cf1e610000000fdde239610000000fdde239610000000dc0ada3e100000003e73aeae10000000a2950478100000001b79ff2010000000abc8362810000000201397f8100000007a0430d81000000004cbb8e0100000012098d33610000000eaaf401610000000eaaf401610000000cb41d32e100000003276607e100000009431d9d81000000011e28d60100000009d650b8810000000167c263810000000706cbf181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,7,2],⟨[],[0]⟩⟩,[(10876,.height 4),(26537,.height 7),(17111,.vote 4 5),(5928,.vote 5 6),(15186,.vote 5 7),(8701,.nested 5 6),(15661,.nested 6 7)],0x100000022651b0e410000001dfeb3fc610000001f16be5ac10000001a7855360100000019984cea8100000016182813010000000d2603d4410000000af06b59410000000613c548610000000e9601c301000000074b00e1810000000613d30401000000026e54680100000014b4b13be1000000114d724b210000000e246f5c21000000071230d0410000000613c54861000000026e496b81000000074b048b01000000026e581181000000026e546801000000000000000,0x4,3⟩,
  ⟨⟨[0,0,1,7,7,7,3],⟨[],[0]⟩⟩,[(10687,.height 4),(26077,.height 7),(19603,.vote 4 5),(12497,.vote 5 6),(7196,.vote 6 7),(8550,.nested 5 6),(15390,.nested 6 7)],0x10000002256c3ca810000001e3cc5b2010000001e37e1be010000001a8a2218810000001a28480c0100000016b7afeb010000000e09f5b6010000000bf19c69c1000000072a92e1010000000bf1a5918100000005f8d2c8c100000005f8c9a101000000026383da01000000117039cc010000000e553bbb01000000072aa1870100000005f8d2c8c100000002638b2d01000000072a9a340100000002638b2d01000000026383da01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,7,5],⟨[],[0]⟩⟩,[(10444,.height 4),(25484,.height 7),(20233,.vote 4 5),(13404,.vote 5 6),(7040,.vote 6 7),(8355,.nested 5 6),(15040,.nested 6 7)],0x100000021935f4cf10000001d8d6a75c10000001d94958b010000001990ad030100000019f04d9a4100000016341a01410000000deb57e1a10000000bac1fb7810000000700e37e010000000bac04404100000005d602202100000005d606b40100000002559c4801000000110ab94cc10000000e01ce4f010000000700ee7a8100000005d61903810000000255aaee010000000700cd85010000000255989e8100000002559c4801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,7,7],⟨[],[0]⟩⟩,[(8948,.height 4),(25378,.height 7),(20298,.vote 4 5),(13532,.vote 5 6),(6766,.vote 6 7),(961,.nested 4 5),(8888,.nested 5 6),(15229,.nested 6 7)],0x1000000205ba8c2a10000001c8595a0a10000001c8595a0a100000018af827ea100000018af827ea1000000158cce8d210000000d9c467cc10000000b579bf98100000006ce233e610000000b57ab89e100000005abd37b0100000005abd80ee10000000244bafe010000000d9c44a80100000006ce1b010100000005abca53410000000244b0018100000006ce34a3810000000244bafe010000000244bea781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,7,15],⟨[],[0]⟩⟩,[(11067,.height 6),(6148,.height 7),(32266,.vote 4 5),(28400,.vote 5 6),(17201,.vote 6 7),(4918,.nested 5 6)],0x10000001200a2ca8100000010141c5d8100000010141c5d810000000e2795f0810000000e2795f0810000000c5e3ca401000000083ed5890100000004cf53ba01000000041f6e6e01000000057f181081000000036f715441000000020fafe401000000015fca9801000000041f75c101000000015fd93e01000000015fc34501000000000000000,0xa000000,5⟩,
  ⟨⟨[0,0,1,7,7,7,23],⟨[],[0]⟩⟩,[(19527,.height 6),(27338,.height 7),(29701,.vote 4 5),(15622,.nested 4 5),(7811,.successor 5)],0x10000002668abb241000000212bda2f41000000212bda2f410000001bef08ac410000001bef08ac4100000018016d5ec10000000e8c7acc0100000013a41729810000000ae95c19010000000f46bb7601000000068c040f010000000ae96540c1000000045d580a010000000ae96540c1000000045d580a01000000045d5f5d01000000000000000,0x4000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,7,7,7,31],⟨[],[0]⟩⟩,[(9492,.height 6),(25791,.height 7),(56568,.vote 4 5),(8150,.slope 6 7)],0x10000001c967f280100000018a50abf0100000018a50abf0100000014b396560100000014b396560100000010c221ed010000000b37fb0d010000000b37fb0d01000000074686a40100000009db90b70100000005ea23a10100000005ea23a10100000003f16d160100000003f17bbc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,39],⟨[],[0]⟩⟩,[(28823,.height 4),(6271,.height 5),(37844,.height 7),(18041,.nested 5 6),(9021,.successor 6)],0x10000003a603c2ea100000032397650a100000032397650a10000002a12b072a10000002a12b072a1000000236f0c6a6100000015798da84100000015799e230100000009a9f485010000001cfda12241000000101b1c0d61000000101b29c901000000067143ea01000000101b1c0d61000000067138ed81000000067143ea01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,7,47],⟨[],[0]⟩⟩,[(10984,.height 5),(53001,.height 7),(24010,.nested 5 6),(12005,.successor 6)],0x10000003817f23d8100000030f1521a8100000030f1521a8100000029cab1f78100000029cab1f78100000024a744b3010000001e8b68cc8100000012539eb0010000000dbeb704010000001e8b68cc8100000016e88f83c10000000dbeb704010000000929cf58010000000929d6ab01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,7,55],⟨[],[0]⟩⟩,[(34483,.height 4),(50000,.height 7),(10344,.gap 4 6),(5172,.successor 6)],0x100000043d38509010000003a627110010000003a6271100100000030f15d170100000030f15d1701000000281441fa01000000140a28500100000021662d37010000000f079e3c0100000021662d37010000000f079e3c01000000190ca014810000000a051428010000000a05058201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,7,63],⟨[],[0]⟩⟩,[(69434,.height 7),(20377,.gap 4 6),(10189,.successor 6)],0x10000003e142e70010000003651a8a2010000003651a8a2010000002e8f22d4010000002e8f22d40100000027f01f7d010000001a7c1fab81000000202d99af0100000013dd18ab01000000202d875f8100000013dd0a0501000000186b053b010000000d3e06ae01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,0],⟨[],[0]⟩⟩,[(47331,.height 7),(7876,.wait 5 6 5),(44793,.nested 6 7)],0x10000002a78e05c8100000023ee5754c100000023ee5754c10000001d63ce4d010000001d63ce4d0100000016ee682cc1000000104ebc3d81000000118cd42f410000000be3a0b381000000030f645f01000000009139bc0100000027a2bfb0810000002160d386c10000002160d386c10000001b1ee75d010000001b1ee75d0100000014f21e1ac10000000e9b0f09810000001021c3d9410000000ac12d3b8100000001ecf0e701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,0],⟨[0],[]⟩⟩,[(47034,.height 6),(8440,.gap 4 5),(44526,.nested 5 6)],0x10000002382999a810000002382999a810000001d0278c2010000001d0278c201000000168257e9810000001002371101000000113b7b99810000000bacd329010000000301f56001000000008f82480100000027352f0b0100000020fccf568100000020fccf56810000001ac46fa2010000001ac46fa201000000148c0fed810000000e53b039010000000fd4b5e5810000000a8dce990100000001e2f0d001000000000000000,0x6,5⟩,
  ⟨⟨[0,0,1,7,7,15,1],⟨[],[0]⟩⟩,[(47263,.height 7),(7821,.wait 5 6 5),(44916,.nested 6 7)],0x1000000276b45088100000023cf6aaf81000000214ce361810000001d45f27b810000001d45f27b8100000016d17765e1000000103302138100000011836c59010000000bd9b6dc0100000002f6176ec100000000864be20100000021731536810000001b2cc2f3810000001b2cc2f38100000014fb6dcee10000000ea01e6d810000001033aea4010000000acd1f180100000001e97faac1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,2],⟨[],[0]⟩⟩,[(7488,.height 5),(34801,.height 7),(31120,.vote 6 7),(7701,.wait 5 6 5),(18890,.nested 6 7)],0x1000000249f3259410000001fa1be268100000020f385b5410000001bb28332c10000001aa449f3c100000016862b5da100000011c83c14310000000e39c824810000000aab55310100000008e41cb371000000038e6f4a0100000012b9c88d410000000f3ffdafc10000000bdadd7fa100000008e425db310000000555b1eb81000000038e769d01000000038e7478c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,3],⟨[],[0]⟩⟩,[(4780,.height 5),(35378,.height 7),(30151,.vote 6 7),(9670,.wait 5 6 5),(20021,.nested 6 7)],0x100000022ea593a010000001e558d53610000001e9d2719410000001aaf6cab01000000199105938100000015bd3e8c8100000011299f62010000000dbadfbd410000000a4c292d810000000894d6faa1000000036ebc0e010000000eabda7a010000000b710a62810000000894c93f010000000526099a41000000036eb11181000000036ebcba81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,5],⟨[],[0]⟩⟩,[(37496,.height 7),(26278,.vote 6 7),(13542,.wait 5 6 5),(22684,.nested 6 7)],0x100000020f9bd0d810000001ce402c1010000001c92e2ee8100000018621e068100000019a69d508100000014f7f046c1000000108dd5faa10000000d3e48990100000009eeb49e010000000846e40721000000034f8ca8010000000e103104810000000b094a4ec10000000846f656a100000004f768f501000000034f9b4e01000000034f902a81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,7],⟨[],[0]⟩⟩,[(32050,.height 7),(36985,.vote 6 7),(11575,.wait 5 6 5),(19389,.nested 6 7)],0x10000001c016e8941000000186c795341000000186c79534100000014d7841d4100000014d7841d4100000011ec4d62210000000e26570fb10000000b51e4f641000000087d6b4381000000071326d0d100000002d477de01000000096ee5c82100000007132b64b1000000043eb94b4100000002d47b878100000002d473fc41000000000000000,0x400,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,0],⟨[],[0]⟩⟩,[(34186,.height 8),(5591,.gap 5 7),(27875,.nested 6 7),(32348,.nested 7 8)],0x100000021a94ee2410000001cefde2f410000001cefde2f4100000018366d7c4100000018366d7c41000000137cfcc9410000000f8aecbc810000000f74ee3e410000000c22d3e68100000004894a0a0100000002611c9e010000000b8520ce81000000089c1e2681000000021243120100000000692bd4010000001f66ddd4410000001ae2030b410000001ae2030b41000000165d284241000000165d28424100000011d84d79410000000e1ad356810000000e04d4d8410000000ae7506a8100000003825c7801000000018ec4f6010000000a499d528100000007c9c67e81000000013feb6a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,0],⟨[0],[]⟩⟩,[(29031,.height 7),(4975,.vote 5 6),(26125,.vote 5 7),(3669,.vote 6 7),(8960,.gap 4 6),(7168,.nested 5 6),(20071,.nested 6 7)],0x10000001ac50a20c10000001ac50a20c100000016f6e5a28100000016f6e5a2810000001328c124410000000fdac876410000000d738f35610000000ad908b72100000009a0a65141000000059f3f92210000000a037a000100000006021600010000000501bd00010000000200b20001000000148fb49f0100000011c1e920c100000011c1e920c10000000ef41da2810000000ef41da2810000000c2652244100000009d8b27641000000077179356100000005d74bb7210000000501cabba10000000200bcfc810000000501bd00010000000200b200010000000200b20001000000000000000,0x4400,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,1],⟨[],[0]⟩⟩,[(33633,.height 8),(6839,.gap 5 7),(27600,.nested 6 7),(31929,.nested 7 8)],0x10000001efc98ef210000001c6ad925210000001aa219a7a100000017c439f36100000017c439f361000000131d9ac1a10000000f3c64abe10000000e6a697bc10000000b4cddbb01000000046454106100000001fc21c9810000000be9473c0100000008791cf801000000024a568a01000000006180f0010000001a83547521000000160d75bb61000000160d75bb6100000011979701a10000000de72163e10000000d152633c10000000a285aeb01000000037091b86100000001391fe9810000000ac4c46c0100000007b61b1801000000018754aa01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,2],⟨[],[0]⟩⟩,[(33583,.height 8),(6846,.gap 5 7),(27636,.nested 6 7),(31934,.nested 7 8)],0x10000001e522252c10000001a1f1ca2810000001c5a22e2c100000017b4e8bf4100000015ec16f241000000130fae9bc10000000f301f7f410000000e5d7cc4810000000b41cb4201000000045a552a4100000001f3bc21010000000be3368001000000087564d201000000024471c001000000005e5b46010000001a825a84c1000000160c4e044100000011964183c10000000de5e00a410000000d133d4f810000000a26b97001000000036e70fb4100000001370595010000000ac824ae0100000007b8ae46010000000187bb3401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,3],⟨[],[0]⟩⟩,[(32260,.height 8),(6200,.vote 6 7),(6478,.gap 5 7),(24303,.nested 6 7),(30759,.nested 7 8)],0x10000001d64cf036100000019a52cd0810000001a132d8521000000175437a261000000159c34cfe100000012dd3eed210000000f141a57210000000e49428b810000000b39743f8100000004ca80ae210000000262872a810000000ab14c4a8100000007760fd481000000021e7330010000000055e34e0100000015d1b8c3610000001185b1b5210000000de77ec6210000000d1ca6fa810000000a37ca558100000003f3c86b2100000001b6c08e8100000009afa2608100000006ca4938810000000172ac9401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,5],⟨[],[0]⟩⟩,[(32143,.height 8),(6576,.vote 6 7),(6458,.gap 5 7),(24121,.nested 6 7),(30702,.nested 7 8)],0x10000001d0479740100000019917498c10000001923a81381000000158c09b68100000017433bcb8100000012d00464010000000f0953db410000000e3f064e410000000b3119938100000004c9d74ec1000000026324a3010000000a97b11d8100000007622d7f810000000216706801000000005274660100000015d0300081000000118632cc010000000de8bc76410000000d1e6ee9410000000a39bc618100000003fbb44fc100000001be3bd70100000009a053eb8100000006bd44b3810000000171879c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,7],⟨[],[0]⟩⟩,[(14053,.height 5),(34289,.height 8),(20181,.vote 7 8),(11242,.nested 6 7),(20236,.nested 7 8)],0x10000002c6220123100000026fb0cb03100000026fb0cb0310000002193f94e310000002193f94e310000001cbda32531000000178ed9b48100000013c9e7f2c10000000fb48f4e410000000fb4987601000000096c5b7a010000000e227e3a8100000007da43134100000007da4c3b0100000003241e7e0100000011bf386c310000000e227e3a810000000a5d8c78c100000007da43134100000007da4c3b0100000003241e7e0100000007da4313410000000324172b0100000003241e7e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,15],⟨[],[0]⟩⟩,[(3348,.height 5),(29530,.height 8),(16578,.vote 6 7),(11533,.vote 7 8),(6650,.both 5 6),(13318,.nested 6 7),(19044,.nested 7 8)],0x100000020f3a350c10000001d46fda6c10000001d46fda6c1000000199a57fcc1000000199a57fcc100000015fbae37e100000013ec55bae10000000fa95c0ea10000000e10366b410000000bb832145100000007081932010000000a8c26e44100000005dc0dd31100000005dc16fad100000002580384010000000bb8496ce100000007082bdf4100000005dc294a510000000258122a0100000005dc1c03e10000000258078b4100000002580ede41000000000000000,0x4,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,23],⟨[],[0]⟩⟩,[(22672,.height 8),(8882,.vote 5 6),(27996,.vote 6 7),(29432,.vote 7 8),(3559,.nested 6 7),(7459,.both 7 8)],0x10000001aeec2f52100000018661c452100000018661c452100000015dd75952100000015dd7595210000001354cee52100000011650398410000000ffc6917a10000000d8d3720e1000000098e73d151000000080a42b0a100000007a5d383b10000000582fbf5e100000005296d6c710000000385dd7ce100000003a7e1e29100000002fb9eaa4100000000fe87b6e100000000fe8f3c81000000000000000,0x2800,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31],⟨[],[0]⟩⟩,[(17452,.height 8),(10487,.vote 5 6),(38989,.vote 6 7),(24368,.vote 7 8),(2811,.nested 6 7),(5892,.both 7 8)],0x10000001515a8a8c100000013225a64c100000013225a64c1000000112f0c20c1000000112f0c20c10000000f3bbddcc10000000df6f62a810000000c2c6054410000000a65f4d701000000074b2333c1000000062592c18100000005e33d1d8100000004405d838100000003ec97bf4100000002ae3f9e81000000025b35fb8100000000c913848100000000c90ef281000000000000000,0xc800000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47],⟨[],[0]⟩⟩,[(8,.height 7),(38339,.height 8),(46858,.vote 5 6),(14787,.vote 7 8),(8,.both 5 6)],0x10000002ad9cf79810000002690b1a8810000002690b1a881000000224793d781000000224793d7810000001dfe7a550100000019b573a2c100000015a60b1101000000115d2c26810000000d329be0810000000d31616001000000156c14c4010000000cda3d18010000000892c20c010000000891c6720100000000012fbc41000000000075300100000000007dcd01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,0],⟨[],[0]⟩⟩,[(50296,.height 9),(4900,.nested 7 9),(44804,.nested 8 9)],0x100000039b6269e0100000032b3a8f80100000032b3a8f8010000002bb12b52010000002bb12b520100000024aeadac010000001dac3006010000001dac30060100000016a9b2600100000016a9b260010000000fa734ba01000000196ee31c01000000131ba24d01000000131ba24d010000000cc8617e0100000001a2396e010000000021dfe00100000038eae75e0100000031f959a80100000031f959a8010000002b07cbf2010000002b07cbf20100000024163e3c010000001d24b086010000001d24b08601000000163322d001000000163322d0010000000f41951a010000001909437c0100000012c6f29d0100000012c6f29d010000000c84a1be01000000015e79ae01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,0],⟨[0],[]⟩⟩,[(47546,.height 8),(5137,.wait 6 7 6),(47316,.nested 7 8)],0x10000002ff3b939c10000002ff3b939c10000002950fdbcc10000002950fdbcc100000022ae423fc10000001c1de855410000001c0255f981000000156d63aa61000000156d63aa610000000ebcdeff81000000184c350c01000000123c721201000000123c7212010000000c2caf1801000000015bd5a9c1000000000d29240100000036477ddec10000002fab56f3c10000002fab56f3c1000000290f3008c1000000290f3008c10000002273091dc10000001be943c5410000001bcdb16981000000153f53ac61000000153f53ac610000000e956393810000001824b9a001000000121b8b3801000000121b8b38010000000c125cd00100000001418361c1000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,1],⟨[],[0]⟩⟩,[(47807,.height 9),(6344,.wait 7 8 7),(45849,.nested 8 9)],0x1000000349affbc4100000030f87ad8410000002e689acac10000002a58c5e4810000002a58c5e48100000023b910f0c10000001d300f31010000001d0e026301000000167f53d641000000167f53d6410000000fce987b810000001818da1301000000122ea5f741000000122ea5f7410000000c4471db81000000026d21c601000000007009a4010000002e9045d241000000282895b081000000282895b08100000021c0e58ec10000001b6fe8a1010000001b4ddbd30100000014f732184100000014f73218410000000e7e7b8f8100000016c8bd270100000011168ddd4100000011168ddd410000000b645e9381000000018d0e7e01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,5,7,15,13,0,0,0,0,0,0] [0,0,1,7,7,15,15,63,1,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.all validated2)) (Vetted.join (Vetted.all validated3) (Vetted.all validated4))) (Vetted.join (Vetted.join (Vetted.all validated5) (Vetted.all validated6)) (Vetted.join (Vetted.all validated7) (Vetted.all validated8))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,5,7,15,13],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,15,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,15,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,15,31],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,15,47],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,15,63],false⟩ [⟨[0,1,2],[3]⟩]],.leaf ⟨[0,0,1,5,7,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,7,31],false⟩ [⟨[0,1,2],[3]⟩]],.split [.leaf ⟨[0,0,1,5,13,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,13,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,13,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,13,13],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,13,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,13,29],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,13,31],false⟩ [⟨[0,1,2],[3]⟩]],.split [.leaf ⟨[0,0,1,5,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,5,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,15,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,15,13],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,15,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,5,15,31],false⟩ [⟨[0,1,2],[3]⟩]]],.split [.split [.leaf ⟨[0,0,1,7,3,3],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,7,3,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,19],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,5,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,7,3,7],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,7,3,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,15,7],false⟩ [⟨[0,1,2],[5]⟩],.split [.leaf ⟨[0,0,1,7,3,15,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,3,15,15,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,19],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,63],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,79],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,95],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,111],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,15,127],false⟩ [⟨[0,1,2],[5]⟩]],.leaf ⟨[0,0,1,7,3,15,19],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,15,63],false⟩ [⟨[0,1,2],[5]⟩]],.leaf ⟨[0,0,1,7,3,19],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,3,31],false⟩ [⟨[0,1,2],[5]⟩]],.split [.split [.leaf ⟨[0,0,1,7,5,3,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,35],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,3,63],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,7,5,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,7],false⟩ [⟨[0,1,2],[3]⟩],.split [.leaf ⟨[0,0,1,7,5,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,7],false⟩ [⟨[0,1,2],[3]⟩],.split [.leaf ⟨[0,0,1,7,5,15,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,5,15,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,21],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,31],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,47],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,63],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,79],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,95],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,111],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,15,127],false⟩ [⟨[0,1,2],[3]⟩]],.leaf ⟨[0,0,1,7,5,15,21],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,31],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,47],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,15,63],false⟩ [⟨[0,1,2],[3]⟩]],.leaf ⟨[0,0,1,7,5,21],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,5,31],false⟩ [⟨[0,1,2],[3]⟩]],.split [.split [.leaf ⟨[0,0,1,7,7,3,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,7,3,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,35],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,39],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,55],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,3,63],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,7,7,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,7,5,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,31],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,37],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,39],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,47],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,55],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,5,63],false⟩ [⟨[0,1,2],[3]⟩]],.split [.leaf ⟨[0,0,1,7,7,7,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,7,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,7,7],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,7,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,7,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,7,15,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,39],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,55],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,15,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,7,23],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,7,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,7,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,7,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,39],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,55],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,31,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,7,39],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,55],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,7,63],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.split [.leaf ⟨[0,0,1,7,7,15,3,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,7,15,3,7],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,15],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,23],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,31],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,47],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,63],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,67],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,71],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,79],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,87],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,95],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,111],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,3,127],false⟩ [⟨[0,1,2],[5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,7,7,15,5,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,7],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,15],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,23],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,31],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,47],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,63],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,69],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,71],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,79],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,87],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,95],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,111],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,5,127],false⟩ [⟨[0,1,2],[3]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,7,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,7,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,7,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,71],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,87],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,7,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,15],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,23,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,151],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,47],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,31,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,15,31,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,239],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,5,7,15,13,0,0,0,0,0,0] [0,0,1,7,7,15,15,63,1,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,5,7,15,13],⟨[0,1,2],[3]⟩⟩,[(7705,.height 4),(56598,.vote 1 2),(1793,.vote 5 6),(13870,.wait 1 2 1),(6164,.nested 5 6),(13870,.late 3 7)],0x10000000957acfb610000000fc6a6f2410000000a080eca610000000d5f3a8941000000080d02688100000005fbf69e01000000049b3a5301000000044e47d68100000001b8f0dc010000000895fc0241000000044e35870100000001b8e2360100000001b8e23601000000000000000,0x2,5⟩,
  ⟨⟨[0,0,1,5,7,15,15],⟨[0,1,2],[3]⟩⟩,[(49628,.vote 1 2),(3255,.vote 5 6),(11909,.gap 1 2),(5492,.both 4 5),(10175,.nested 5 6),(1734,.late 3 5),(17805,.late 3 7)],0x1000000094cfa1bd10000000de0a62ab100000009d2f2f3110000000b849944e100000008385c39c100000005db269a4100000004cf32fcc1000000044374c1a100000001b497940100000004437c4ce100000001b49d9d0100000001b492a081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,15,23],⟨[0,1,2],[3]⟩⟩,[(60661,.vote 1 2),(6474,.vote 3 4),(5413,.vote 5 6),(9150,.gap 1 2),(9150,.late 3 6),(9150,.late 3 7)],0x100000009340d6a010000000c6e75a7e100000009340d6a010000000a26530b8100000007287c36010000000806f556010000000605380081000000031159ce01000000020b913401000000031159ce01000000020b913401000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,5,7,15,31],⟨[0,1,2],[3]⟩⟩,[(61818,.vote 1 2),(8176,.vote 5 6),(10002,.gap 1 2),(10002,.late 3 6),(10002,.late 3 7)],0x10000000a0f6f86010000000d96cb25210000000a0f6f86010000000b1844488100000007d31dda0100000008f146b00100000006b4f50401000000035a7a8201000000023c51ac01000000023c51ac01000000000000000,0x42,5⟩,
  ⟨⟨[0,0,1,5,7,15,47],⟨[0,1,2],[3]⟩⟩,[(39130,.vote 1 2),(1349,.vote 4 5),(8963,.wait 1 2 1),(4482,.successor 3),(13445,.wait 4 5 4),(8963,.successor 5),(23669,.late 3 7)],0x10000000d25e9656100000010ec640dc10000000d25ea6dc10000000d07a983210000000b421528210000000692f0850100000004ee2b3c010000000837b862f100000003497bec0100000003497dfcc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,15,63],⟨[0,1,2],[3]⟩⟩,[(64629,.vote 1 2),(5972,.both 1 2),(3689,.successor 2),(1844,.successor 3),(23865,.late 3 7)],0x10000000f2da345810000000f230b5cc10000000cb7962d010000000c9d4401210000000a273d46010000000adfe3c8010000000796d5b9010000000800597101000000055590f601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,23],⟨[0,1,2],[3]⟩⟩,[(36535,.vote 1 2),(10241,.vote 3 4),(11102,.both 1 2),(4472,.successor 2),(12550,.both 3 4),(5814,.successor 4),(19287,.late 3 6)],0x10000000a0a5592410000000b0be9d6e1000000098a629c410000000605ec980100000004846bd2c100000007874977b10000000302ee66010000000302e5f9c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,7,31],⟨[0,1,2],[3]⟩⟩,[(59646,.vote 1 2),(15246,.vote 3 4),(4239,.both 1 2),(2618,.successor 2),(1309,.successor 3),(16941,.late 3 6)],0x10000000a7b62c6610000000a7b5ed90100000008bc2cf00100000006fceb9c81000000053db4900100000005d3822c01000000037e786001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,13,3],⟨[0,1,2],[]⟩⟩,[(2294,.height 4),(8541,.height 5),(53647,.vote 1 2),(35518,.vote 4 5)],0x100000006c0aff201000000067f0e3001000000058ab2090100000005491047010000000454b4200100000002dd14750100000001e8b84e01000000010687080100000000c4e546010000000083438401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,13,5],⟨[0,1,2],[3]⟩⟩,[(29606,.height 5),(19444,.vote 1 2),(21432,.vote 4 5),(15322,.both 1 2),(1037,.successor 2),(13158,.nested 4 5)],0x10000000e96e7424100000017036d92e10000000e794495810000001261c967110000000b07752d010000000930eaced100000003ad2980010000000c412b3de10000000583b343810000000930e1a71100000003ad222d0100000003ad2bf241000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,5,13,7],⟨[0,1,2],[3]⟩⟩,[(10685,.height 4),(39614,.vote 1 2),(22576,.vote 4 5),(12603,.wait 1 2 1),(1918,.late 3 5),(12603,.late 3 6)],0x10000000b4499080100000010edef61510000000b449908010000000d534b1411000000087372c601000000066f4f79e100000002d12642010000000439b9630100000002d1264201000000000000000,0x42,4⟩,
  ⟨⟨[0,0,1,5,13,13],⟨[0,1,2],[3]⟩⟩,[(15839,.height 4),(15839,.height 5),(43636,.vote 1 2),(7591,.vote 4 5),(17095,.both 1 2)],0x10000000da9e663e1000000170df5a6a10000000da9df5281000000120bd5d6910000000a1f8eb881000000098d7e6eb1000000038a509a01000000098d7e6eb1000000038a509a01000000041a148b61000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,5,13,15],⟨[0,1,2],[3]⟩⟩,[(3699,.height 4),(44790,.vote 1 2),(11927,.vote 4 5),(14428,.wait 1 2 1),(10729,.late 3 5),(14428,.late 3 6)],0x10000000ce64ea001000000129cc45e310000000ce64ea0010000000e6f87932100000009acbaf80100000006daaf4821000000033993a801000000033993a801000000000000000,0x122,4⟩,
  ⟨⟨[0,0,1,5,13,29],⟨[0,1,2],[3]⟩⟩,[(45742,.vote 1 2),(28087,.both 1 2),(26171,.late 3 6)],0x100000008cec4226100000016b78b2c410000000bb30884010000001279f0126100000008c64663010000000dc5a3525100000005d9844201000000052afe6641000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,5,13,31],⟨[0,1,2],[3]⟩⟩,[(78968,.vote 1 2),(21032,.late 3 6)],0x10000000bc0a6d80100000009dbb79d810000000966ebe00100000007d2cf2f41000000070d30e80100000005c9e6c10100000004b375f001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,15,3],⟨[0,1,2],[]⟩⟩,[(12737,.height 5),(48056,.vote 1 2),(33545,.vote 4 5),(5661,.nested 4 5)],0x100000007e87d0b010000000783430aa1000000065396de4100000006029baac100000004beb0b1810000000194e458010000000329d00301000000025f5c02410000000194e80181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,15,5],⟨[0,1,2],[3]⟩⟩,[(25991,.height 5),(35133,.vote 1 2),(15773,.vote 4 5),(11551,.wait 1 2 1),(11551,.nested 4 5)],0x10000000ce8fb708100000013aadcdfd10000000ce8f248c10000000fbbe5bb0100000009aeb80081000000033a43700100000009fc128fd100000004d749b0c100000007aa3d2301000000033a312081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,15,7],⟨[0,1,2],[3]⟩⟩,[(41573,.vote 1 2),(19361,.vote 4 5),(9192,.wait 1 2 1),(9192,.nested 4 5),(20682,.late 3 6)],0x10000000a45da30010000000d74b212510000000a45da30010000000ac3c1a84100000007b463a4010000000291768c0100000003da31d2010000000291768c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,15,13],⟨[0,1,2],[3]⟩⟩,[(12626,.height 4),(56257,.vote 1 2),(5864,.vote 4 5),(12626,.wait 1 2 1),(12626,.late 3 6)],0x10000000adc48ee0100000010db7382410000000adc48ee010000000d6f45cf310000000809d1c20100000002d2772c01000000068fda4cc100000002d2772c01000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,5,15,15],⟨[0,1,2],[3]⟩⟩,[(60936,.vote 1 2),(24401,.vote 4 5),(61,.nested 4 5),(14602,.late 3 6)],0x100000009c78b97c100000008aefaef910000000825c759c1000000074553a001000000068472cd8100000003400aee0100000000045cf181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,15,31],⟨[0,1,2],[3]⟩⟩,[(82816,.vote 1 2),(17184,.late 3 6)],0x1000000099a30e001000000085003d10100000007ae8d800100000006a669740100000005c2ea200100000003d746c001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,3,3],⟨[0,1,2],[5]⟩⟩,[(8415,.height 5),(60028,.vote 0 1),(13994,.vote 3 4),(9837,.vote 4 5),(2759,.nested 3 4),(4967,.nested 4 5)],0x100000005c8092901000000055983b40100000004a0052181000000024ffd12810000000291bb844100000001ed4b43a100000000c54bd00100000003157fd101000000025021b18100000000c565728100000001280232c100000000c556cc81000000000000000,0x38e8,7⟩,
  ⟨⟨[0,0,1,7,3,5,3],⟨[0,1,2],[]⟩⟩,[(10944,.height 6),(27255,.vote 3 4),(26106,.vote 4 5),(21068,.vote 5 6),(2410,.nested 3 4),(5051,.both 4 5),(7165,.both 5 6)],0x1000000092df3abc1000000090b79fcc100000007e39a944100000004e8276f41000000050afd21e10000000416d26851000000029914b541000000048c0a855100000003ba56c051000000020b6a4fc1000000020b6eeaa100000000f65eb72100000004d94973b1000000040a1fb7c100000002050b49e10000000227e0fc8100000001aee59e8100000000ac574701000000020519e2c100000000ac5cbbe100000000ac606b01000000000000000,0x10ccc00000,7⟩,
  ⟨⟨[0,0,1,7,3,5,5],⟨[0,1,2],[]⟩⟩,[(11206,.height 6),(28573,.vote 3 4),(25545,.vote 4 5),(18736,.vote 5 6),(2822,.nested 3 4),(5914,.both 4 5),(7205,.nested 5 6)],0x1000000096fe44f8100000009ae975601000000084ea2a0c1000000050c3d87c100000004f146f6910000000434eb72f10000000293b0cbc100000004dabccb210000000412f9cb61000000021a6beb51000000021a7af3c100000000e4f0660100000005a85d8b0100000004bae108c1000000025d6c55c100000001f89273f100000000c9cfffc100000002e6058be1000000025d71098100000000c9cc564100000000c9d85d01000000000000000,0x46660000,7⟩,
  ⟨⟨[0,0,1,7,3,5,7],⟨[0,1,2],[]⟩⟩,[(9828,.height 6),(28161,.vote 3 4),(28340,.vote 4 5),(23482,.vote 5 6),(1679,.nested 3 4),(3518,.both 4 5),(4991,.both 5 6)],0x100000008879ea7c100000008849795a100000007776b80e100000004e577602100000004e8cea5f100000004149e947100000002cb9aa7e1000000040784a9a1000000033661ce71000000020a3cd661000000020a5263910000000129c41a6100000002d05b176100000001682b1101000000012c3452810000000078127321000000016823be010000000078062ac10000000078176881000000000000000,0x2199800000,7⟩,
  ⟨⟨[0,0,1,7,3,5,15],⟨[0,1,2],[]⟩⟩,[(3996,.height 6),(43560,.vote 0 1),(17204,.vote 3 4),(20550,.vote 4 5),(12881,.vote 5 6),(632,.both 4 5),(1178,.both 5 6)],0x100000003c5e8756100000003cadcc3a100000003560f0881000000026722ac410000000218e37dc100000001bc73326100000001734201c100000001b6c71521000000015566c0a100000000f3d8204100000000f459192100000000a6339a41000000007487dd810000000026dacd410000000026d24301000000000000000,0x700d32680e04dac9b840300000,8⟩,
  ⟨⟨[0,0,1,7,3,5,19],⟨[0,1,2],[]⟩⟩,[(25422,.height 6),(50998,.vote 3 4),(276,.vote 4 5),(8474,.nested 3 4),(4237,.successor 4),(10593,.slope 5 6)],0x10000000e349a75810000000cc8f050810000000aa7711901000000038d1e6001000000091362608100000005eb3bc7c1000000012f02cd01000000093bbbf78100000008494e3301000000038d1e600100000005eb3bc7c1000000025e14400100000008496d53c100000005eb4e1741000000025e22e601000000025e1b9301000000000000000,0x783960000,7⟩,
  ⟨⟨[0,0,1,7,3,5,23],⟨[0,1,2],[]⟩⟩,[(24863,.height 6),(52154,.vote 3 4),(192,.vote 4 5),(8288,.nested 3 4),(4144,.successor 4),(10360,.slope 5 6)],0x10000000de4a6ee010000000c80f83e010000000a6b79890100000003791ebf0100000009431d9d8100000005c9f0388100000001285842010000000907c38601000000081aabb90100000003791ebf0100000005c9f038810000000250bf2a0100000005ca0288010000000250cdd0010000000250cdd001000000000000000,0x1e0e4e0000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,7,3,5,31],⟨[0,1,2],[]⟩⟩,[(4627,.height 5),(12503,.height 6),(67094,.vote 3 4),(11839,.vote 4 5),(3938,.slope 5 6)],0x10000000b335134010000000b3351340100000009493956010000000575099a01000000075f2178010000000575099a01000000038af1bc0100000005be479a0100000004c93bab0100000002df23cd0100000002df23cd0100000001ea17de0100000001ea17de01000000000000000,0xe074e000000,7⟩,
  ⟨⟨[0,0,1,7,3,5,37],⟨[0,1,2],[]⟩⟩,[(31081,.height 6),(12004,.vote 3 5),(13995,.nested 3 4),(29332,.both 4 5),(13588,.successor 5)],0x100000016498441810000001a1b30694100000015814c7e810000000d088290010000000e137c5a810000000daf62068100000005dd6e3d81000000158cb1f7f100000011985d5a8100000009c662ffa100000009c67286a100000003e8f51e010000000c6bdacec100000009c670bb4100000003e8f3ae8100000003e9001a81000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,7,3,5,39],⟨[0,1,2],[]⟩⟩,[(31013,.height 6),(12198,.vote 3 5),(13964,.nested 3 4),(29267,.both 4 5),(13558,.successor 5)],0x1000000163d14e0310000001a0c920e4100000015754326410000000d0135d0010000000e0ba893510000000da7c150c100000005da2e89e10000001625c0e6e1000000118e72e85100000009c0e5291100000009c0f5310100000003e6c87a0100000009c0e5291100000003e6bba6e100000003e6c87a01000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,7,3,5,47],⟨[0,1,2],[]⟩⟩,[(24405,.height 6),(10336,.vote 3 4),(29329,.vote 3 5),(4954,.successor 2),(3963,.nested 3 4),(18460,.both 4 5),(8552,.successor 5)],0x10000001407237c4100000013cfcc5f0100000010caf8be410000000bcfd7e8010000000aa165580100000008dbde44810000000550b8628100000011d4bde0810000000e4234008100000008dbd907e1000000066c213781000000038b1dae01000000038b298b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,3,5,55],⟨[0,1,2],[]⟩⟩,[(36007,.height 6),(14928,.vote 3 4),(21348,.nested 3 4),(801,.successor 4),(18395,.both 4 5),(8521,.successor 5)],0x10000001b9db5e4710000001c26111e7100000017dbb85c710000000beddc4cb100000017a3a7f34100000013e1b1fb3100000008f25628e1000000192abd88d100000014e05db0c100000008f27374e10000000ee951e30100000005f6ed8e0100000005f6ed8e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,3,5,63],⟨[0,1,2],[]⟩⟩,[(28593,.height 6),(71407,.vote 3 4)],0x1000000165e5db501000000165e5db501000000132c5052010000000cc8358c010000000ffa42ef010000000cc8358c010000000996282901000000132c5052010000000ffa42ef010000000996282901000000099628290100000006641ac601000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,7,3,7],⟨[0,1,2],[5]⟩⟩,[(55432,.vote 0 1),(18508,.vote 3 4),(17869,.vote 4 5),(632,.nested 3 4),(1325,.both 4 5),(6233,.late 5 6)],0x10000000439ed5441000000048b1f858100000003e2e377a1000000026a0c276100000001b93e87310000000178d1a321000000011e691b210000000087a82641000000002d39f121000000002d344401000000000000000,0x1870c50,7⟩,
  ⟨⟨[0,0,1,7,3,15,3],⟨[0,1,2],[5]⟩⟩,[(8699,.height 6),(30233,.vote 0 1),(22205,.vote 3 4),(13844,.vote 4 5),(11353,.vote 5 6),(5262,.nested 0 1),(3142,.wait 4 5 4),(5262,.nested 5 6)],0x10000000810a8f6c100000006876daf4100000006e9b5fc01000000049bd0068100000003d7297401000000031289c281000000024dea110100000001eba590a100000000c4aaae01000000049ba8e7c100000003d70b4401000000024dcffc810000000189296a010000000126df0f8100000000c494b50100000000c4a69281000000000000000,0x604000,5⟩,
  ⟨⟨[0,0,1,7,3,15,5],⟨[0,1,2],[]⟩⟩,[(3867,.height 6),(42957,.vote 0 1),(20265,.vote 3 4),(13418,.vote 4 5),(17980,.vote 5 6),(569,.both 4 5),(944,.nested 5 6)],0x100000003b9ad10d100000003c4c97a31000000035098848100000002636d5be1000000022f61d15100000001d7c70f510000000173dd94a100000000ed288b4100000000a741620100000000d423413100000000b392fc81000000006da935e10000000035a39a5100000000255ad0a10000000022f394a1000000000000000,0x11f7efeff7fbbe38c6206cfbe7cf18c3c808e4000,21⟩,
  ⟨⟨[0,0,1,7,3,15,7],⟨[0,1,2],[5]⟩⟩,[(630,.height 6),(20127,.vote 0 1),(29567,.vote 3 4),(15756,.vote 4 5),(10981,.vote 5 6),(5487,.nested 0 1),(58,.successor 2),(3311,.wait 4 5 4),(5546,.nested 5 6),(8537,.late 5 7)],0x100000007aed4a4c100000006dfada6e10000000745970b8100000004db42fa41000000033b21c2a10000000339815881000000026d9d4d01000000020607735100000000cf31fe01000000040c20af81000000026dad00410000000136d5f98100000000cf39510100000000cf3a5e41000000000000000,0xc04000c4000,6⟩,
  ⟨⟨[0,0,1,7,3,15,15,3],⟨[0,1,2],[5]⟩⟩,[(32528,.vote 0 1),(1683,.vote 3 4),(9725,.vote 5 6),(22205,.vote 6 7),(6295,.nested 0 1),(882,.successor 2),(3356,.both 4 5),(5369,.nested 5 6),(7177,.nested 6 7),(10780,.late 5 8)],0x100000008cb5c72310000000755e4bf4100000007dd4da8c100000006d8324ae1000000062a637d81000000057ca70f4100000004d4d812010000000406bfc0c1000000026a73f981000000039f9f48c1000000020355f3c1000000020363af6100000000ce2a5201000000051e663f0100000004a4a460c100000004069e2be100000002f1ba358100000002ab12f041000000026a591c01000000020355f3c100000000ce1f558100000002034fd62100000000ce1a710100000000ce256d81000000000000000,0x36000000000c400000000,6⟩,
  ⟨⟨[0,0,1,7,3,15,15,5],⟨[0,1,2],[]⟩⟩,[(4412,.height 7),(28927,.vote 0 1),(25382,.vote 3 4),(15119,.vote 4 5),(10761,.vote 5 6),(8890,.vote 6 7),(1373,.both 4 5),(2197,.nested 5 6),(2937,.nested 6 7)],0x100000004e411b55100000005084f11b10000000477f5ef81000000034bb728e100000002958f1f5100000002539ea11100000001fa4479a100000001a5dea2c100000000fd28598100000001a5cdcef100000000d2f0d54100000000d2ec4161000000005466720100000003381b9eb100000002d1f5b58100000001fa1d60e1000000012c38121100000000fd1123a100000000d2de85c100000000545b758100000000fd0b006100000000545a38a10000000054568f21000000000000000,0x4000f8a20118021000000002200000000000000,9⟩,
  ⟨⟨[0,0,1,7,3,15,15,7],⟨[0,1,2],[5]⟩⟩,[(926,.height 7),(21395,.vote 0 1),(1367,.vote 3 4),(16953,.vote 5 6),(18312,.vote 6 7),(8897,.nested 0 1),(4160,.both 4 5),(6656,.nested 5 6),(8897,.nested 6 7),(12437,.late 5 8)],0x100000009d88a9c41000000092cee89c100000009f4167f81000000087c0114c10000000714405621000000070bc2c4c100000005fd2e0b0100000004fda97b6100000002fe98c781000000047deb1a01000000027ed96901000000027ed9690100000000ff8bec0100000005f5e6cf8100000004fd975ac1000000038d590ac100000002fe8a4701000000027ecbad6100000000ff80ef81000000027ed5040100000000ff88680100000000ff886801000000000000000,0x590000005c80800000,6⟩,
  ⟨⟨[0,0,1,7,3,15,15,15],⟨[0,1,2],[5]⟩⟩,[(63152,.vote 0 1),(1202,.vote 4 5),(9147,.vote 5 6),(4706,.vote 6 7),(4619,.nested 0 1),(2160,.both 4 5),(3456,.nested 5 6),(4619,.nested 6 7),(6938,.late 5 8)],0x100000004afe5784100000004a597c44100000004ebf04341000000049b45ad410000000384767601000000036668c7c1000000031c02390100000002975d59a1000000018e02de810000000288aaca01000000014bb7ec01000000014bb7ec010000000084b1ba0100000002cad7a241000000018ded0b01000000014ba108a100000000849f6a81000000017f4918010000000084ae36010000000084ae3601000000000000000,0xc80100010000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,7,3,15,15,19],⟨[0,1,2],[5]⟩⟩,[(1645,.height 5),(54213,.vote 3 4),(16743,.vote 4 5),(2964,.vote 5 6),(7297,.nested 0 1),(37,.successor 4),(1830,.nested 5 6),(995,.both 6 7),(9584,.late 5 8),(4694,.slope 6 7)],0x1000000072bac1a01000000061b561001000000067cab0e0100000003f805c20100000002f5f751b100000002ce09814100000001c576fd8100000000e479b5a1000000000374baa100000003840294f10000000232736951000000015176217100000000e0f0f2e100000003a42bbed10000000365a986d100000002a3042cc100000000e0ff98e100000000e104fb01000000000000000,0x7bb330cc0804000001d430c82000000,7⟩,
  ⟨⟨[0,0,1,7,3,15,15,23],⟨[0,1,2],[5]⟩⟩,[(1641,.height 6),(53752,.vote 3 4),(16242,.vote 4 5),(2836,.vote 5 6),(7173,.nested 0 1),(24,.successor 4),(3220,.nested 5 6),(651,.both 6 7),(9556,.late 5 8),(4904,.slope 6 7)],0x10000000731cd79010000000628e016810000000683a7d581000000040195b781000000036761e2d100000002bbfa434100000001c1dd048100000000db8eb8a0fffffffff54615a100000003993ebbf1000000023fc520d1000000015976d4f100000000e64dbde1000000036848c6d100000002b2ce25c100000000e63f17e100000000e64ff601000000000000000,0xf7530cc0804000003a0c3410000,7⟩,
  ⟨⟨[0,0,1,7,3,15,15,31],⟨[0,1,2],[5]⟩⟩,[(30730,.vote 0 1),(35941,.vote 3 4),(11190,.vote 4 5),(1948,.vote 5 6),(4944,.nested 0 1),(83,.successor 4),(2308,.nested 5 6),(2266,.both 6 7),(7829,.late 5 8),(2761,.slope 6 7)],0x1000000057a05182100000004d2b6f901000000050fff7301000000034b45030100000002d7689351000000027222c03100000001ae8f237100000001097457c100000000645f99c10000000294570121000000019cbdf1d100000000f7a3262100000000a51cd04100000001ef4e5e8100000000a51cd04100000000a514be01000000000000000,0x6a840000000408000,6⟩,
  ⟨⟨[0,0,1,7,3,15,15,47],⟨[0,1,2],[5]⟩⟩,[(37161,.vote 0 1),(22837,.vote 3 4),(18899,.vote 4 5),(6121,.vote 5 6),(2754,.nested 0 1),(571,.successor 2),(2331,.both 4 5),(1166,.successor 5),(2331,.both 6 7),(5828,.late 5 8)],0x100000005a41581710000000514ef05110000000521043f0100000003ea67b72100000002907beb2100000002550242a1000000023ccb758100000002845469710000000165f601b100000001f542819100000000d6d573d10000000165f601b1000000008f2f33e10000000165f601b1000000008f2f33e1000000008f2f33e1000000000000000,0x1000000000140000,6⟩,
  ⟨⟨[0,0,1,7,3,15,15,63],⟨[0,1,2],[5]⟩⟩,[(53490,.vote 0 1),(27155,.vote 3 4),(3098,.vote 4 5),(3065,.vote 5 6),(3275,.nested 0 1),(959,.wait 6 7 6),(6641,.late 5 8),(2317,.slope 6 7)],0x100000004d0522661000000047b013dc1000000047866bcc100000002fc6676c100000002ca388b2100000002724d218100000001b6dfd6a100000001b6dfd6a100000000f64cdb8100000001e15dfb010000000120d1fd010000000120d1fd0100000000c08bfe0100000000c099f841000000000000000,0x18620000000000000,6⟩,
  ⟨⟨[0,0,1,7,3,15,15,79],⟨[0,1,2],[5]⟩⟩,[(7382,.height 4),(1314,.height 7),(26033,.vote 5 6),(3846,.successor 2),(8546,.gap 4 6),(14046,.nested 5 6),(9385,.successor 6),(28635,.late 5 8),(815,.slope 4 5)],0x100000016e14b134100000018c059b6810000001502563f8100000014c8144ec10000000f6548c4610000000d864f51810000000d8652fb010000000d0b2aa901000000060a53600100000011e4cffd010000000a6c5e6ac10000000a6c6792810000000498ae78010000000920c6b8c100000003be03770100000003be0aca01000000000000000,0x102001846004000,7⟩,
  ⟨⟨[0,0,1,7,3,15,15,95],⟨[0,1,2],[5]⟩⟩,[(4595,.height 7),(17735,.vote 5 6),(25312,.nested 5 6),(12656,.successor 6),(39701,.late 5 8)],0x100000021af10b52100000024115278010000001f1e00e0010000001c49d240010000001e25d66d210000001b94c6980100000018c097f8010000000e24e920010000000a9baed8010000001792d9e00100000011ae2368010000000a9baed80100000007127490010000000712749001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,3,15,15,111],⟨[0,1,2],[5]⟩⟩,[(5335,.height 7),(38193,.vote 5 6),(3293,.successor 2),(12685,.wait 4 5 4),(15978,.nested 5 6),(24517,.late 5 8)],0x100000013a7fdfb8100000014f0e165e1000000121b103741000000110069e3b10000000d7431dda10000000be742e0810000000b2ad1e9010000000ca3c056c1000000066ff3000100000012c8fb10a10000000ba33639010000000c3796977100000006ac2528010000000319eceac1000000000000000,0x4000000,7⟩,
  ⟨⟨[0,0,1,7,3,15,15,127],⟨[0,1,2],[5]⟩⟩,[(4388,.height 7),(59915,.vote 5 6),(3779,.successor 2),(3779,.nested 5 6),(28138,.late 5 8)],0x10000001ac8aab7110000001ad3fb2001000000179d85cf0100000014f738ca0100000017706d6d81000000143a03e641000000118ab45c810000000d7c0299810000000a0f7e2c010000000fdc2c9a210000000bf6062c810000000ae7ba9e010000000745271401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,3,15,19],⟨[0,1,2],[5]⟩⟩,[(3806,.height 6),(63368,.vote 3 4),(2348,.successor 2),(1879,.nested 3 4),(939,.successor 4),(17485,.late 5 7),(10175,.slope 5 6)],0x10000000a3c2fa4e100000009eba3184100000007f5fa6981000000036971130100000003696daa8100000002466b1f01000000012339390100000003697113010000000246552601000000048c70bee100000003695ec381000000024637da01000000000000000,0xe0003000,6⟩,
  ⟨⟨[0,0,1,7,3,15,23],⟨[0,1,2],[5]⟩⟩,[(585,.height 5),(4360,.height 6),(65428,.vote 3 4),(18493,.late 5 7),(11134,.slope 5 6)],0x10000000b00f8fa210000000c1d3c0401000000097eaafa01000000044188e60100000004748e612100000002f240610100000001a2f7dc0100000003edd98f01000000029e910a0100000003edd98f01000000029e910a01000000000000000,0x1c003000,6⟩,
  ⟨⟨[0,0,1,7,3,15,31],⟨[0,1,2],[5]⟩⟩,[(3082,.height 6),(68294,.vote 3 4),(2795,.vote 4 5),(16192,.late 5 7),(9637,.slope 5 6)],0x100000008b88eff0100000009b1737701000000078a047901000000033b267d010000000469b10301000000033b267d010000000113b77f01000000033b267d0100000002276efe0100000002276efe01000000000000000,0x1c000c40,6⟩,
  ⟨⟨[0,0,1,7,3,15,47],⟨[0,1,2],[5]⟩⟩,[(2166,.height 6),(42429,.vote 3 4),(28236,.vote 4 5),(3382,.nested 0 1),(977,.successor 2),(3753,.nested 3 4),(8073,.wait 4 5 4),(3714,.successor 5),(7271,.late 5 7)],0x10000000773164401000000065081a06100000006507df201000000040b63c6c100000002e8eec3a1000000025799508100000001c64d450100000003047e6fb10000000147790201000000012285bdc1000000000000000,0x240280,6⟩,
  ⟨⟨[0,0,1,7,3,15,63],⟨[0,1,2],[5]⟩⟩,[(3645,.height 6),(72637,.vote 3 4),(1393,.successor 2),(2786,.nested 3 4),(1393,.successor 4),(18147,.late 5 7)],0x1000000103128126100000010311f1f810000000e25485701000000091e7af4010000000ba1ea986100000009960add0100000006d6dc370100000006d6dc3701000000048f3d7a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,7,3,19],⟨[0,1,2],[5]⟩⟩,[(39768,.height 5),(26145,.vote 3 4),(22725,.nested 3 4),(11362,.successor 4)],0x10000001c9232b14100000018c2f9b5c10000001638d0ab8100000009860ca001000000152a0a6ec10000000fdf875de10000000659678401000000098620c44100000006596b2d81000000000000000,0x4,4⟩,
  ⟨⟨[0,0,1,7,3,23],⟨[0,1,2],[5]⟩⟩,[(12932,.height 5),(20508,.vote 3 4),(24459,.nested 3 4),(12229,.successor 4),(29871,.late 5 6)],0x10000001cf53dba210000001aa6c2964100000017eaf9b0810000000a40215801000000161fec1ac10000001115a0be2100000006d575540100000006d571aa81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,3,31],⟨[0,1,2],[5]⟩⟩,[(12286,.height 5),(57468,.vote 3 4),(1776,.successor 2),(3552,.nested 3 4),(1776,.successor 4),(23142,.late 5 6)],0x100000016dcecefc100000016dcf760010000001366647c010000000b485fd4010000000f5757b7c10000000be0cf44010000000785953801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,5,3,3],⟨[0,1,2],[]⟩⟩,[(11626,.height 6),(27815,.vote 3 4),(27553,.vote 4 5),(15737,.vote 5 6),(3057,.nested 3 4),(6407,.both 4 5),(7805,.nested 5 6)],0x100000009f8d673e100000009b4eac1e1000000088a413ce1000000051fbc592100000005027ffbc1000000044527ad71000000028fdecce10000000516457e31000000044533d851000000022297a23100000002229dc6e100000000daa3ae010000000620f5e4e1000000051fb284e1000000028fd14f2100000002228e7a7100000000da9770e10000000323e3d9d1000000028fec324100000000daa26d6100000000daa75781000000000000000,0x8ed00000,7⟩,
  ⟨⟨[0,0,1,7,5,3,5],⟨[0,1,2],[]⟩⟩,[(3109,.height 3),(8109,.height 6),(34341,.vote 1 2),(15743,.vote 3 4),(18055,.vote 4 5),(6743,.vote 5 6),(5609,.gap 1 2),(2896,.both 4 5),(5396,.both 5 6)],0x100000006f32f8381000000097515af8100000006f32f8381000000042b8a028100000005a290d7e100000003799c9ce10000000215ca7f8100000003208d6761000000037983c8a100000001bcc770a100000001bcca13a100000000b1eede81000000065462c641000000042b7409810000000215bd6701000000038cc43c6100000001bcc770a100000000b1ecc2810000000215adc20100000000b1e3e20100000000b1e5fe01000000000000000,0x18c0cd808466c00,8⟩,
  ⟨⟨[0,0,1,7,5,3,7],⟨[0,1,2],[]⟩⟩,[(6951,.height 6),(38271,.vote 1 2),(14691,.vote 3 4),(20809,.vote 4 5),(9144,.vote 5 6),(1670,.nested 3 4),(3500,.both 4 5),(4965,.both 5 6)],0x100000005a19c9fe100000005a49ebac100000004e6afd76100000002f9daf92100000002fd1d93b1000000027ae62a11000000018478b7e100000002e741405100000002680b69a1000000013d717501000000013d7608e10000000086856a2100000002cc9a2ee100000001664abac1000000012a98a0c100000000776de3a1000000016650840100000000776ef3810000000077729d01000000000000000,0x1004e7300818e731000,9⟩,
  ⟨⟨[0,0,1,7,5,3,15],⟨[0,1,2],[]⟩⟩,[(5104,.height 6),(31077,.vote 1 2),(19737,.vote 3 4),(27127,.vote 4 5),(13680,.vote 5 6),(1144,.both 4 5),(2131,.both 5 6)],0x100000004b92788b100000004b0312bd10000000422a58a4100000002ec022761000000025e6ea36100000001f405c35100000001ac6867a10000000226b7a07100000001b355aaf10000000137b019510000000103a7e37100000000b3142ae100000000d2c5a6c100000000464011e10000000046458301000000000000000,0xc567260192e7940021e02,10⟩,
  ⟨⟨[0,0,1,7,5,3,21],⟨[0,1,2],[]⟩⟩,[(6956,.height 5),(9739,.height 6),(6012,.vote 1 2),(45668,.vote 3 4),(20496,.vote 4 5),(2782,.gap 1 2),(5565,.nested 3 4),(2782,.successor 4)],0x10000000ba948c9c10000000dd67449410000000ae238b481000000063821730100000009d59d819100000006ff38db4100000003e322a38100000005712ea9c1000000057121d8810000000255111f0100000003e3273761000000018e152e0100000006104d38a100000003e314e7e1000000018e068801000000018e0a3181000000000000000,0x10331c000,6⟩,
  ⟨⟨[0,0,1,7,5,3,23],⟨[0,1,2],[]⟩⟩,[(6251,.height 5),(8751,.height 6),(13086,.vote 1 2),(41674,.vote 3 4),(22738,.vote 4 5),(5001,.nested 3 4),(2500,.successor 4)],0x10000000b099c52c10000000be033a04100000009c7b20b810000000596aee2010000000862239f0100000006499ab741000000037e3675010000000572decac100000004e3cc34810000000218786d01000000037e3b08e10000000165af6201000000037e3b08e10000000165af62010000000165b30b81000000000000000,0x138000,6⟩,
  ⟨⟨[0,0,1,7,5,3,31],⟨[0,1,2],[]⟩⟩,[(4334,.height 5),(4334,.height 6),(42832,.vote 1 2),(29371,.vote 3 4),(19128,.vote 4 5)],0x100000006c7f44c0100000006c7f44c0100000005cff5f80100000003dff950010000000432a36c01000000033aa51801000000026bfbd20100000002e7fafc01000000026bfbd2010000000173fd7e010000000173fd7e0100000000f7fe540100000000f7fe5401000000000000000,0x38000c00,6⟩,
  ⟨⟨[0,0,1,7,5,3,35],⟨[0,1,2],[]⟩⟩,[(607,.height 3),(37779,.height 6),(6537,.vote 3 5),(16230,.gap 3 5),(2429,.nested 3 5),(18513,.both 4 5),(17905,.successor 5)],0x10000001eca3574b1000000186e5535d1000000186e5639f10000000ece8d90010000000f8c0214310000000f8c01c0c100000006a9b99ba100000019c1549b9100000013fd4ec2b10000000b1afa39810000000b1af1e2610000000471330c010000000f3e3badd10000000b1aec7de100000004712ebba10000000471280f81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,5,3,39],⟨[0,1,2],[]⟩⟩,[(618,.height 3),(37736,.height 6),(6649,.vote 3 5),(16148,.gap 3 5),(2472,.nested 3 5),(18497,.both 4 5),(17879,.successor 5)],0x10000001ec3bcc11100000018693c8c1100000018693798110000000ecb6aca010000000f88cf64710000000f88cbf24100000006a85ecaa10000001a536613a100000013f8e4cb710000000b188871810000000b187ebf8100000004703a06010000000b1876220100000004703321a100000004702b6001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,5,3,47],⟨[0,1,2],[]⟩⟩,[(27962,.height 6),(25120,.vote 3 5),(11365,.vote 4 5),(8929,.wait 1 2 1),(18196,.both 4 5),(8429,.successor 5)],0x100000014a05920e100000015d45b12c1000000128e1d61e10000000f47dc4c810000000d18fc00810000000aea266c01000000068c7f3181000000109fe8c8810000000e8da8afc10000000aea3f4221000000068c87e501000000045dafee01000000045db5e081000000000000000,0x4100,4⟩,
  ⟨⟨[0,0,1,7,5,3,55],⟨[0,1,2],[]⟩⟩,[(42255,.height 6),(15491,.vote 3 5),(28170,.gap 3 5),(14085,.successor 5)],0x10000001f7b806c010000001c558d2e01000000192f99f0010000000c97ccf801000000192f99f0010000001609a6b2010000000971d9ba010000001b48e6c40100000014fd0048010000000971d9ba010000000fbdc03601000000064be67c01000000064be67c01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,7,5,3,63],⟨[0,1,2],[]⟩⟩,[(29671,.height 6),(60901,.vote 3 5),(9428,.vote 4 5)],0x10000001736424301000000173642430100000013e55d5e010000000ed82eae0100000013e55d5e01000000109478790100000009f2aeaf0100000010947879010000000d4393940100000009f2aeaf0100000009f2aeaf0100000006a1c9ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,5],⟨[0,1,2],[3]⟩⟩,[(41418,.vote 1 2),(15977,.vote 3 4),(16721,.vote 4 5),(3220,.gap 1 2),(3813,.nested 3 4),(6863,.nested 4 5),(11988,.late 3 6)],0x100000006f441d981000000084534fc0100000006a1e36c81000000035b35468100000003abdb4f0100000002c37a32610000000125413e010000000442d0a30100000003321fb2810000000110b2ca81000000019911a8c10000000110ba1d81000000000000000,0x1830,6⟩,
  ⟨⟨[0,0,1,7,5,7],⟨[0,1,2],[3]⟩⟩,[(39501,.vote 1 2),(19551,.vote 3 4),(31671,.vote 4 5),(34,.nested 3 4),(72,.both 4 5),(9170,.late 3 6)],0x10000000727e13381000000069bb6bec1000000062211e4010000000414442b01000000028629e541000000020dc21f010000000208e50101000000000762e10100000000027a290100000000026e8f01000000000000000,0x850,5⟩,
  ⟨⟨[0,0,1,7,5,15,3],⟨[0,1,2],[]⟩⟩,[(5160,.height 6),(30762,.vote 1 2),(19210,.vote 3 4),(15352,.vote 4 5),(28926,.vote 5 6),(8,.successor 3),(221,.both 4 5),(360,.nested 5 6)],0x10000000524013ff1000000051fc8d511000000048e7eaa810000000360b33d61000000034d7f189100000002c2fe8d910000000232e43f21000000012dcefe410000000112a8800100000000500afff10000000043dcaa810000000028b9bd610000000014594d91000000000d933f21000000000d933f21000000000000000,0xff7ff7ffbffeffff73e3c17027effff1f1e44e0043c418082,29⟩,
  ⟨⟨[0,0,1,7,5,15,5],⟨[0,1,2],[3]⟩⟩,[(46272,.vote 1 2),(1500,.vote 4 5),(13096,.vote 5 6),(9208,.wait 1 2 1),(5497,.wait 4 5 4),(9208,.nested 5 6),(15220,.late 3 7)],0x10000000801bf9fc10000000be09b5fa100000008adccaea100000006f8892931000000080e848e8100000005601f9901000000040815de01000000035c1157b10000000158026801000000072c92f3a100000004a5c576a1000000039c83253100000004067d568100000002041995010000000158110e0100000001580b77c1000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,7,5,15,7],⟨[0,1,2],[3]⟩⟩,[(50117,.vote 1 2),(2117,.vote 4 5),(12527,.vote 5 6),(8291,.gap 1 2),(4950,.wait 4 5 4),(8291,.nested 5 6),(13706,.late 3 7)],0x1000000074be25e810000000a0b0ea1c100000007e6c0ce010000000667f4fac1000000069e3b8ec100000004d749b0c100000003a1798e8100000003069296a10000000135d94a01000000043c40a0c1000000036155c1c100000001d0aa77c10000000135c6fa810000000135cf2e81000000000000000,0x240,4⟩,
  ⟨⟨[0,0,1,7,5,15,15,3],⟨[0,1,2],[]⟩⟩,[(7391,.height 7),(51720,.vote 1 2),(3450,.vote 4 5),(10793,.vote 5 6),(15742,.vote 6 7),(2301,.both 4 5),(3682,.nested 5 6),(4921,.nested 6 7)],0x100000006c02fbc210000000604a0e83100000005ce5e82f1000000054558fd51000000045408e91100000003e59b41d1000000034ff5012100000002c2a0bb4100000001a7f5ef8100000002c2c54c3100000001616184a10000000161585ce1000000008d55a401000000040bbd83a10000000360971c71000000034ff4f5e100000001f6ef83d100000001a7f4152100000001614aa141000000008d4aa78100000001a814ff61000000008d5ec621000000008d577321000000000000000,0x1520000152002000000,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,5],⟨[0,1,2],[3]⟩⟩,[(2789,.vote 1 2),(13258,.vote 5 6),(24917,.vote 6 7),(12514,.gap 1 2),(5851,.both 4 5),(9362,.nested 5 6),(12514,.nested 6 7),(18795,.late 3 8)],0x10000000cb0b371a100000011d0d739d10000000dc8d6e3110000000beee2b9f10000000d5ff26e5100000009e8f4cdf1000000086c6266e10000000704f9e99100000004362d2f0100000006515be12100000003828b2211000000038281fa51000000016766d6010000000b7f8876d1000000082b3b8b110000000704faccf100000007c257165100000004ff0ce0f100000004362de4e1000000038278d29100000001675f830100000003828c057100000001676edee10000000167678be1000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,7],⟨[0,1,2],[3]⟩⟩,[(14054,.vote 5 6),(22312,.vote 6 7),(7943,.gap 1 2),(7004,.both 4 5),(11207,.nested 5 6),(14981,.nested 6 7),(22500,.late 3 8)],0x100000010c3d89f41000000129dcd2bc100000010807fbbc10000000e491af5210000000d99f3b7810000000bdd1ceec10000000a1580e701000000086734d041000000050abc778100000007901ca2410000000433a3f7010000000433963b6100000001ae3d9a0100000009c78953c10000000867435a2100000005fb4553c1000000050ac8190100000004339acf4100000001ae4143810000000433a0316100000001ae45920100000001ae3a9581000000000000000,0x14000000,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,15],⟨[0,1,2],[3]⟩⟩,[(39480,.vote 1 2),(783,.vote 4 5),(9691,.vote 5 6),(8966,.vote 6 7),(8708,.gap 1 2),(4071,.both 4 5),(6514,.nested 5 6),(8708,.nested 6 7),(13078,.late 3 8)],0x10000000897dc83a10000000b9c652c91000000091c888451000000086f4448b10000000893ac5ef10000000668bb3c3100000005dc79da6100000004e25aabb100000002ee37aa010000000486ec682100000002712f55f10000000271262e3100000000fa0dac010000000504146eb100000002ee50d6610000000271387db100000000fa1c52010000000292cda1b100000000fa18326100000000fa10df61000000000000000,0x2800,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,21],⟨[0,1,2],[3]⟩⟩,[(63350,.vote 1 2),(5311,.vote 5 6),(10447,.gap 1 2),(4643,.nested 5 6),(10447,.late 3 7),(5804,.late 3 8)],0x10000000931652d610000000ce328fe4100000009b63b866100000008067f3ba10000000af788b64100000007e9d54801000000067c8514210000000453067001000000033e44d401000000045300f1c1000000033e40402100000001f2294c01000000014c1b88010000000774dd292100000004edfd754100000003e44eee81000000014c1b8801000000014c17de81000000000000000,0x4a0900,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,23],⟨[0,1,2],[3]⟩⟩,[(64067,.vote 1 2),(5081,.vote 5 6),(10284,.gap 1 2),(4571,.nested 5 6),(10284,.late 3 7),(5713,.late 3 8)],0x1000000090643eae10000000ca947d90100000009890aebe100000007e00f25210000000aea664c2100000007ca295f0100000006628e59a10000000441ab14010000000331404f010000000441bb8ec100000003314e0aa100000001ea59c9010000000146e6860100000004da47124100000003d4be8e810000000146e686010000000146f18281000000000000000,0x441100,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,31],⟨[0,1,2],[3]⟩⟩,[(62236,.vote 1 2),(5910,.vote 5 6),(1285,.vote 6 7),(9042,.gap 1 2),(110,.successor 4),(4166,.nested 5 6),(3002,.both 6 7),(6150,.late 3 7),(8099,.late 3 8)],0x1000000086a3414910000000ba03f1a3100000008db121f9100000007645de8310000000a69097b1100000007aa27d47100000006400f02310000000405ea3ae1000000032008d9a100000003e1395a0100000002e8f3099100000001bef05c210000000129fbe441000000037dd439810000000129ed3e410000000129f9bd01000000000000000,0x2a0900,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,47],⟨[0,1,2],[3]⟩⟩,[(64684,.vote 1 2),(19282,.vote 4 5),(1863,.vote 5 6),(5721,.vote 6 7),(41,.both 4 5),(41,.both 6 7),(8368,.late 3 8)],0x1000000080041967100000006fdea39c10000000710ee98c100000006233641a1000000059f8c87210000000531f054210000000443dfb3c10000000352c59ea1000000034c79cc1100000004a571c33100000002c89feff100000001e1af23e100000001dca5aea100000000064bd291000000000284baa1000000000284baa1000000000000000,0x1000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,7,5,15,15,63],⟨[0,1,2],[3]⟩⟩,[(68595,.vote 1 2),(19788,.vote 4 5),(1506,.vote 6 7),(1291,.wait 6 7 6),(8819,.late 3 8)],0x1000000076c024d810000000698ad6201000000066fb204810000000571448f1100000005279c182100000004b2db174100000003ba01bce100000003ba01bce100000002c01374110000000434e398010000000286222801000000028622280100000001aec170010000000050ccff41000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,79],⟨[0,1,2],[3]⟩⟩,[(4042,.height 4),(2131,.vote 5 6),(8935,.wait 1 2 1),(16170,.gap 4 6),(16170,.nested 5 6),(16170,.successor 6),(36382,.late 3 8)],0x10000001b177413010000001ad469870100000018922da50100000018d9015bc100000011cb59b4010000000f891935010000000f891cde810000000f0f22100100000006c6cf5401000000145478f8810000000b4b62b3c10000000b4b598c0100000004848a38010000000b4b62b3c10000000484918b0100000004848a3801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,95],⟨[0,1,2],[3]⟩⟩,[(9019,.vote 5 6),(27994,.nested 5 6),(13997,.successor 6),(48990,.late 3 8)],0x100000027e3c7168100000024f2bc9141000000226a299c810000001f493bc5010000002109942e410000001e810139810000001b601362010000000fa4a18c010000000bbb7929010000001a12579781000000138dc0c7410000000bbb79290100000007d250c60100000007d2497301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,15,15,111],⟨[0,1,2],[3]⟩⟩,[(18239,.vote 5 6),(12173,.wait 1 2 1),(3206,.successor 3),(20418,.gap 4 6),(2565,.nested 5 6),(5770,.successor 6),(37630,.late 3 8)],0x100000019393bc2010000001a6118fec10000001818e6480100000014ac9fcde100000011406f21410000000ef842f5c10000000cb013918100000010ead5d901000000081fcac20100000014bcc73dc10000000b660761810000000e9b36c501000000071f0b3801000000049053cc01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,127],⟨[0,1,2],[3]⟩⟩,[(51262,.vote 5 6),(5201,.both 1 2),(4818,.nested 5 6),(38719,.late 3 8)],0x1000000205432662100000020543de9810000001d142ac98100000018e2de62010000001c45678781000000190554678100000014d40800010000000ff66d7d010000000be7971b0100000012fdccf8c10000000e53e37e010000000cfb47470100000008a784da01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,5,15,21],⟨[0,1,2],[3]⟩⟩,[(10632,.vote 1 2),(50435,.vote 3 4),(9733,.gap 1 2),(19466,.late 3 7),(9733,.slope 5 6)],0x1000000079d3e59010000000acbe0fb41000000079d3e5901000000034363dd010000000510c1e9d1000000022ced3e010000000116769f01000000034363dd01000000022ced3e01000000055b8fe041000000034363dd01000000022ced3e01000000000000000,0x6000000,5⟩,
  ⟨⟨[0,0,1,7,5,15,23],⟨[0,1,2],[3]⟩⟩,[(6305,.vote 1 2),(52253,.vote 3 4),(10360,.gap 1 2),(20721,.late 3 7),(10360,.slope 5 6)],0x1000000081afc4a010000000b7e1590a1000000081af4f70100000003794ab10100000005b3fd0fa10000000250dc76010000000128758e0100000003794ab1010000000250dc7601000000037934b8010000000250cdd001000000000000000,0x600000,5⟩,
  ⟨⟨[0,0,1,7,5,15,31],⟨[0,1,2],[3]⟩⟩,[(26732,.vote 1 2),(39801,.vote 3 4),(8522,.gap 1 2),(620,.late 3 6),(16424,.late 3 7),(7902,.slope 5 6)],0x1000000070368060100000009ccaeda8100000007036806010000000334240e0100000005fd6ae2810000000334240e01000000014c82120100000002db72fa0100000001e7a1fc0100000001e7a1fc01000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,7,5,15,47],⟨[0,1,2],[3]⟩⟩,[(54388,.vote 1 2),(10577,.vote 4 5),(5653,.wait 1 2 1),(540,.successor 2),(2557,.successor 3),(7670,.wait 4 5 4),(5113,.successor 5),(13502,.late 3 7)],0x100000007709fd54100000008511a67810000000761300581000000068ffd558100000004affac98100000003c004290100000002cff9f70100000004b01685a100000001e005be0100000001e00c4681000000000000000,0x120,5⟩,
  ⟨⟨[0,0,1,7,5,15,63],⟨[0,1,2],[3]⟩⟩,[(77748,.vote 1 2),(1473,.vote 3 4),(1267,.both 1 2),(2348,.nested 3 4),(1174,.successor 4),(15990,.late 3 7)],0x10000000a897241e10000000a977e06310000000935856401000000069f8e8001000000089b65fba100000007477faa0100000004f7aae00100000004f7aae001000000034fc74001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,21],⟨[0,1,2],[3]⟩⟩,[(13669,.vote 3 4),(28714,.gap 1 2),(28714,.nested 3 4),(28903,.late 3 6)],0x10000000758d9cd81000000140d6314e10000000b56560c010000000345bc73010000001ddc948991000000121a890a410000000675d7ca0100000010b76dcce10000000805c90b01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,23],⟨[0,1,2],[3]⟩⟩,[(21538,.vote 3 4),(24142,.nested 3 4),(12071,.successor 4),(42249,.late 3 6)],0x10000001a4e7d8a810000001bd1212f21000000179bc497010000000a1e32d201000000151252ce6100000010dcf6364100000006becc8c0100000006bec53901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,31],⟨[0,1,2],[3]⟩⟩,[(55526,.vote 3 4),(2559,.wait 1 2 1),(5118,.nested 3 4),(2559,.successor 4),(34237,.late 3 6)],0x100000015f4ec4c8100000015f4e28de10000001321a463010000000a9ef1ce010000000ee04159e10000000c0d032f010000000714a13401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,3,3],⟨[0,1,2],[5]⟩⟩,[(7578,.height 6),(17328,.vote 3 4),(29765,.vote 4 5),(19271,.vote 5 6),(3767,.nested 3 4),(6780,.nested 4 5),(9190,.nested 5 6),(6321,.late 5 7)],0x10000000c09e637610000000b869bd5c10000000a86200b8100000006507a5c010000000543216ae1000000032844810100000005fa1a0211000000054318432100000002a18e6b8100000002a19c2721000000010d737e01000000074d5e8061000000065052138100000003281fe20100000002a180afe1000000010d5d8501000000039e972ee10000000328398481000000010d64d801000000010d6fd481000000000000000,0x1cc00200,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,7,7,3,5],⟨[0,1,2],[]⟩⟩,[(10706,.height 6),(17088,.vote 3 4),(33494,.vote 4 5),(28980,.vote 5 6),(1725,.nested 3 4),(3105,.nested 4 5),(4902,.both 5 6)],0x100000009a38963c100000009771e8a4100000008675d72c100000005946fb64100000004a656b3f1000000033ce3ab410000000486096cf1000000038795ffd1000000025321c411000000025321c4110000000160b951c10000000343dc9a6100000002e4782bc1000000017243c1010000000134876791000000007b7107c10000000172251481000000007b61b181000000007b61b181000000000000000,0x70390000000,7⟩,
  ⟨⟨[0,0,1,7,7,3,7],⟨[0,1,2],[5]⟩⟩,[(3049,.height 6),(17641,.vote 3 4),(29285,.vote 4 5),(15238,.vote 5 6),(3973,.nested 3 4),(7151,.nested 4 5),(11288,.both 5 6),(12376,.late 5 7)],0x10000000c2ba11f010000000c541852810000000b19d23d8100000006a91e1b81000000058cf1f9a1000000035495c7010000000610864661000000058cd05b6100000002c66c016100000002c6752921000000011c31ed0100000006a90a8981000000035488548100000002c6752921000000011c31ed01000000035474c281000000011c247a81000000011c2bcd81000000000000000,0x1cc001c6400,7⟩,
  ⟨⟨[0,0,1,7,7,3,15],⟨[0,1,2],[5]⟩⟩,[(487,.height 5),(10802,.vote 0 1),(20398,.vote 3 4),(31700,.vote 4 5),(13895,.vote 5 6),(5825,.nested 0 1),(2763,.nested 4 5),(5338,.both 5 6),(8792,.late 5 7)],0x100000007d773e9e100000006d3502e21000000073622b68100000004e5363dc100000002befb9761000000027dd68ec100000003603c19a10000000321bf4361000000020a24b1f10000000133af292100000000dc16ea410000000250f17f0100000000c5a8ba4100000000c5a00a81000000000000000,0x61c0000c30000,7⟩,
  ⟨⟨[0,0,1,7,7,3,23],⟨[0,1,2],[5]⟩⟩,[(1681,.height 5),(37842,.vote 3 4),(21677,.vote 4 5),(7504,.nested 0 1),(1398,.successor 2),(5921,.nested 3 4),(3156,.successor 4),(5328,.both 5 6),(15494,.late 5 7)],0x10000000c4025d9810000000aca884bc10000000b44611a81000000069dea71010000000771bd20410000000422bcab8100000005a2487981000000057a3f6681000000027b4015010000000422c86ce100000001a785fe010000000422b61d6100000001a777580100000001a780bf81000000000000000,0x9c08091c00,7⟩,
  ⟨⟨[0,0,1,7,7,3,31],⟨[0,1,2],[5]⟩⟩,[(21843,.vote 3 4),(39659,.vote 4 5),(23783,.vote 5 6),(7316,.nested 0 1),(39,.wait 5 6 5),(7359,.late 5 7)],0x100000006f444804100000005c28d0aa10000000692bce0c100000004ed7170810000000419934841000000034826004100000004777197610000000417226801000000027447d801000000027447d80100000001a2da9001000000000270e041000000000000000,0x4c000000,6⟩,
  ⟨⟨[0,0,1,7,7,3,35],⟨[0,1,2],[5]⟩⟩,[(33182,.nested 3 4),(33182,.nested 4 5),(13151,.successor 5),(20486,.late 5 7)],0x100000010a22230c10000000d11da16010000000e1aab0e0100000002e09956010000000a4b49ca0100000000ebe42f01000000146e07bb810000001121b9f8c1000000045dfb00c10000000c8cc9250100000001a3b64a010000000f752768c10000000cfab4cb0100000001daac1d0100000009455c9101000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,3,39],⟨[0,1,2],[5]⟩⟩,[(10786,.height 3),(1607,.height 6),(11651,.nested 3 5),(20280,.nested 4 5),(15966,.successor 5),(39709,.late 5 7)],0x10000002547898781000000224f8f00e10000001f2a16712100000012e3320f0100000012e32c90c1000000087fdd7c010000001f9cd2c721000000197f6703c10000000e2a58ba010000000e2a54262100000005aa89e4010000000e2a54262100000005aa89e40100000005aa863a81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,3,47],⟨[0,1,2],[5]⟩⟩,[(6381,.height 6),(9563,.vote 4 5),(27827,.nested 4 5),(13913,.successor 5),(42316,.late 5 7)],0x100000024552688c100000022356d3ec10000001f194861010000001b361e6a810000000f8ca430810000000ba97a3a010000001f26657c8100000019ea8001c1000000136fdf8c210000000ba988e00100000007c65b400100000007c6579681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,3,55],⟨[0,1,2],[5]⟩⟩,[(41445,.gap 3 5),(8325,.nested 4 5),(18998,.successor 5),(31232,.late 5 7)],0x1000000138ff1b8c100000010b9db65410000000f97626f0100000003e61c5b810000000ad6298c01000000017856c6010000001a09e832c100000014c07d8f01000000066d80c7810000000ebb92760100000002bc08fc010000000943807e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,3,63],⟨[0,1,2],[5]⟩⟩,[(8956,.height 6),(47795,.vote 3 5),(8281,.gap 3 5),(4141,.successor 5),(30827,.late 5 7)],0x10000001ccf266e610000001dbc0d4d8100000019c0537f810000000feef9878100000015c49608010000000bf33c1001000000154e007761000000123f34db810000000bf32d6a010000000dcd05200100000007f7739c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,5,3],⟨[0,1,2],[]⟩⟩,[(9776,.height 6),(17252,.vote 3 4),(32975,.vote 4 5),(31857,.vote 5 6),(1443,.nested 3 4),(2597,.nested 4 5),(4100,.both 5 6)],0x100000008be37e30100000008e35e628100000007c36bc9010000000537c120010000000448eef10100000003134c9581000000041ad45441000000032e812f010000000224646d810000000224731381000000015606d68100000002bb191dc1000000026b506f010000000135ac9c8100000001021248c100000000673ee881000000013593b58100000000672ecb810000000067361e81000000000000000,0x70390000000,7⟩,
  ⟨⟨[0,0,1,7,7,5,5],⟨[0,1,2],[3]⟩⟩,[(16976,.vote 3 4),(21350,.vote 4 5),(12624,.vote 5 6),(10526,.gap 1 2),(4314,.nested 3 4),(7765,.nested 4 5),(10526,.nested 5 6),(15918,.late 3 7)],0x10000000ad8e6d7410000000f9e7b20810000000c0d785f01000000073b448f810000000606bc2f81000000039da0730100000008fb5d1d610000000606bc2f8100000003035983e100000003035e17c100000001348860010000000a32157081000000073b56df01000000039dab6f810000000303673f8100000001348fb30100000005fa1e7e01000000039da7c60100000001348c098100000001348fb301000000000000000,0x20340000,5⟩,
  ⟨⟨[0,0,1,7,7,5,7],⟨[0,1,2],[3]⟩⟩,[(19075,.vote 3 4),(24734,.vote 4 5),(13877,.vote 5 6),(4443,.nested 3 4),(7998,.nested 4 5),(12624,.both 5 6),(17250,.late 3 7)],0x10000000dc9761fc10000000d67cfac010000000c6a0342810000000772cde5010000000634f70fa100000003b9624a010000000693f50ca100000006350e5a21000000031a883841000000031a7a7ca1000000013dcb6e010000000772d58a8100000003b96b9b01000000031a7a7ca1000000013dcb6e0100000003b9734081000000013dd4bf01000000013dc9c281000000000000000,0x3340400,6⟩,
  ⟨⟨[0,0,1,7,7,5,15],⟨[0,1,2],[3]⟩⟩,[(18375,.vote 1 2),(20126,.vote 3 4),(22818,.vote 4 5),(12085,.vote 5 6),(6183,.gap 1 2),(392,.nested 3 4),(3358,.nested 4 5),(6673,.both 5 6),(9989,.late 3 7)],0x1000000073b197f7100000009b13eb13100000007a7f5e5c1000000051aad312100000002fa376a71000000028d5daae1000000050379a4f1000000036710e95100000002207340410000000146af56d100000000d9cec5a1000000028d40e04100000000d9c01fa100000000d9c0a101000000000000000,0x3300000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,7,7,5,23],⟨[0,1,2],[3]⟩⟩,[(53801,.vote 1 2),(20405,.vote 3 4),(7150,.vote 5 6),(9225,.gap 1 2),(57,.nested 3 4),(66,.both 5 6),(9296,.late 3 7)],0x1000000052c2382b100000008fc97e9d10000000632954f1100000004974a2d6100000003d6a1fde100000003cc70bd2100000007aeafb46100000005260e01210000000315182fa10000000218938a4100000002106c2341000000000a29f27100000000040ddb41000000000413b381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,5,31],⟨[0,1,2],[3]⟩⟩,[(35577,.vote 1 2),(30538,.vote 3 4),(9198,.vote 4 5),(6030,.gap 1 2),(6030,.wait 5 6 5),(12626,.late 3 7)],0x100000008d87d99810000000ae8db114100000008d87ac5c100000005e5a63d4100000004ea0dd4c100000003af89aaa100000005033d4f4100000003af90bc01000000023623a401000000023623a40100000001796d18010000000179677081000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,7,7,5,37],⟨[0,1,2],[3]⟩⟩,[(10909,.gap 3 5),(9489,.nested 3 5),(18216,.nested 4 5),(19307,.successor 5),(42078,.late 3 7)],0x10000001dc38402210000002119ccbc610000001bfe3197e100000010f723430100000010f728c14100000007a2735b010000001b0f14c8b100000016e7339d410000000cb9589d810000000cb95d31610000000516f792010000000f496a3d610000000cb94ae1e10000000516e8ec010000000516ec9581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,5,39],⟨[0,1,2],[3]⟩⟩,[(7386,.height 3),(13983,.nested 3 5),(19892,.nested 4 5),(16937,.successor 5),(41802,.late 3 7)],0x1000000213994e4e10000002464c21da10000001e912a7e2100000012868e3d01000000128688bec100000008561f73010000001ed623bf41000000190284ccc10000000de4f77f010000000de4f2eb21000000058ec966010000000de4f2eb21000000058ec96601000000058ec5bc81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,5,47],⟨[0,1,2],[3]⟩⟩,[(9655,.vote 4 5),(27798,.nested 4 5),(13899,.successor 5),(48647,.late 3 7)],0x1000000222c7a988100000023e9abbfe10000001f11284d010000001b2f0259010000000f8897d0010000000ba671dc010000001ebc20266100000019e39cb381000000136ab49c410000000ba671dc0100000007c44be80100000007c4449501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,5,55],⟨[0,1,2],[3]⟩⟩,[(18876,.gap 3 5),(13345,.nested 3 5),(16111,.successor 5),(51668,.late 3 7)],0x1000000236456694100000024a2e9a1410000001fca7e97010000000fe53f4b810000001a7e0c39410000000bebf063010000001f565ed9810000001a7dfb22410000000bebe1bd0100000013de7ccee100000007f2967e0100000007f29a2781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,5,63],⟨[0,1,2],[3]⟩⟩,[(41170,.vote 3 5),(11265,.gap 3 5),(5632,.successor 5),(41933,.late 3 7)],0x10000001eea84f1810000001da83821a10000001adbf07a81000000103a3f8c8100000016cd5fad010000000c2baebf01000000162c5d25a100000013600e2b810000000c2bbd65010000000eb0540b01000000081d28ee01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,3],⟨[0,1,2],[5]⟩⟩,[(18709,.vote 3 4),(25985,.vote 4 5),(28719,.vote 5 6),(2851,.nested 3 4),(5131,.nested 4 5),(6956,.nested 5 6),(11648,.late 5 7)],0x1000000098c3a0e0100000009dbc3fc0100000008f95bc78100000005892a3081000000049d032c2100000002e4e3f801000000044c271961000000024e6cfca1000000024e7f4c21000000010c7a780100000004d412f20100000004c771e7810000000263bac88100000001fdd1002100000000cbef08010000000263a4cf8100000000cbdcb88100000000cbeb5e81000000000000000,0x32400018c8000,7⟩,
  ⟨⟨[0,0,1,7,7,7,5],⟨[0,1,2],[3]⟩⟩,[(19524,.vote 3 4),(24971,.vote 4 5),(19299,.vote 5 6),(4055,.nested 3 4),(7298,.nested 4 5),(9893,.nested 5 6),(14961,.late 3 7)],0x10000000c68092f810000000c0f9605a10000000b53f6230100000006cbf5b00100000005aa09b7810000000365fe818100000005a9f2d42100000002d4f28c4100000002d5096fa10000000121fe480100000006f69dc1a100000006cbfd03010000000365fad80100000002d50e0381000000012201f1810000000365f72e810000000121f6f5010000000122094481000000000000000,0xc480000,5⟩,
  ⟨⟨[0,0,1,7,7,7,7],⟨[0,1,2],[3,5]⟩⟩,[(20041,.vote 3 4),(20963,.vote 4 5),(14525,.vote 5 6),(4980,.nested 3 4),(8964,.nested 4 5),(12151,.nested 5 6),(18376,.late 3 7)],0x10000000f3d06b8410000000e229015410000000de9ee3f81000000085927d10100000006f4f80a21000000042c93e88100000006f4fc9e01000000037a7e4f01000000037a7e4f0100000001643286010000000859242781000000042c903f01000000037a79bb2100000001642edc81000000042c97920100000001643286010000000164328601000000000000000,0x5400,5⟩,
  ⟨⟨[0,0,1,7,7,7,15,3],⟨[0,1,2],[5]⟩⟩,[(1633,.vote 3 4),(18355,.vote 4 5),(12382,.vote 5 6),(27347,.vote 6 7),(523,.nested 3 4),(4478,.nested 4 5),(8898,.both 5 6),(10655,.nested 6 7),(15729,.late 5 8)],0x10000000debf6f5e10000000e4551b8c10000000d060023610000000b578638c100000007f06f692100000006ce1b22c1000000075d9fc18100000005abc5cd7100000004896586e100000003670d8bc100000005abb81fe100000002d5d77c1100000002d5e095c10000000122562c0100000008404819e100000007eb7c5d6100000006ce2d88c100000003f841cf210000000367189ec100000003f69d3d8100000002d5ee5f7100000001b38e18e100000001226133c1000000036709ed81000000012256374100000001225d7f01000000000000000,0x3000000600810000000,6⟩,
  ⟨⟨[0,0,1,7,7,7,15,5],⟨[0,1,2],[3]⟩⟩,[(18198,.vote 4 5),(11651,.vote 5 6),(22082,.vote 6 7),(384,.successor 3),(4980,.nested 4 5),(10437,.both 5 6),(13022,.nested 6 7),(19247,.late 3 8)],0x100000010d2e96b4100000010655755a10000000f4df1e0d10000000de9a2c5a100000009bd3c01b10000000858f9cc6100000008cfd49f4100000006f4e356e10000000590b8a891000000042c83592100000006f4dc5f51000000037a6e2fa1000000037a7e4f01000000016432860100000009705ab7a1000000090b0e85d10000000858d8ada100000004de8b2cb1000000042c623a6100000004a33d0d41000000037a6507e100000002163a599100000001641e4d21000000042c7dc641000000016425a0210000000164328601000000000000000,0x6000000,5⟩,
  ⟨⟨[0,0,1,7,7,7,15,7],⟨[0,1,2],[3,5]⟩⟩,[(17644,.vote 4 5),(9514,.vote 5 6),(15108,.vote 6 7),(461,.successor 3),(5981,.nested 4 5),(12535,.both 5 6),(15641,.nested 6 7),(23117,.late 3 8)],0x10000001427de4b4100000012c4878b610000001254afd371000000108ec95eb10000000ba584e71100000009f33098d10000000a9566aa41000000085af5a77100000006af3560f100000005035f8ae1000000085ad25c51000000042d66e431000000042d77dfe100000001abc7b8010000000adcbd1c310000000a06b748e100000005d959e7d100000005035e012100000005920f8241000000042d825b710000000281c214f100000001abd01ae1000000050346f84100000001abbdcb6100000001abcb6181000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,7,7,7,15,15],⟨[0,1,2],[3,5]⟩⟩,[(22453,.vote 3 4),(24448,.vote 4 5),(18622,.vote 5 6),(8531,.vote 6 7),(2745,.nested 4 5),(5753,.both 5 6),(7009,.nested 6 7),(10440,.late 3 8)],0x10000000b4b0d03310000000aaa9300310000000a40176d4100000007ab3f392100000004655941b10000000499f144e100000004e1d9f13100000003d5a445810000000294d78111000000024cf9c42100000003d59cdd7100000001eacc24c100000001ead38ce100000000c452ca010000000499f41121000000024cf8e6e100000001ead54c8100000000c4543021000000024cf780c100000000c45086a100000000c4567381000000000000000,0x84a0000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,7,7,7,15,23],⟨[0,1,2],[3,5]⟩⟩,[(40724,.vote 3 4),(25820,.vote 4 5),(15958,.vote 5 6),(245,.nested 3 4),(123,.successor 4),(4175,.both 5 6),(8350,.late 3 7),(4605,.late 3 8)],0x10000000be97691310000000b2253e2110000000a84de5421000000078379ca4100000005826ba461000000050247ee6100000004822cf6b10000000356edb9910000000356d17f0100000002812539710000000401e2ccf100000002812539710000000180c018010000000100764c010000000381850b9100000003015cd9210000000180a573b100000001007448610000000100744861000000000000000,0x200030000000,5⟩,
  ⟨⟨[0,0,1,7,7,7,15,31],⟨[0,1,2],[3,5]⟩⟩,[(28023,.vote 3 4),(32363,.vote 4 5),(20796,.vote 5 6),(7018,.vote 6 7),(2897,.both 5 6),(5794,.late 3 7),(3110,.late 3 8)],0x10000000943e8acf100000008bb0ae9f1000000084b415fc10000000641949a2100000004c54eb371000000042bb8bee100000003149c3fd1000000026ed735a100000002bba1edd10000000215dce3a100000002c7cffb1100000001bce24f81000000010aeef60100000000b1f4a4010000000215dad2e100000000b1f39ba100000000b1f39ba1000000000000000,0x10081000000000,6⟩,
  ⟨⟨[0,0,1,7,7,7,15,39],⟨[0,1,2],[3,5]⟩⟩,[(1459,.vote 3 4),(38181,.vote 4 5),(13413,.nested 4 5),(6707,.successor 5),(16767,.late 3 7),(23473,.late 3 8)],0x10000001d251ab9810000001aba8ff78100000019c5a7a241000000149cb3e061000000103d6b51010000000c7e0368010000001519e2fee100000010dd3821410000000c7df73301000000095e7791810000000d1de1eb81000000059f183401000000095e69d5e100000003bf5bb4010000000ca7baba41000000095e7c2561000000059f1f870100000003bf6a5a0100000003bf5f5d81000000000000000,0x6120000,5⟩,
  ⟨⟨[0,0,1,7,7,7,15,47],⟨[0,1,2],[3,5]⟩⟩,[(2835,.vote 3 4),(36312,.vote 4 5),(13073,.nested 4 5),(6536,.successor 5),(14314,.late 3 7),(24903,.late 3 8),(2026,.slope 6 7)],0x10000001c8fcc11810000001a34fae02100000019464aa7410000001416854a610000000f9e0b83010000000bcc09e20100000015212f96410000000fdeb3e1410000000c37a09b8100000008909dd0810000000cc889c681000000057a80870100000009219ddee100000003a70a1e0100000009218b8f6100000003a6fb780100000003a70dc781000000000000000,0xc08000,5⟩,
  ⟨⟨[0,0,1,7,7,7,15,55],⟨[0,1,2],[3,5]⟩⟩,[(7426,.vote 3 4),(60146,.vote 4 5),(8315,.late 3 7),(18847,.late 3 8),(5266,.slope 6 7)],0x100000013bb38cb010000001219b4bb4100000010b21c5d010000000ce6b8d3810000000ab7b141010000000923448a010000000ced8454010000000923448a0100000007ae94d301000000061e1fbc010000000796c71301000000048daaa501000000048daaa50100000003091c6e01000000048daaa50100000003091c6e01000000000000000,0x200000000000,5⟩,
  ⟨⟨[0,0,1,7,7,7,15,63],⟨[0,1,2],[3,5]⟩⟩,[(6749,.vote 3 4),(60057,.vote 4 5),(8511,.late 3 7),(19292,.late 3 8),(5390,.slope 6 7)],0x100000014327f760100000012872106e100000011170c35010000000d34b6a5810000000c77918101000000095a7eb9010000000d5f46e301000000095a7eb901000000095e8d8a8100000006431a498100000007c4b2720100000004a937de0100000004a937de01000000031b7a9401000000031b6bee01000000000000000,0x20000000000,5⟩,
  ⟨⟨[0,0,1,7,7,7,15,79],⟨[0,1,2],[3,5]⟩⟩,[(14046,.vote 4 5),(7619,.successor 3),(11112,.nested 4 5),(22857,.wait 5 6 5),(15238,.successor 6),(29128,.late 3 8)],0x100000016d6071ad100000015164ab7d100000014fb7830b1000000136e12cab10000000c6b1c57c10000000a593863a10000000c6b2b30010000000a594ea801000000063595980100000004a83032010000000f85d0df6100000007c2e86fb100000007c2fafe01000000031acacc01000000095042b381000000031abbf3c1000000031acacc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,15,95],⟨[0,1,2],[3,5]⟩⟩,[(18906,.vote 4 5),(15003,.vote 5 6),(8275,.nested 3 4),(6620,.nested 4 5),(19272,.both 5 6),(8928,.successor 6),(22996,.late 3 8)],0x10000001419defe4100000012b86462c1000000121b03840100000010889df9c10000000c93ec5c810000000b0181630100000007dc7214410000000649fd72410000000649f4610100000004b77e89010000000c93fae48100000007dc7a8e4100000004b77754010000000324fa38010000000325016d01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,15,111],⟨[0,1,2],[3,5]⟩⟩,[(30339,.nested 4 5),(15170,.successor 5),(699,.late 3 5),(53792,.late 3 8)],0x10000002a6506a241000000271f6d5b2100000026d90b658100000022880bc201000000159501db0100000011440237810000002287eacc810000001cc6a052c10000001143efe8010000000cf2f3ee010000001cc6b169c10000000cf30294010000001594f99da100000008a1f7f40100000008a202f081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,15,127],⟨[0,1,2],[3,5]⟩⟩,[(54014,.vote 4 5),(5445,.nested 4 5),(20270,.late 3 8),(20270,.late 5 8)],0x1000000215ae3f781000000215ae3f7810000001e318dde8100000019f7963a0100000014d3f207010000001099fa628100000018ef7a884100000014064178e1000000121f6f50010000000d97937c0100000015bd9e95810000000c6002be010000000f1d086981000000090fb7a801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,23],⟨[0,1,2],[3,5]⟩⟩,[(64694,.vote 3 4),(10867,.vote 5 6),(55,.nested 3 4),(65,.both 5 6),(24319,.late 3 7)],0x100000012fce4ee610000001187143dc10000001045a6f4710000000b29c0bc3100000008a84f4651000000089e7993110000000d8b56c051000000081eba21d10000000573f758a1000000056c192fa10000000009e883a10000000003fe21a10000000003ef1481000000000000000,0x2100000,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,3],⟨[0,1,2],[5]⟩⟩,[(18432,.vote 3 4),(34555,.vote 6 7),(6279,.wait 5 6 5),(14465,.nested 6 7),(23801,.late 5 8),(2467,.slope 5 6)],0x100000012c8bdff910000001367abea7100000011370823510000000cc1874c210000000cc1874c2100000009be785ab10000000c852768c10000000858c6c5410000000858c6c5410000000642967381000000053773acd1000000021635d0010000000964cbd79100000008de30e351000000067ee5dc21000000067ee5dc210000000486f1d2b100000005376b10c10000000321403d410000000321403d4100000002162ad381000000021626ba41000000000000000,0x60000040000000,6⟩,
  ⟨⟨[0,0,1,7,7,7,31,5],⟨[0,1,2],[3]⟩⟩,[(16807,.vote 3 4),(27910,.vote 6 7),(6612,.wait 5 6 5),(17010,.nested 6 7),(27951,.late 3 8),(3709,.slope 5 6)],0x100000016c147ca410000001606f772a1000000142d0150410000000ecc303f010000000ecc303f010000000b3101e0010000000eac5da38100000009c83d348100000009c83d348100000007562cfd01000000061d2326c100000002720c8e010000000b05bef3a10000000a64cf184100000007760a950100000007760a95010000000513e27d01000000061d31b28100000003ab1dd18100000003ab1dd181000000027213e10100000002720f9101000000000000000,0x200000,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,7],⟨[0,1,2],[3,5]⟩⟩,[(9481,.vote 3 4),(25028,.vote 6 7),(7484,.wait 5 6 5),(20151,.nested 6 7),(33096,.late 3 8),(4759,.slope 5 6)],0x10000001a0b6fd8b1000000180eb525b100000016fcc4ae7100000011705f02c100000011705f02c10000000d2341f161000000100e8f77810000000b92f092c10000000b92f092c100000008ae330e81000000073bcc0b4100000002e4b806010000000c4c2f0b4100000008c236f0c100000008c236f0c100000005e775e261000000073be7864100000004572483c100000004572483c100000002e4c3028100000002e4b80301000000000000000,0x800,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,7,7,7,31,15],⟨[0,1,2],[3,5]⟩⟩,[(47351,.vote 3 4),(17201,.vote 6 7),(3693,.wait 5 6 5),(10907,.nested 6 7),(17897,.late 3 8),(2951,.slope 5 6)],0x10000000e16d74b710000000d03bd8d110000000c20b6e2d10000000949b1f4d100000008a269cc2100000006f1bbf73100000008c3c3afc1000000063fdcd1c100000005a3d6314100000004afe6128100000003e7f4d4f1000000018ff894010000000499c6bea10000000309cd0b010000000257ef5fc1000000018ff4ea81000000018ffe7cc1000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,23],⟨[0,1,2],[3,5]⟩⟩,[(44046,.vote 3 4),(13808,.nested 3 4),(13086,.late 3 6),(14530,.late 3 7),(13808,.late 3 8),(722,.slope 5 6)],0x10000001944f1ce0100000016c833f00100000015068e92010000000de3735001000000167fa3c6010000000dafcf19010000000ea8f9b80100000007b74010010000000ec9e5740100000007b740100100000007b7401001000000031619a0010000000ea777fa0100000007839bd901000000087cc67801000000031619a001000000031619a001000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,31],⟨[0,1,2],[3,5]⟩⟩,[(51776,.vote 3 4),(6110,.vote 6 7),(10384,.nested 3 4),(9805,.late 3 6),(10962,.late 3 7),(10384,.late 3 8),(579,.slope 5 6)],0x10000001406d30a810000001227fe07e100000010d5dbf9810000000b77da5e8100000011cd6348c10000000b4e82df810000000c0c65b68100000006d38e44810000000c0c745c8100000006d395978100000005cd71700100000002522d600100000005a3f5520100000002521eba0100000002522d6001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,39],⟨[0,1,2],[3,5]⟩⟩,[(42458,.vote 3 4),(21694,.vote 3 5),(2650,.vote 4 5),(16599,.late 3 7),(16599,.late 3 8)],0x10000001ba6f1790100000019a8a565c100000017f1240f010000001085893b0100000010b21c5d010000000c5e020c010000000fc4a902810000000c5e020c010000000c5e020c0100000009468189010000000590b41f0100000003b5cd6a0100000009468189010000000590b41f010000000590b41f0100000003b5cd6a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,47],⟨[0,1,2],[3,5]⟩⟩,[(38916,.vote 3 4),(32446,.vote 4 5),(14319,.late 3 7),(14319,.late 3 8)],0x100000018010c53010000001648d81dc100000014cdb559010000000e670765010000000e15184c010000000aab21ec010000000e670765010000000aab21ec010000000b33b06b01000000080059710100000004cd027701000000033356fa0100000004cd027701000000033356fa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,55],⟨[0,1,2],[3,5]⟩⟩,[(27684,.vote 3 4),(24105,.nested 3 4),(24105,.late 3 7),(24105,.late 3 8)],0x100000022141134c10000001f2f0408010000001d5d2e3181000000113dc1e0010000001efaf85e8100000011f5a9f4010000001997abc8810000000d783f770100000019d1244ec10000000d783f77010000000814f2e10100000005634c96010000000ed1129c8100000005634c9601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,63],⟨[0,1,2],[3,5]⟩⟩,[(41399,.vote 3 4),(19534,.nested 3 4),(19534,.late 3 7),(19534,.late 3 8)],0x10000001b9dbbce81000000194534f00100000017cbb50d010000000df8c84001000000191b07d3010000000e8dd0980100000014bd493f010000000aea5c720100000014bd493f010000000aea5c7201000000068c9dde01000000045dbe9401000000045dbe9401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,95],⟨[0,1,2],[3,5]⟩⟩,[(54043,.vote 3 4),(14855,.wait 5 6 5),(31103,.late 3 8)],0x1000000163b314d31000000145d192c9100000012e931af51000000102fe65d41000000102fe65d410000000e51c480610000000c8e28b50100000008ec70e50100000008ec70e501000000071b94fd010000000d3ad602d100000006f3ba5a0100000003a1bda841000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,7,31,127],⟨[0,1,2],[3,5]⟩⟩,[(54784,.vote 3 4),(5354,.nested 3 4),(19931,.late 3 8),(19931,.late 5 8)],0x1000000212bd0f121000000212bd0f1210000001e10040dc100000014e0e30401000000180513d18100000011d1d8080100000019d4ff3f01000000109f7c4c010000001350cab3010000000d5d6206010000000d5d62060100000008e8ec0401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,39],⟨[0,1,2],[3,5]⟩⟩,[(5688,.gap 3 5),(14064,.nested 3 5),(18614,.nested 4 5),(19183,.successor 5),(42451,.late 3 7)],0x10000001e4aaab3c10000001bbe2387a10000001c9ab1fc410000001155f9d381000000115604d00100000007cd1bc4010000001767484f810000000d007a74410000000d00839c01000000053367d8010000000d007a74410000000533608501000000053367d801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,7,47],⟨[0,1,2],[3,5]⟩⟩,[(2539,.vote 3 4),(17233,.vote 4 5),(24686,.nested 4 5),(12343,.successor 5),(43200,.late 3 7)],0x10000001f32d13e810000001c9ac6b6810000001c708f3e010000001823cf40010000000dcb4dac010000000a587a4101000000174630a181000000113e2a3ec10000000a587a410100000006e5a6d60100000006e5ae2901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,55],⟨[0,1,2],[3,5]⟩⟩,[(29712,.gap 3 5),(3343,.nested 3 5),(16527,.successor 5),(50418,.late 3 7)],0x100000021fe9c0ac10000001ef79e42010000001e4ce429010000000f2672148100000019401b66c10000000b5cd4a50100000019402c7dc10000000b5ce34b0100000012f020e921000000079342320100000007933e8881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,63],⟨[0,1,2],[3,5]⟩⟩,[(50137,.vote 3 4),(9548,.gap 3 5),(4774,.successor 5),(17771,.late 3 7),(17771,.late 5 7)],0x10000001923224ae10000001923224ae100000016c404a8010000000dc11e4001000000106c0b5a010000000a50d6b0010000001353bd18010000000a50d6b0010000000c732df80100000006e08f2001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,3,3],⟨[0,1,2],[5]⟩⟩,[(789,.height 7),(26690,.vote 5 6),(10458,.vote 5 7),(12988,.vote 6 7),(6082,.wait 4 5 4),(10187,.nested 5 6),(13471,.nested 6 7),(19335,.late 5 8)],0x1000000110cd3222100000010e3994ec10000000f5d623a010000000ca38a7dc10000000b26df2b0100000008ebe96581000000076f5013810000000475fdda810000000a5bfaf961000000096ad8f081000000076f50138100000005f2a4c0c10000000475fdda8100000003b7aed3e1000000017cb00e010000000a5bbae321000000096aa20201000000076f224cc100000005f276fa010000000475d93b8100000003b797f081000000017c9dbe81000000052792c86100000004f4c8c68100000003b797f081000000023aec9dc1000000017c9dbe81000000017ca89b81000000000000000,0x2020003500020000350100200,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,7,7,15,3,5],⟨[0,1,2],[]⟩⟩,[(13254,.height 7),(1523,.vote 4 5),(40136,.vote 5 6),(26116,.vote 6 7),(134,.successor 3),(3660,.both 4 5),(5963,.nested 5 6),(9214,.both 6 7)],0x10000000b8d366e410000000b37e945c100000009f2e463c100000008560e67e10000000733d0a90100000005cc1f21c100000004d4cc6db100000002fc9e7c410000000636a1cbb1000000050cb2f6910000000478ae4ee10000000330f57b61000000026a68c971000000026a6d5d51000000010dec08c10000000679431e6100000005bb3440c100000004a55449410000000383168a6100000002a25b07810000000231fe57d100000000e0c66ac10000000312b7c1810000000273643e610000000151267f8100000000e0ce320100000000e0d1db81000000000000000,0x7dcd88410010010000,8⟩,
  ⟨⟨[0,0,1,7,7,15,3,7],⟨[0,1,2],[5]⟩⟩,[(4867,.height 4),(33357,.vote 5 6),(15359,.vote 6 7),(2510,.wait 4 5 4),(8098,.nested 5 6),(14635,.both 6 7),(21173,.late 5 8)],0x1000000136c22c6c100000014003316c1000000119565a2610000000e76c6c1210000000cc330a8c10000000a35c3f6610000000882211d21000000051aea91a10000000a58c45d61000000095bd419f100000007a840f01100000005ac11dd5100000004410f8b9100000004410e68f100000001b3a867e10000000ac6c402e10000000881f9559100000006ce633d31000000051acabec10000000440fc197100000001b399c1e100000005abf6bd410000000440f8f0e1000000028d62d88100000001b3973b0100000001b3965281000000000000000,0x4075002001a8020100,6⟩,
  ⟨⟨[0,0,1,7,7,15,3,15],⟨[0,1,2],[5]⟩⟩,[(2730,.height 6),(35793,.vote 5 6),(11496,.vote 6 7),(6478,.both 4 5),(10365,.nested 5 6),(13591,.both 6 7),(19546,.late 5 8)],0x1000000115771316100000011b67532410000000fad7987110000000d366728010000000b54156581000000095395cf2100000007c59f8a1100000004a9c7a62100000009a5cf1ea100000008c2d2f20100000006fea38a91000000051c5111b100000003e2ccf90100000003e2c86521000000018de8556100000007c5b9fd3100000004a9dccf0100000003e2dab4a1000000018df6fb6100000003e2d088c1000000018deed841000000018deb2ec1000000000000000,0x835000835008000,6⟩,
  ⟨⟨[0,0,1,7,7,15,3,23],⟨[0,1,2],[5]⟩⟩,[(1254,.height 6),(49169,.vote 5 6),(11748,.vote 6 7),(437,.successor 4),(6235,.nested 5 6),(11900,.both 6 7),(19257,.late 5 8)],0x10000000f4bb185e10000000fe87570410000000defc1d3410000000b52cf56410000000d10e16dc10000000a73ea2e010000000618ea5c410000000539fbae81000000080985a0e1000000078c90540100000005ce9742c100000005ce9df981000000045af82101000000029cfba4c100000001be03718100000006f7d560810000000539dfd98100000001bdf4cb81000000029cf163c100000001bdf64281000000000000000,0x369c00003323800100000,7⟩,
  ⟨⟨[0,0,1,7,7,15,3,31],⟨[0,1,2],[5]⟩⟩,[(1821,.height 6),(5407,.vote 4 5),(45266,.vote 5 6),(13626,.vote 6 7),(383,.successor 4),(5786,.nested 5 6),(10430,.both 6 7),(17280,.late 5 8)],0x1000000100c17e0a100000010971328e10000000ebeddb2c10000000c521b5ae10000000bf4147e4100000009b32b48c100000005a880842100000004d99dbc4100000007ef65b0210000000771115da100000005fe42cd01000000057cb5a551000000040ab24b31000000026cd4a761000000019de902c100000004d9704081000000019dcbb6c1000000019dd8d301000000000000000,0xd3000001a38000000,7⟩,
  ⟨⟨[0,0,1,7,7,15,3,47],⟨[0,1,2],[5]⟩⟩,[(1933,.height 6),(8667,.vote 4 5),(42252,.vote 5 6),(15230,.vote 6 7),(208,.successor 3),(5670,.both 4 5),(4369,.nested 5 6),(7792,.wait 6 7 6),(13879,.late 5 8)],0x10000000d4feb1ea10000000dbcefa6c10000000c3e95f2610000000ae25f94410000000829bf2b2100000006cd7de34100000006cd7a81310000000414e5800100000005d449dfa100000005711a696100000004c309c14100000002b88f0e21000000020a737c410000000366bbedb1000000015c4d0a010000000366b9e831000000015c4b6c01000000015c494dc1000000000000000,0x30000003250800000002,6⟩,
  ⟨⟨[0,0,1,7,7,15,3,63],⟨[0,1,2],[5]⟩⟩,[(6097,.vote 4 5),(48546,.vote 5 6),(35355,.vote 6 7),(48,.wait 6 7 6),(9954,.late 5 8)],0x10000000a16a95c410000000aaf68fb010000000992c0af0100000008cd0e508100000007c766ac0100000006aa7c6c01000000058c11a2010000000470a7ec0100000006b9e87441000000063780510100000005734e7c81000000046da6d80100000003523d220100000003523d22010000000236d36c010000000003011401000000000000000,0x28000000000001000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,3,67],⟨[0,1,2],[5]⟩⟩,[(9009,.nested 4 6),(40540,.nested 5 6),(19444,.successor 6),(31007,.late 5 8)],0x10000001e71116ee1000000193049b8010000001947deb4c100000012420d9e0100000012c95286010000000d05b14b0100000004366b7081000000017e6ed501000000255f387a410000001f0502412100000016ce2dab610000001773921001000000107eed56010000000660847fe10000000295a3e2010000001c57cbede1000000174867a5c1000000105c65010100000010fd785b010000000b53a5920100000002845fb781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,3,71],⟨[0,1,2],[5]⟩⟩,[(9006,.nested 4 6),(40527,.nested 5 6),(14982,.successor 6),(35485,.late 5 8)],0x10000001f30d4e3210000001b346e49810000001a4c1f76410000001345f67b8100000013cc47dbc10000000e083345810000000539a4860100000002800a19010000002a43294421000000232e9434410000001a2c4885a10000001ba219d94100000013e1e28f2100000008dfb01fc1000000049530ea010000001746794341000000105b091a8100000010fc134cc10000000b52b78881000000028428c901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,3,79],⟨[0,1,2],[5]⟩⟩,[(8809,.nested 4 6),(40736,.nested 5 6),(16420,.successor 6),(34035,.late 5 8)],0x10000001ee2a067610000001a7d7b920100000019e7e30fc100000012e1fc0001000000138ca4f7010000000dc1c6b50100000004d62de081000000022c0a31010000002909afe6a10000002231037c01000000194d2d59410000001acecea981000000132601548100000007ff824ae100000003eff03a01000000104dcda7010000000b61aa70010000000276119b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,3,87],⟨[0,1,2],[5]⟩⟩,[(5764,.height 5),(20740,.nested 5 6),(10370,.successor 6),(10534,.late 5 6),(52592,.late 5 8)],0x100000034d58ec1c10000003525d2d2010000002f2fe59d0100000025bfe7f60100000028e54b29010000001f754b110100000012dfeca8010000000e27f17e010000002e8af44dc100000028e54b29010000001f754b11010000001f754ff3010000001797fa21810000000e27f17e01000000096ff654010000000e28077701000000097004fa01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,3,95],⟨[0,1,2],[5]⟩⟩,[(4665,.height 5),(19977,.nested 5 6),(9989,.successor 6),(12872,.late 5 6),(52497,.late 5 8)],0x100000035155ec62100000035a8d46b010000002f81d0aec1000000260173bf0100000029ce59a2c10000001fabd885410000001300b9df810000000e408c52010000002f61cbe52100000029ce4520c10000001fabc76e4100000021412ba4a100000017c0d607e10000000e407dac01000000098053c8010000000980577181000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,7,7,15,3,111],⟨[0,1,2],[5]⟩⟩,[(10302,.gap 4 6),(39292,.nested 5 6),(22339,.successor 6),(28067,.late 5 8)],0x10000001c8b8695e1000000170aa0d401000000177fc9810100000010c49f2201000000118f9c77010000000bfb303201000000034e4a640100000000d257a8010000001f87ef0fe100000019ef8c1f01000000129be61b0100000013071783010000000ce6056201000000047a8e11010000000147c24001000000024d7c3401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,3,127],⟨[0,1,2],[5]⟩⟩,[(2264,.height 7),(21738,.nested 5 6),(10869,.successor 6),(65130,.late 5 8)],0x1000000385120746100000038c5a73c01000000330ff13c8100000028b23353810000002ab8798c8100000020dc4d31c10000001944c5dc0100000012f39465010000003029f1fb410000002ab8798c8100000020dc4d31c1000000226101dc81000000190667100100000012f39465010000000ca262ee01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,5,3],⟨[0,1,2],[]⟩⟩,[(12550,.height 7),(1736,.vote 4 5),(36708,.vote 5 6),(32738,.vote 6 7),(115,.successor 3),(3138,.both 4 5),(5113,.nested 5 6),(7901,.both 6 7)],0x10000000adc0901a10000000b252d5f2100000009a36fcf010000000825ac0bc1000000071a61eba100000005c407ec6100000004ce030f41000000031741176100000005ca9498a100000004a9384d110000000448ed56d1000000030d18fc810000000267055ed1000000026700caf1000000012b3f472100000005996c419100000004f672b281000000040e4e92d100000003030472b100000002424a170100000001e1e4dd7100000000c0c2892100000002a29b10a1000000022c683c0100000001211e1be100000000c0c504c100000000c0c15b41000000000000000,0x1e7562104002000040000,7⟩,
  ⟨⟨[0,0,1,7,7,15,5,5],⟨[0,1,2],[3]⟩⟩,[(24953,.vote 5 6),(3169,.vote 5 7),(13997,.vote 6 7),(7060,.wait 4 5 4),(11825,.nested 5 6),(15637,.nested 6 7),(23359,.late 3 8)],0x1000000139a9907c100000013bc62d82100000011d5a954c10000000eaba277e10000000cf1c050010000000a5b02728100000008a13e9d21000000052d86b7810000000a9e452fc10000000a7d1d4481000000084c4ec24100000006761b89c100000004d89606e10000000450a842c100000001b9db3c010000000bf8084a210000000aee3c64c100000008a12325e100000006e740fe01000000052d70be8100000004509a872100000001b9d03f8100000005edaf6be100000005c0cba64100000004509a87210000000296b85f4100000001b9d03f8100000001b9de9301000000000000000,0x2000014000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,5,7],⟨[0,1,2],[3]⟩⟩,[(22073,.vote 5 6),(12487,.vote 6 7),(7489,.wait 4 5 4),(12545,.nested 5 6),(19317,.both 6 7),(26089,.late 3 8)],0x10000001516fe8e81000000148aabd1c100000012eba678410000000f904937d10000000dbb93df010000000afc74fa210000000927ab3fa1000000057e3730610000000ac6c465410000000a121d93d1000000083d556711000000061a824ef10000000493e0e8010000000493d2975100000001d4bd10210000000b98b237c10000000927b37f610000000752fe2691000000057e3dc9c10000000493d2975100000001d4bd1021000000061a7b07610000000493dad71100000002bf257e4100000001d4c3a98100000001d4b835c1000000000000000,0x140000,5⟩,
  ⟨⟨[0,0,1,7,7,15,5,15],⟨[0,1,2],[3]⟩⟩,[(29392,.vote 5 6),(10802,.vote 6 7),(7060,.both 4 5),(11296,.nested 5 6),(17582,.both 6 7),(23869,.late 3 8)],0x1000000132e97ba8100000012ab3ad76100000011084f13210000000e662abec10000000c4cdc7f010000000a2a00b841000000087859cbf10000000515030c410000000a495c3121000000097f416241000000079f8a6aa100000005863d82f1000000043c32b191000000043c32b19100000001b1b090c1000000087840c4210000000514ef0601000000043c20621100000001b1a1eac1000000043c2bf94100000001b1ab308100000001b1ab3081000000000000000,0x41a80000,5⟩,
  ⟨⟨[0,0,1,7,7,15,5,23],⟨[0,1,2],[3]⟩⟩,[(4937,.vote 4 5),(39889,.vote 5 6),(12316,.vote 6 7),(512,.successor 4),(6653,.nested 5 6),(13944,.both 6 7),(21748,.late 3 8)],0x10000001299329a0100000011e4b7e901000000108689f9410000000dbcc462010000000df1059d410000000b27398c8100000006817a32810000000593a16b0100000008c4f43c810000000854b1a74100000006bf747b41000000063240d34100000004a5b1c7a100000002c9cb158100000001dbe55b01000000076f62dec10000000593897b8100000001dbd6b50100000002c9ca1a4100000001dbdc1181000000000000000,0x34c0000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,5,31],⟨[0,1,2],[3]⟩⟩,[(5527,.vote 4 5),(41580,.vote 5 6),(13109,.vote 6 7),(476,.successor 4),(6176,.nested 5 6),(12944,.both 6 7),(20188,.late 3 8)],0x10000001194c9900100000010ed4213810000000fa8374d010000000d119ee8010000000cba6a1a010000000a5a468201000000060a0b3f01000000052d1ebe010000000853cfa38100000007eb9f5201000000065e94110100000005d398b38100000004504f9081000000029698650100000001b9b4ea01000000052d27c40100000001b9b4ea0100000001b9bdf001000000000000000,0x1a60000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,5,47],⟨[0,1,2],[3]⟩⟩,[(11905,.vote 4 5),(37323,.vote 5 6),(12477,.vote 6 7),(6024,.wait 4 5 4),(4820,.nested 5 6),(10431,.wait 6 7 6),(17020,.late 3 8)],0x10000000ed9c609c10000000e511725810000000d41764be10000000bc86548c100000008d64cf7a1000000075d3bf481000000075d298b51000000046b19ee4100000006375a078100000005e43f97010000000527b4fd0100000002f22315010000000235987b0100000003ae9153010000000179068e0100000003ae99285100000001790cd2410000000179074e01000000000000000,0x195080000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,5,63],⟨[0,1,2],[3]⟩⟩,[(5701,.vote 4 5),(49461,.vote 5 6),(19619,.vote 6 7),(3880,.gap 1 2),(6897,.wait 6 7 6),(14442,.late 3 8)],0x10000000d1db010610000000e20be76610000000c7105f4410000000b12e0f3e10000000a1e37e561000000086e85358100000005e6fd10c1000000050f1fd5c100000005b250934100000004da6d86010000000437522701000000035f74ec01000000028797b101000000028797b10100000001afba760100000001afaae9c1000000000000000,0x1100000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,5,69],⟨[0,1,2],[3]⟩⟩,[(10779,.gap 4 6),(38805,.nested 5 6),(16809,.successor 6),(33607,.late 3 8)],0x1000000199b888d810000001d83e0c76100000018d07e67410000001218868381000000129af022410000000d175bff8100000004a896bc01000000021033ba01000000267b9532f100000020bca148c10000001844df4ce100000019824ac2c1000000123eec87e100000007b475f38100000003c13074010000001ae4da8d61000000164945ed410000000fa91bc98100000010435328410000000ad78cc5810000000268c78201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,5,71],⟨[0,1,2],[3]⟩⟩,[(10777,.gap 4 6),(38796,.nested 5 6),(15285,.successor 6),(35142,.late 3 8)],0x10000001a4dca19010000001dc734d4c1000000192b2aaf010000001272f2b50100000012f4a364010000000d70c08501000000050282c1010000000268fac701000000287d61e6c100000021c1a9a001000000191e9407010000001a87aafe010000001318ea8001000000088f1d4b0100000004703a06010000001648057e010000000fa83c660100000010425bf7010000000ad6e7fa010000000268aa3601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,5,79],⟨[0,1,2],[3]⟩⟩,[(10560,.gap 4 6),(39024,.nested 5 6),(16637,.successor 6),(33779,.late 3 8)],0x100000019a5d19c010000001d84cf79e100000018d280ee010000001218f80a0100000012bc46ae010000000d30dd8a0100000004a5e64201000000021a0b42010000002762d612e100000020dde585010000001851ba9f0100000019c9270501000000126b1bdf0100000007bd66c50100000003d4df84010000000f9fb5c8010000000ae736c801000000025c3f8001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,5,87],⟨[0,1,2],[3]⟩⟩,[(19844,.nested 5 6),(9922,.successor 6),(17753,.late 3 6),(52481,.late 3 8)],0x100000035bfbf1e0100000034dbc4e8410000002f90244901000000260cecc20100000029389b49010000001fb566330100000013067db4010000000e44de47010000002e843be84100000029389b49010000001fb56633010000001fb561510100000017c80ad1810000000e44de470100000009833eda010000000e44c84e010000000983303401000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,7,7,15,5,95],⟨[0,1,2],[3]⟩⟩,[(19146,.nested 5 6),(9573,.successor 6),(18887,.late 3 6),(52393,.late 3 8)],0x100000036375dad0100000035255af0010000002fdadb7b810000002648b10d010000002a1cbb6e810000001fe739538100000013245c30010000000e5b4524010000002f673ae3010000002a1cbb6e810000001fe7395381000000217f9482c100000017ed6a14410000000e5b45240100000009922e1801000000099226c501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,5,111],⟨[0,1,2],[3]⟩⟩,[(12078,.gap 4 6),(37556,.nested 5 6),(20538,.successor 6),(29828,.late 3 8)],0x10000001816a61c010000001cfc96f88100000018197b3501000000116be08401000000112fd2fb010000000bdbc634010000000410ab22010000000133aca60100000021d5c23a810000001bfdcdcd01000000141923c30100000013e47a51010000000d9b94e00100000005f85bc401000000021393fc0100000002b31bd401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,5,127],⟨[0,1,2],[3]⟩⟩,[(20920,.nested 5 6),(10460,.successor 6),(68620,.late 3 8)],0x100000039942e540100000038bf96c64100000033a9d76e01000000294453c6010000002b37195201000000214e470d0100000019ffe24001000000137fe9b0010000003084727b810000002b37195201000000214e470d0100000022c45b360100000019583a5401000000137fe9b0010000000cfff12001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,3],⟨[0,1,2],[5]⟩⟩,[(25445,.vote 5 6),(23365,.vote 6 7),(6243,.wait 4 5 4),(10458,.nested 5 6),(13830,.nested 6 7),(20659,.late 5 8)],0x100000010decef3a10000001156865ac10000000fc5f0fd610000000cf9868c510000000b72cda5010000000928a30d0100000007a1cc9bd100000004944ddd0100000008653a841100000006de6bdc61000000051694b18100000003d0ee9ac100000003d0de01110000000186c22e010000000a006524a100000009aae8456100000007a1deeb51000000061b26040100000004945c830100000003d0e728d10000000186c9810100000005168bc26100000003d0e728d1000000024a2e41810000000186c981010000000186bc3941000000000000000,0x8100190000019000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,7,5],⟨[0,1,2],[3]⟩⟩,[(22939,.vote 5 6),(2220,.vote 5 7),(15033,.vote 6 7),(7294,.wait 4 5 4),(12218,.nested 5 6),(16158,.nested 6 7),(24136,.late 3 8)],0x100000014418aef0100000013b5aeb901000000126d8aa9410000000f288dd2e10000000d600b2d010000000ab33aad0100000008eaa4e1e1000000055999ad010000000a8d6b4da100000008659a15410000000670c3bd8100000004d491e3c100000004754654a100000001c8813c010000000baf692b010000000b4b85b94100000008eac980e1000000072246db010000000559b6f901000000047561cbe100000001c897350100000005f1c01a4100000004754f7c6100000002acccd68100000001c8888f0100000001c883d481000000000000000,0x20028000,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,7],⟨[0,1,2],[3,5]⟩⟩,[(16612,.vote 5 6),(7816,.vote 5 7),(4691,.vote 6 7),(8645,.wait 4 5 4),(14481,.nested 5 6),(19150,.nested 6 7),(28606,.late 3 8)],0x100000017bcb0b4810000001604fa6b41000000159203852100000011b204c5910000000f94f3e0010000000c6950f1c10000000a4c31fd2100000006120b15410000000d62d629e10000000a9164e3d1000000087453fe4100000006573e89810000000548af3ff1000000021d13a0010000000d62ec22e10000000a917733510000000874664dc100000006574d2f810000000548b867b1000000021d1af301000000070b9b49e10000000548b3d3d1000000032ba2ee41000000021d174981000000021d122cc1000000000000000,0x30,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,15],⟨[0,1,2],[3,5]⟩⟩,[(32289,.vote 5 6),(12075,.vote 6 7),(6568,.both 4 5),(10508,.nested 5 6),(16356,.both 6 7),(22204,.late 3 8)],0x100000011d807ff010000001082b9f4810000000fd82271c10000000d65074a010000000b7127d4010000000974755f8100000007e11c3ca100000004ba3dbf8100000008d59a052100000007176039c100000005237ea22100000003f08122e100000003f0937261000000019369ea8100000007e114954100000004ba37a00100000003f0937261000000019369ea8100000003f08bcb01000000019363cb010000000193727101000000000000000,0x8d40000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,23],⟨[0,1,2],[3,5]⟩⟩,[(8391,.vote 4 5),(40318,.vote 5 6),(13410,.vote 6 7),(453,.successor 4),(5881,.nested 5 6),(12325,.both 6 7),(19223,.late 3 8)],0x1000000114876a8a10000001020fb07010000000f736e6c710000000d517f38f10000000c528bf70100000009dba21c2100000005c021343100000004edce66610000000764dd2691000000066a2d7601000000057a1bc9f1000000041b942d810000000276f02c1100000001a49f042100000006925f689100000004edc50fc100000001a4905e210000000276f67d4100000001a4a45381000000000000000,0x1a60000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,31],⟨[0,1,2],[3,5]⟩⟩,[(9109,.vote 4 5),(42081,.vote 5 6),(14111,.vote 6 7),(365,.successor 4),(92,.both 4 5),(5426,.nested 5 6),(11292,.both 6 7),(17524,.late 3 8)],0x10000000fe12317c10000000ed3c520410000000e34f679c10000000c60ee93210000000b0a077dc100000008fb1f4601000000053d044c41000000047d8d7081000000072870240100000005fcc98681000000050d5d180100000003be079101000000023ebc7741000000017f340781000000047d832f81000000017f256181000000017f386c81000000000000000,0xe98000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,7,47],⟨[0,1,2],[3,5]⟩⟩,[(11537,.vote 4 5),(42961,.vote 5 6),(16948,.vote 6 7),(188,.successor 3),(5113,.both 4 5),(1777,.nested 5 6),(6642,.wait 6 7 6),(14834,.late 3 8)],0x10000000db98005210000000cd57b5c610000000c3fc2e8f10000000b05b6096100000008919f4951000000075795432100000007a4ffaba100000004e386e98100000005358ab7b10000000498814ce100000002c16e0191000000022467702100000003d28707c100000001d4c0000100000003111faba1000000013a06e981000000013a126ca1000000000000000,0x19282000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,63],⟨[0,1,2],[3,5]⟩⟩,[(9079,.vote 4 5),(47485,.vote 5 6),(33170,.vote 6 7),(21,.both 6 7),(10245,.late 3 8)],0x10000000b50f44c910000000ab3799fb10000000a2be2fba100000009282266a10000000802fa799100000006ddd28c8100000005b7e39831000000049382b26100000006ba59f31100000005b6995e110000000492168e11000000036d93be11000000036d93be1100000002491c3c2100000000014a3a21000000000000000,0x1200000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,7,71],⟨[0,1,2],[3,5]⟩⟩,[(10789,.gap 4 6),(38841,.nested 5 6),(15441,.successor 6),(34930,.late 3 8)],0x10000001a28530881000000180f676fc100000019108d544100000012599d1c8100000012dec5db410000000d5c82a28100000004ebbcad010000000257fc310100000021aa09a6c10000001909ff2ae10000001a6dfbacc100000013029e2fe10000000875a6bd01000000045b2b6601000000164e90e8410000000facd3ef8100000010472fed410000000ada1ff381000000026959fe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,79],⟨[0,1,2],[3,5]⟩⟩,[(10586,.gap 4 6),(39054,.nested 5 6),(16697,.successor 6),(33663,.late 3 8)],0x1000000198c0a7d010000001786989c6100000018bdf9cd810000001205d4230100000012aa7007810000000d21288b01000000049588ce01000000020e99920100000020d47daec1000000184b8ac24100000019bb489ac1000000126133dc4100000007b2ac300100000003cacd64010000000fa4d4d1010000000ae95c1901000000025dbc5c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,7,87],⟨[0,1,2],[3,5]⟩⟩,[(20858,.nested 5 6),(10429,.successor 6),(16105,.late 3 6),(52607,.late 3 8)],0x100000035117b4d0100000030f1498e010000002f232dff8100000025b5bfdd0100000028da3295810000001f6cc5ab8100000012dae398010000000e242ab20100000028da3295810000001f6cc5ab810000001f6cc33a8100000017919356410000000e242ab201000000096d71cc010000000e241fb581000000096d6a7901000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,7,7,15,7,95],⟨[0,1,2],[3,5]⟩⟩,[(20203,.nested 5 6),(10102,.successor 6),(17170,.late 3 6),(52525,.late 3 8)],0x100000035820174010000003152b38b610000002f698a154100000025ee069a0100000029b90280410000001f9bad1dc100000012f6ffa3810000000e3940a50100000029b8edfe410000001f9b9c06c10000002130328ce100000017b4b664a10000000e3931ff01000000097b76aa01000000097b81a681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,111],⟨[0,1,2],[3,5]⟩⟩,[(12144,.gap 4 6),(37545,.nested 5 6),(20538,.successor 6),(29773,.late 3 8)],0x10000001805cfce81000000163c294ea1000000180a239841000000115e2fe081000000111d55b4410000000bccd34c810000000406487101000000012bce7d010000001c01a8bd4100000014181debc100000013dd00dd410000000d9612f68100000005f9252e8100000002106e520100000002b6e2a001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,7,127],⟨[0,1,2],[3,5]⟩⟩,[(22806,.nested 5 6),(11403,.successor 6),(42448,.late 3 8),(23343,.late 5 8)],0x10000003650bb3661000000352b0feb0100000032469cb58100000027f3158b810000002a12d2528100000020473a5a410000001850367001000000123c28d4010000002a12d2528100000020473a5a4100000021df07ef81000000189b5f2901000000123c28d4010000000c281b3801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,3],⟨[0,1,2],[5]⟩⟩,[(17836,.vote 4 5),(20316,.vote 5 6),(28072,.vote 6 7),(4248,.both 4 5),(6797,.nested 5 6),(9086,.nested 6 7),(13646,.late 5 8)],0x10000000bbf5723810000000c0f1f05c10000000ad2a085c10000000a316811010000000731f45dc1000000061da2e6810000000518adb481000000030ecdf3010000000518b60e01000000028c58f0a1000000028c545cc10000000104ece00100000006a6b6c381000000063c7695c1000000061db4910100000003a0b74dc1000000030edc4681000000028c5d84810000000104f43301000000030ed7f8010000000104f3e0810000000104f03701000000000000000,0x840000008210000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,5],⟨[0,1,2],[3]⟩⟩,[(21667,.vote 5 6),(30819,.vote 6 7),(5976,.both 4 5),(9561,.nested 5 6),(12781,.nested 6 7),(19196,.late 3 8)],0x10000000fd16355c10000000f61275ec10000000e142b67010000000c301abda10000000a1f1b4301000000089a6a2781000000072b618821000000044d38d7810000000673c9a9410000000395a2e7a10000000395b0a341000000016f11ba0100000008ed5799c10000000857e47f01000000072b5cb2a1000000051a5d3801000000044d34f9810000000395b53721000000016f1563810000000395a739e1000000016f0a3281000000016f152f01000000000000000,0x2c80000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,7],⟨[0,1,2],[3,5]⟩⟩,[(15582,.vote 5 6),(22252,.vote 6 7),(7819,.both 4 5),(12510,.nested 5 6),(16722,.nested 6 7),(25115,.late 3 8)],0x100000014b1f11ba1000000132fe41c81000000126b7174110000000ff220e5710000000d3dfd21f10000000b41763ee1000000096145471100000005a0b9af01000000087135222100000004b0a4701100000004b0ad97d100000001e04056010000000aea701c1100000009613fb87100000006ad1bf4f100000005a0b53ce100000004b0a4701100000001e039030100000004b0b130f100000001e04336e100000001e04a89e1000000000000000,0x5000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,15],⟨[0,1,2],[3,5]⟩⟩,[(19503,.vote 4 5),(29105,.vote 5 6),(34080,.vote 6 7),(1171,.both 4 5),(1874,.nested 5 6),(2505,.nested 6 7),(11761,.late 3 8)],0x10000000c0dda6ba10000000b591232410000000abfd4ab1100000009f632e9210000000819efa031000000070cbcb8e10000000542fee421000000046b349f8100000003795e5b6100000002a18cc3c100000002a17e1dc10000000211a1f00100000001afab292100000000d7d6e8e100000000b3d68bf10000000047f0bf8100000000d7d8eaa10000000047f569e10000000047ee16e1000000000000000,0x32608000200000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,3],⟨[0,1,2],[5]⟩⟩,[(7297,.vote 5 6),(5001,.vote 6 7),(30750,.vote 7 8),(454,.successor 4),(5900,.nested 5 6),(12366,.both 6 7),(15429,.nested 7 8),(22803,.late 5 9)],0x100000015349e465100000015b66abaf100000013a55d1bb100000010e1d29f51000000112007c6c10000000e6c9cc2810000000aff870e6100000009147c17410000000a7074d041000000083ddf46d10000000697d267a100000004f1e5984100000009d16d4861000000083deb3261000000041eec7171000000041eee418100000001a5f194010000000cf6e662510000000c3a9e01b10000000a4a0c4f510000000b5b3a40c100000009772c161100000005c4ea79e100000004f203a741000000057ea01441000000041f0354d10000000278f675a100000001a6027041000000060f94db2100000004f1fdc78100000001a5fec6c100000001a6003a01000000000000000,0x400004000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,5],⟨[0,1,2],[3]⟩⟩,[(5677,.vote 5 6),(2067,.vote 6 7),(24374,.vote 7 8),(542,.successor 4),(7032,.nested 5 6),(14739,.both 6 7),(18390,.nested 7 8),(27180,.late 3 9)],0x10000001909494ed1000000186e909b510000001692b3dd5100000013315e09110000001316f3849100000010089b4a210000000caca762110000000a2b8e00f10000000c717d44c100000009d2d377d100000007dbe50af100000005e4e49be10000000bb3d6c4f100000009cb0348d100000004e971359100000004e96b6a0100000001f6f7c4010000000ef2507f910000000e11efa3910000000bc20adb810000000c369056910000000a23b3fe2100000006c7c0161100000005422296f1000000068c95f8c100000004e9680dd100000002f279a0f100000001f6f513e1000000073177d4a100000005dd12981100000001f6fc66e100000001f6f7c401000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,7],⟨[0,1,2],[3,5]⟩⟩,[(4635,.vote 5 6),(14771,.vote 7 8),(643,.successor 4),(8349,.nested 5 6),(17499,.both 6 7),(21833,.nested 7 8),(32270,.late 3 9)],0x10000001d007a5a210000001b107202e10000001a13c8b3e10000001628f88b3100000015cc413b910000001245b78ca10000000ec614ffd10000000ba9e0d2110000000ec6169d410000000ba9e22a910000000954b1cf3100000006ff8a2d610000000da22d78a10000000b4638e59100000005d4f746d100000005d4f89f61000000025535be010000001059d9a2310000000d9b28ca210000000da20522910000000b461652a100000007c673c5d100000005d4da771100000007c675634100000005d4dbcf91000000037fab743100000002551eb161000000082ff5f701000000069bd32cb1000000025529ade100000002552ac181000000000000000,0x80,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,23,15],⟨[0,1,2],[3,5]⟩⟩,[(16367,.vote 5 6),(13702,.vote 6 7),(19994,.vote 7 8),(908,.successor 4),(4705,.nested 5 6),(9862,.both 6 7),(14836,.both 7 8),(19627,.late 3 9)],0x10000001283887f810000001155d71a61000000106bfa72810000000e760e67610000000f1b4dc4010000000d2566d3c10000000933db29a100000007e33dcbc100000008536dba410000000692abc37100000005422f0b6100000003f19be34100000007e0606c010000000692bd6ee100000003496082d10000000349556581000000015089fe81000000088ba16e2100000007e33ed9c10000000499f82ee100000003f19fd0410000000461cfbec1000000034952c73100000001f8d60f21000000015087e64100000003f1a7270100000001509003c10000000150871f81000000000000000,0x8000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,23],⟨[0,1,2],[3,5]⟩⟩,[(25024,.vote 3 4),(8011,.vote 5 6),(8891,.vote 7 8),(6144,.nested 5 6),(12876,.both 6 7),(15688,.nested 7 8),(23367,.late 3 9)],0x100000013dff12be10000001278c2a84100000011436826e10000000eede4aba1000000103b1e72610000000dbb3dc4810000000999ef0041000000089508e4c1000000099a127701000000089526726100000005c7219cc10000000526445b810000000a391f82c10000000894f69541000000044a7222e1000000044a8fb08100000001b7655a010000000a393df70100000008950ff621000000044a8b83c1000000044aa9116100000001b779a781000000064f89d14100000005262cb70100000001b75c5b8100000001b7740001000000000000000,0x88200000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,31],⟨[0,1,2],[3,5]⟩⟩,[(19400,.vote 5 6),(19675,.vote 6 7),(20351,.vote 7 8),(3643,.nested 5 6),(7636,.both 6 7),(10833,.both 7 8),(18461,.late 3 9)],0x1000000119b96a581000000107fd187a10000000f8b6a3e810000000da55b10010000000f99db01210000000da3bd22610000000930c7d10100000008b3ed97a1000000087af953d1000000074090de5100000005c0c5e48100000004c8af5f61000000079f8f3911000000062bbf4c6100000003a04ae92100000003a041d42100000001e209bda1000000061b962be1000000030dd05ec1000000028b78844100000001049be421000000030dc27f8100000001049896810000000104915281000000000000000,0x49088000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,47],⟨[0,1,2],[3,5]⟩⟩,[(6494,.vote 4 5),(29314,.vote 5 6),(26208,.vote 6 7),(22377,.vote 7 8),(377,.both 4 5),(1923,.both 6 7),(3582,.both 7 8),(9726,.late 3 9)],0x10000000be78e3bc10000000b520dda810000000ad215d5110000000a1dbb31a100000008f829bd9100000007e5f2458100000006a088139100000005ae2ab26100000004a561676100000003c48bf3410000000445b1ff51000000035355f72100000004015f3a71000000032a322531000000025adf52810000000202e3bd01000000016ea098c1000000019d55fcf1000000016248e82100000000b1208171000000007614c5a100000000761f5ce1000000000000000,0x6089102000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,63],⟨[0,1,2],[3,5]⟩⟩,[(8870,.vote 4 5),(28271,.vote 5 6),(29189,.vote 6 7),(21046,.vote 7 8),(997,.both 6 7),(1858,.both 7 8),(9770,.late 3 9)],0x10000000c9a4c3dc10000000c041eb8010000000b82c69fc10000000a8fe612410000000978173dc1000000085ca9682100000006faaeccb1000000061d6ae0a100000005a1feeb5100000004ad007b0100000004c772229100000003d65be9e10000000440e56de100000003441aadf1000000024706b78100000002aaffdfa100000001cc8adf4100000000b7ca42e1000000003d462b61000000003d3dec21000000000000000,0x7110900208000000000c0000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,79],⟨[0,1,2],[3,5]⟩⟩,[(31043,.vote 5 6),(14804,.nested 5 6),(7402,.successor 6),(16168,.late 3 8),(28245,.late 3 9),(2337,.slope 7 8)],0x100000023fc6877010000002151b8b5210000001f05bdf0010000001c43c66601000000195e91dd0100000016bfed4b01000000114561c7810000000d5a377a01000000157184298100000011f5d23c810000000ceac2c30100000009b013e7010000001021be5b010000000e7a2b4c01000000063461fa010000000a573ba6810000000422ebfc010000000dc98c74010000000a5729570100000006344c01010000000422dd56010000000422dd5601000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,95],⟨[0,1,2],[3,5]⟩⟩,[(31066,.vote 5 6),(14799,.nested 5 6),(7400,.successor 6),(16161,.late 3 8),(28236,.late 3 9),(2338,.slope 7 8)],0x100000023f8ff0d41000000214e8e41610000001f02c9b6410000001c412db9c1000000195c2f830100000016bdd20c2100000011aba921010000000d58e1ae0100000017a3714fc100000011f402fac10000000dd17f5d8100000009af013e81000000102029b1410000000e78c812810000000633c0d8010000000a5636b9a1000000042276cc010000000a564909210000000422857201000000042281c881000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,111],⟨[0,1,2],[3,5]⟩⟩,[(63915,.vote 5 6),(9253,.late 3 8),(20972,.late 3 9),(5860,.slope 7 8)],0x100000017a51f9c0100000015d48676a100000014446119010000001203ebdb0100000010e3a296010000000e5b1cdb810000000bed1cae010000000a2b0b65010000000bed1cae010000000a2b0b6501000000088c5e2b0100000006ceb879810000000a222590010000000871c9f801000000051112c801000000051112c8010000000360b73001000000051128c1010000000360c5d601000000000000000,0x300100000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,127],⟨[0,1,2],[3,5]⟩⟩,[(60339,.vote 5 6),(8766,.late 3 8),(23519,.late 3 9),(7377,.slope 7 8)],0x10000001941aed80100000017516b7a2100000015a6007101000000133e409b01000000120a520a010000000f559864810000000deb2587010000000a4f7720010000000deb2587010000000a4f7720010000000a4f77200100000006b3c8b9010000000ad2f53c01000000090521b20100000005697a9e0100000005697a9e01000000039ba71401000000039bb5ba01000000000000000,0x800000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,151],⟨[0,1,2],[3,5]⟩⟩,[(13043,.vote 5 7),(743,.successor 4),(3111,.gap 5 7),(20218,.both 6 7),(18593,.late 3 6),(44291,.late 3 9)],0x10000002d859b2cd100000029befef3510000002693bce5d10000001fa1dec9f10000002426c192710000001d34e34b7100000015ee04016100000013810857c100000015ee03ab2100000013810801810000000c3a21a52100000009cd25a54100000023ead052b10000001d67447c61000000127054f6510000001270548a8100000009e659f20100000010a5aa94b10000000c20c8a3d100000004d9ea064100000004d9e9b001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,159],⟨[0,1,2],[3,5]⟩⟩,[(749,.successor 4),(15436,.gap 5 7),(20391,.both 6 7),(6454,.late 3 6),(56969,.late 3 9)],0x10000002f495761310000002b7a7228910000002848394b310000002147209de100000025d605dda10000001ed4e7c7a1000000177dfda811000000150bbf6921000000177e017cb1000000150bc33dc10000000db4d63eb10000000b428d2e610000002cb405056100000021c755661100000016086aa0b100000016086f6a810000000cbbcad6010000000c3b5ef43100000004e48a776100000004e48e4c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,23,191],⟨[0,1,2],[3,5]⟩⟩,[(10523,.vote 6 7),(1070,.successor 4),(29112,.both 6 7),(59294,.late 3 9)],0x100000030a0720f810000002d1104b2410000002a1ea4bf81000000239cd579010000002726330ac100000020a465bac10000001f1347ba810000001b95215b0100000015a457760100000012abeba4c1000000111ac9b7810000000d9ca745010000002c6aa4bf0100000022c68bba81000000194c55dec100000013e13eae010000000d40d4740100000006fc3d0b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,223],⟨[0,1,2],[3,5]⟩⟩,[(22739,.nested 5 6),(11370,.successor 6),(13048,.late 3 6),(52842,.late 3 9)],0x1000000368927c941000000329456c6810000002f2c07034100000029b6d6f5810000002a897d59c100000025144d4c01000000172cb3f901000000128a2a4f8100000025142c56810000001ee62281c1000000128a1800010000000de7920001000000245b63a6810000001ee63398c10000000de7a0a601000000172c996c2100000009450c00010000000945085681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,255],⟨[0,1,2],[3,5]⟩⟩,[(40170,.vote 5 6),(7085,.gap 5 7),(26373,.late 3 9),(26373,.late 5 9)],0x100000030910ae22100000030910ae2210000002c415af101000000265c47b3010000002748c478810000002163b13a810000001a9221370100000015998abe810000001cf23d7c0100000017944cf801000000153430b3010000001019d18c0100000025be8fb9010000001f0ec8640100000011af39ba010000001344a1e8010000000bca267c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,3],⟨[0,1,2],[5]⟩⟩,[(33395,.vote 7 8),(531,.successor 4),(6900,.nested 5 6),(14461,.both 6 7),(18044,.nested 7 8),(26668,.late 5 9)],0x100000016cc3bb7d1000000176408c25100000014f94f345100000011abb8fbe10000001173ee88410000000e7541bc610000000c356f0c7100000009a378fad10000000c358794c100000009a38d6c6100000007b5fcf19100000005c883f72100000008acaff9b100000004d1aa2de100000004d1be9f8100000001ed7820010000000dbb4393e10000000cdf1320610000000a9a5747f10000000ab4ca184100000008acd95c61000000066d06ac7100000004d1ccaad1000000066d1f34c100000004d1e11c6100000002e450a19100000001ed93b72100000004d1bc7d6100000001ed766b2100000001ed86c601000000000000000,0xc00000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,5],⟨[0,1,2],[3]⟩⟩,[(21560,.vote 7 8),(626,.successor 4),(8126,.nested 5 6),(17031,.both 6 7),(21250,.nested 7 8),(31407,.late 3 9)],0x10000001b8c262ec10000001ad95d9f2100000018b37d514100000014cfa348f1000000148dda86c10000001106f596210000000e60e233d10000000b59f1f1310000000e60f20e410000000b59ff27310000000914ca153100000006cf949e610000000a375eed9100000005acf464b100000005ad019ac10000000245302e01000000102bd9b9510000000f289182710000000c7ca270210000000c9bb1e5c10000000a37650c21000000079151a9d100000005acf97e31000000079161844100000005ad06b4310000000367d1a231000000024534426100000005acfd8c7100000002452cef610000000245378101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,7],⟨[0,1,2],[3,5]⟩⟩,[(2980,.vote 7 8),(22072,.nested 5 6),(24385,.both 6 7),(24478,.nested 7 8),(26085,.late 3 9)],0x1000000131ccf3a81000000118bd939a100000010e1978a010000000e195cf4510000001009c141110000000d74cdd93100000005444ee9b10000000448108f510000000b188840510000000ad2a60f41000000032e6267510000000281f1daa1000000090a25ea210000000198934a8100000006e29e7801000000005bf40a010000000f43cd5d010000000ca98ccc510000000ea42e14310000000c3d34b151000000043072cbb100000003622e765100000009d6b21d5100000009bec9f1410000000248804e5100000001ca09c6a1000000080086c74100000000eae831a1000000062ab66401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,15],⟨[0,1,2],[3,5]⟩⟩,[(17299,.vote 5 6),(9738,.vote 6 7),(10906,.vote 7 8),(495,.successor 4),(6429,.nested 5 6),(13474,.both 6 7),(16812,.nested 7 8),(24848,.late 3 9)],0x100000018714c19c100000016f359c3c100000015b88d66c100000013a60cba21000000137c30df6100000011a258a2610000000c76c75f610000000a9d012fa10000000b604025c100000008fb2900f1000000072f4ddba100000005637d7f4100000008fb0a9701000000047d830191000000047d93afe100000001cbd2d8010000000baccd43a10000000ac6f041c100000006495ac0e1000000056378c7c100000005fcc79dc1000000047d99e4f100000002b1bebfa100000001cbd7cf41000000056368d40100000001cbc9294100000001cbd68181000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,23],⟨[0,1,2],[3,5]⟩⟩,[(19235,.vote 5 6),(14805,.vote 6 7),(12072,.vote 7 8),(5701,.nested 5 6),(11948,.both 6 7),(14557,.nested 7 8),(21683,.late 3 9)],0x10000001314a16b8100000011c7558b6100000010a84662810000000e7dd229010000001266f8f7010000000fed860b8100000009214e7801000000098e85178100000008e8ee5d4100000007f6d03e21000000055c8f348100000004c748910100000007f6aa4da100000003fb52dce100000003fb667de10000000197c0c4010000000b3c158501000000098e82fb8100000004c742cb8100000003fb6e54210000000197c7090100000004c72de0810000000197b4b9810000000197c46d81000000000000000,0x484800000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,31],⟨[0,1,2],[3,5]⟩⟩,[(20448,.vote 5 6),(18616,.vote 6 7),(17870,.vote 7 8),(4254,.nested 5 6),(8916,.both 6 7),(10863,.nested 7 8),(19033,.late 3 9)],0x100000011bec6d5c1000000109a36dd610000000f9e3cfac10000000daee02e810000000ffe93d9c10000000e6fa98d01000000090b725b01000000090b56ba81000000088fb910810000000789718c81000000059849988100000004d748f90100000006bd59cb8100000003c4b050a100000003c4b3804100000001d37dbc010000000721b29d010000000390dd868100000002f8b7368100000001304d81010000000390ca1a0100000001304284810000000130451101000000000000000,0x521100000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,47],⟨[0,1,2],[3,5]⟩⟩,[(6713,.vote 4 5),(29452,.vote 5 6),(27921,.vote 6 7),(25453,.vote 7 8),(119,.both 4 5),(606,.both 6 7),(1128,.both 7 8),(8609,.late 3 9)],0x10000000b1579ee410000000a912502e10000000a1f6bcaf100000009624860a1000000085fda243100000007721f4721000000066cfface10000000581fa8941000000052e8efe31000000044914f8010000000471c90fc10000000386c847c100000002db3928c100000001fb424081000000027e29a2e100000001b0cf6f01000000008229a861000000006f8c3c410000000037c27a4100000000252969c100000000253968c1000000000000000,0x34fffc62213fe120100000000000005fff8000000000000000000000000,20⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,31,63,3],⟨[0,1,2],[5]⟩⟩,[(268,.vote 8 9),(10091,.gap 6 8),(8498,.both 7 8),(40449,.nested 8 9),(40695,.late 5 10)],0x10000002531af5e61000000256097ea8100000021f59d2a410000001c30c1b6210000001c6d7e34f100000016d1c185d100000016ae0410910000001124261c1100000014866e9ed1000000101455fe010000000ff09888c10000000b876f4541000000109eddbfe10000000bf64246c10000000aed42c6e100000007655bfec10000000581745e11000000022626e941000000025d906a01000000000e13840100000024e444086100000021af3b96410000001bf169e4210000001c2e2662f100000016997375d10000001675b6009100000010f2e1ce11000000144e208ed10000000fe311b0010000000fbf543ac10000000b5d34b941000000106d9971e10000000bcc07bac10000000aca11fce1000000074934f6c1000000055e4394110000000209ffe1410000000241696201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,5],⟨[0,1,2],[3]⟩⟩,[(9425,.gap 6 8),(6727,.both 7 8),(41360,.nested 8 9),(42489,.late 3 10)],0x1000000268ae98731000000264d75aad100000022f31f38310000001d095082610000001d10632ec10000001737156071000000171acaaf11000000114fa2397100000015a8f9d51100000010e465762100000010c81ac4c10000000c0a991221000000121f9e70b10000000d06c6a7610000000c9ac28bb1000000088f91856100000005482688b1000000021e6ae761000000029c81b20100000000409a160100000024ea2631d100000021b01cca310000001be69b1f610000001bedadcbc10000001634ad08710000001618625711000000106d86ec7100000014a6917d1100000010024a29210000000fe5ff77c10000000b48cad021000000113d8323b10000000c44f865610000000bf94154b1000000080e5d596100000004a6a551b1000000019d36bb61000000021b4d8601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,7],⟨[0,1,2],[3,5]⟩⟩,[(8161,.gap 6 8),(6143,.both 7 8),(41768,.nested 8 9),(43927,.late 3 10)],0x1000000279640aef100000024f3095d5100000023d83d37f10000001dc2939be10000001dc909170100000017c2719a3100000017a89badd100000011aeef27310000001738cca1d10000001222279321000000120851a6c10000000cf822132100000013023e22310000000dab6752610000000df74369310000000989e98c6100000005543e687100000002706b3a6100000002ca0dda01000000007b89fa01000000216e8b55f10000001b96a6b6e10000001b9d1c320100000015d449b23100000015ba73c5d10000000ffe8c3c31000000154aa4b9d10000001071c4a8210000001057eebbc10000000b858425210000001151db37310000000c38c964610000000cc26a78310000000892d59861000000041f657771000000017957466100000001d2f9e601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,15],⟨[0,1,2],[3,5]⟩⟩,[(22674,.vote 8 9),(401,.successor 5),(4357,.gap 6 8),(10920,.both 7 8),(21279,.nested 8 9),(7366,.late 3 7),(33002,.late 3 10)],0x10000002508691921000000229be6a72100000020857909210000001cbfcc2f410000001bcd38aac10000001804eb318100000018295f372100000013a6f706c10000001472f0c7c1000000109855ffc100000010ac5119610000000d19f9fb2100000010985e59410000000d1a00f0610000000a7b2d944100000007dc6851810000000bca8bff81000000068cf61fc1000000068cfd1501000000029ecba20100000011b21db1410000000e695293c10000000efd9680210000000bca9420c10000000b472810c100000008bbf319c100000008cfee3361000000068cfce62100000008bbfb7341000000068d03db6100000003ee307f41000000029ed10d81000000068cf61fc1000000029ec61101000000029ecba201000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,23],⟨[0,1,2],[3,5]⟩⟩,[(10275,.vote 6 7),(3853,.vote 7 8),(17024,.vote 8 9),(549,.successor 5),(8011,.both 6 7),(14925,.both 7 8),(18381,.nested 8 9),(26981,.late 3 10)],0x10000001a283d99e1000000188981c90100000017244edae10000001440edaad100000016fca1fe8100000013c60354310000001187d92a1100000010ab5f75610000000df7f50ef10000000c9ad01f010000000b7db48a310000000a41c370010000000c2c942e51000000099c69582100000007b06053d100000005c43e84a1000000099c6fd5d100000004ce39abc100000004ce39e65100000001ec1890010000000e8c0a53f10000000c4b77f1a10000000ae71684a100000006ba54b851000000057386080100000006684a7e5100000004ce2bf02100000002e222ebd100000001ec0d64a100000005c440e7e100000001ec15930100000001ec15c1e1000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,31],⟨[0,1,2],[3,5]⟩⟩,[(15103,.vote 6 7),(7518,.vote 7 8),(15189,.vote 8 9),(495,.successor 5),(7237,.both 6 7),(13482,.both 7 8),(16604,.nested 8 9),(24372,.late 3 10)],0x1000000182b33656100000016b49225e10000001571e9896100000012d6010f7100000014c1c8ac5100000012c834b091000000108337f69100000010694a8e710000000d28aa93510000000bd63538110000000b0e876e7100000009f122b0c10000000aff3551b100000008ae931f7100000006f1fb0a21000000053584c44100000008ae7c8711000000045735d8710000000457497e2100000001bc7d10010000000b493cab010000000a6b2015a10000000613ba428100000005359018e100000005c9be21b100000004575a7771000000029ac2622100000001bc8aa44100000005358028e100000001bc7ad06100000001bc8a8821000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,47],⟨[0,1,2],[3,5]⟩⟩,[(12244,.vote 5 6),(22412,.vote 6 7),(13098,.vote 7 8),(12336,.vote 8 9),(4742,.both 6 7),(8835,.both 7 8),(10621,.nested 8 9),(15712,.late 3 10)],0x100000012c534576100000011d3b0b3610000001103ae37610000000f4c20da410000001002ed5a010000000e67ece5310000000c596d14a10000000b60fdee21000000079a39e081000000067cec1ad1000000082a800b6100000006d3cec9610000000739f7dd8100000005b07c962100000003d01cee310000000369e80e6100000005b0802f4100000002d84454c100000002d83d82b100000001234f3201000000073a88b3a100000006d3c12621000000042eeadc610000000369e1336100000002d8369921000000012349aa610000000369e4270100000001234ddea100000001234869c1000000000000000,0x900000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,31,63,63],⟨[0,1,2],[3,5]⟩⟩,[(18745,.vote 5 6),(23244,.vote 6 7),(14774,.vote 7 8),(9175,.vote 8 9),(4047,.both 6 7),(7541,.both 7 8),(9065,.nested 8 9),(13410,.late 3 10)],0x10000000f8e0bf8410000000ebfead5810000000e0e6232410000000c973b0b710000000e561062b10000000cf74767210000000986e2411100000009b6324641000000067d0f301100000005898cb25100000006768976b100000005d3b907c1000000062ad7725100000004db0a688100000003410f09d100000002e9d741a100000004db2d9c31000000026d9bcca1000000026d84a9f100000000f89f760100000005d3b46e4100000002e9daa5c1000000026d7bc18100000000f89855a100000002e9eb6d6100000000f8a9fa8100000000f8977861000000000000000,0x12000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,79],⟨[0,1,2],[3,5]⟩⟩,[(59132,.vote 5 6),(6671,.vote 6 7),(8549,.late 3 8),(17099,.late 3 10),(8549,.slope 8 9)],0x100000015eb5d470100000014611ee501000000130d91b701000000103e274e01000000101750ad810000000d39851d810000000a82902e010000000812251b010000000847db1b0100000005bb9ac9810000000753445c0100000004c7040a8100000006b043d80100000002ddda360100000001e93c240100000000f4a56501000000071d8e5c0100000004c7040a8100000002ddda360100000001e93c2401000000086861c401000000065e97a40100000006b01f390100000004c6f1bb0100000002ddc43d0100000001e92d7e0100000001e92d7e01000000000000000,0xd4000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,95],⟨[0,1,2],[3,5]⟩⟩,[(59584,.vote 5 6),(4897,.vote 6 7),(12,.vote 7 8),(86,.nested 5 6),(1462,.both 7 8),(6614,.late 3 8),(17807,.late 3 10),(9538,.slope 8 9)],0x100000013ac5d51a10000001234fb40c100000010f1ac92a10000000e46a22ca10000000e206e82e10000000b696e4641000000096884040100000006d091b6e1000000077bd4b43100000004c123a491000000068b8b4ed100000003d700a39100000005a78aef6100000001ff0b486100000001176457e1000000002d41a78100000006a83521a10000000498c57c3100000002c0d0210100000001d927ee010000000619377ca100000004932afb6100000002be64eae100000001d442dbc100000001d442dbc1000000000000000,0x34000008000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,111],⟨[0,1,2],[3,5]⟩⟩,[(42002,.vote 5 6),(21149,.vote 6 7),(16264,.vote 7 8),(2162,.vote 8 9),(4523,.both 7 8),(9045,.late 3 9),(4855,.late 3 10)],0x10000000fca79bec10000000ef4d06e410000000e3ccb1ac10000000caf1c76c10000000d8f9d59310000000c0b7193210000000993bf2ec100000008dd0e8f4100000008c894ba51000000074468f441000000076c9073b100000006268b478100000004cf0db5f100000003cc4960e1000000041605f0610000000313419b51000000045748c9b100000002b68b79d100000001a0b53f010000000115ce2a0100000004312260c10000000341608da10000000115c5f7e10000000115d49de1000000000000000,0x4400410000000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,127],⟨[0,1,2],[3,5]⟩⟩,[(42811,.vote 5 6),(20518,.vote 6 7),(16242,.vote 7 8),(1715,.vote 8 9),(4594,.both 7 8),(9188,.late 3 9),(4932,.late 3 10)],0x1000000109e916aa10000000fc58663a10000000f0a9772a10000000d769d7aa10000000d9d41d5210000000c12f0f3c10000000a4ea98aa100000008d7aad68100000008d792f511000000074d4213b10000000796d6a27100000006162ed7b100000004e299c0a100000003dbb855410000000411fbf671000000030b1a8b110000000468cbe32100000002c180fd9100000001a7512401000000011a361801000000034e934bc1000000011a311941000000011a311941000000000000000,0x25002100000000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,159],⟨[0,1,2],[3,5]⟩⟩,[(4874,.vote 5 6),(29884,.vote 6 7),(16016,.both 6 7),(7420,.successor 7),(17193,.late 3 9),(24613,.late 3 10)],0x100000026363f5c8100000023b3a24d41000000218a2b12810000001cffc4ad810000001e62ab97010000001ace3ccb010000001804de280100000015230883010000001241183a0100000010a72f82010000000ebb460e010000000ccf620d010000001652481301000000114b1381010000000ccf4df401000000099b7a77010000000d736a150100000005c3c11b01000000099b7db00100000003d7ca96010000000d5ac41001000000099b7db00100000005c3afe10100000003d7ca960100000003d7cd2a01000000000000000,0x602200000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,191],⟨[0,1,2],[3,5]⟩⟩,[(7111,.vote 5 6),(31490,.vote 6 7),(15073,.both 6 7),(6982,.successor 7),(16181,.late 3 9),(23163,.late 3 10)],0x100000024627329710000002205ae37710000001ffccf19710000001bae051d310000001ce09bc0b100000019821de251000000169a9cd3c100000013e4310291000000114acc1e310000000fe9ccbfe10000000ddd26abc10000000c0e34809100000015d8245951000000104677b2710000000ca8984901000000090ab5eb010000000ca87513e1000000056cc2eea1000000090ab37481000000039de25e01000000090ab37481000000039de25e01000000039de065a1000000000000000,0x3008800000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,223],⟨[0,1,2],[3,5]⟩⟩,[(33139,.vote 5 6),(33346,.vote 6 7),(10311,.late 3 9),(18906,.late 3 10),(4298,.slope 8 9)],0x10000001bc11f22010000001a000486a1000000187d376f0100000015394fbc0100000015394fbc0100000011f5680901000000116a1cdb010000000de08be7810000000f8eafdf010000000c4ac82c010000000d594d1a010000000a156567010000000eb187a9010000000a156567010000000906e0790100000006f65884810000000829b0f00100000004e5d0900100000004e5d090010000000343e0600100000004e5e689010000000343ef0601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,255],⟨[0,1,2],[3,5]⟩⟩,[(36393,.vote 5 6),(34642,.vote 6 7),(9010,.late 3 9),(16307,.late 3 10),(3649,.slope 8 9)],0x1000000180cb14801000000168789672100000015385e090100000012640aca0100000012640aca010000000f8fb78b010000000f17051b010000000c0654fa810000000e717e3a410000000ba23a45010000000b94bc2b0100000008c068ec010000000cbb6b9f0100000008c068ec0100000008e2242d01000000060dd0ee010000000712bdce01000000043e71e201000000043e71e20100000002d44bec0100000002d45a9201000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,31,63,319],⟨[0,1,2],[3,5]⟩⟩,[(15686,.vote 7 8),(8550,.gap 6 8),(18092,.wait 7 8 7),(11239,.late 3 7),(46432,.late 3 10)],0x1000000302ee536b10000002cb86a731100000029bcea31b100000022f8f8bd0100000023c5e0d4410000001d847339c100000020c2c673010000001b4e40efc100000018b702928100000014abbfef010000001680d0488100000012758da50100000014abbf800100000012758d36010000000bd304fe01000000099cd2b4010000001cd64cd08100000012807f444100000012807eb9810000000a60dc40010000000b0ed75dc1000000046c565d01000000046c55ee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,383],⟨[0,1,2],[3,5]⟩⟩,[(6263,.vote 7 8),(30298,.wait 7 8 7),(63439,.late 3 10)],0x10000003accf738c100000036fdd30a2100000033b5f61bc10000002c9ef4fec10000002c9ef4fec100000025d942f681000000297b41ecc100000022b58fe48100000027c9d755c10000002104254d810000002415ab66c10000001d4ff95e810000001708a2930100000013e4ef8101000000123384ea010000000e7f58fb01000000251b70dd410000001afbdd6f6100000015450357010000000e2e023a010000000768488581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,447],⟨[0,1,2],[3,5]⟩⟩,[(14238,.vote 5 6),(54637,.vote 6 7),(124,.both 6 7),(31001,.late 3 10)],0x10000002457a9af01000000227b22eea100000020e0b794010000001d7768a0f10000001d4619bb4100000019cfad21c100000018351da9a100000014c28004e100000014bb3e55c10000001148de2d410000001146b3f2210000000dd390cbe10000000df2a228810000000a77e118c10000000ddbc86c010000000a64d65101000000114d32a3810000000a5e436a8100000006fd20090100000006ede4360100000000079de981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63,511],⟨[0,1,2],[3,5]⟩⟩,[(47027,.vote 6 7),(6024,.wait 1 2 1),(46949,.late 3 10)],0x1000000331f854601000000331f93b3210000002f38feb70100000029f9c5f80100000029f9c5f80100000024ba8d390100000024ba8d39010000001f7b547a010000001f7b547a010000001a3c1bbb010000001a3c1bbb0100000014fce2fc010000001a3c1bbb0100000014fce2fc0100000014fce2fc010000000fbdaa3d010000001a3c1bbb010000000fbdaa3d010000000fbdaa3d010000000a7e717e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,79],⟨[0,1,2],[3,5]⟩⟩,[(28107,.vote 5 6),(15976,.nested 5 6),(7988,.successor 6),(19970,.late 3 8),(27958,.late 3 9)],0x100000027a31c280100000024c264ab010000002247e100010000001e806632010000001c913b8001000000188ccf22010000001357aaf4010000000ee0f9a801000000188ccf220100000014161dd6010000000ee0f9a8010000000b28bb3e010000000f9f6c8a0100000006b209f2010000000b28bb3e010000000476b14c010000000ee0f9a8010000000b28bb3e0100000006b209f2010000000476b14c010000000476b14c01000000000000000,0x40000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,95],⟨[0,1,2],[3,5]⟩⟩,[(28229,.vote 5 6),(15949,.nested 5 6),(7975,.successor 6),(19936,.late 3 8),(27911,.late 3 9)],0x10000002792096dc100000024b290ae2100000022391f88c10000001e734c50410000001c84f0d52100000018824512e1000000139b5e02010000000eda8e97010000001a2dea00a1000000140d621e410000000f989d60010000000b23de20010000000f98be558100000006af2d86010000000b23e2b3e10000000474bf40010000000b23e2b3e10000000474bf40010000000474c2e981000000000000000,0x40000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,111],⟨[0,1,2],[3,5]⟩⟩,[(61330,.vote 5 6),(11849,.late 3 8),(21830,.late 3 9),(4991,.slope 7 8)],0x10000001b79f7cd01000000197446f66100000017b66770010000001412f5bb0100000013c2a917010000000fff18ba010000000e261cbe010000000b9de17a010000000e261cbe010000000b9de17a010000000a628c61010000000803ecf8010000000968d6990100000005a54d8f0100000005a54d8f0100000003c3890a0100000005a563880100000003c397b001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,127],⟨[0,1,2],[3,5]⟩⟩,[(59630,.vote 5 6),(11838,.late 3 8),(22967,.late 3 9),(5564,.slope 7 8)],0x10000001c653c51010000001a4e3c9a21000000188174e20100000014bede8501000000146be3d80100000010881c69010000000fdf0f11010000000bedf5f7010000000fdf0f11010000000bedf5f7010000000c0f422281000000082b7ab38100000009b984e50100000005d5b6230100000005d5b6230100000003e3cec20100000003e3c01c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,159],⟨[0,1,2],[3,5]⟩⟩,[(3430,.vote 5 7),(1155,.successor 4),(14991,.nested 5 6),(31420,.both 6 7),(49004,.late 3 9)],0x100000026ca1188c100000023d8cfec41000000217118fdc10000001c83552cc10000001ed4bcb9010000001a6b222ec10000001422d9eb41000000120aab8a810000001422df7c41000000120ab11b810000000bc26101c100000009aa3bdb810000001cfebbec0100000012ed4fd76100000012ed56cca10000000af40808010000000a78929001000000043037d78100000004303d6881000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,191],⟨[0,1,2],[3,5]⟩⟩,[(5488,.vote 5 6),(22476,.vote 6 7),(861,.successor 4),(23438,.both 6 7),(47737,.late 3 9)],0x100000028a22f777100000025c467931100000023650d63710000001e27f062d10000002032bea9910000001b582f58510000001904a8dd210000001634e2bf41000000116c7000810000000f084864f10000000dc54956610000000af57911c10000001c9c621521000000145e0c9ff100000010014cb1010000000aab887601000000059fb4d6c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,223],⟨[0,1,2],[3,5]⟩⟩,[(22826,.nested 5 6),(11413,.successor 6),(12908,.late 3 6),(52853,.late 3 9)],0x1000000367794e2810000003284bf7f210000002f1e24ef8100000029ae7ff3010000002a7c894f81000000250ce4530100000017280a200100000012866e8001000000250ce453010000001ee0187c8100000012866e80010000000de4d2e0010000001ee0187c810000000de4d2e00100000017281347c1000000094337400100000009433e9301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,255],⟨[0,1,2],[3,5]⟩⟩,[(41550,.vote 5 6),(6921,.nested 5 6),(25764,.late 3 9),(25764,.late 5 9)],0x100000030277e384100000030277e38410000002bf14ab9c10000002660911c81000000269211d7410000002101583a010000001a791af7010000001519e214810000001fb1aea9410000001973b27e610000001708e960010000001146af08010000001ba21f57810000000fbaa932010000001335b653810000000b8474b001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,47,3],⟨[0,1,2],[5]⟩⟩,[(29972,.vote 7 8),(9279,.both 4 5),(4298,.successor 5),(9106,.wait 6 7 6),(18692,.nested 7 8),(28653,.late 5 9)],0x100000018fbc8d4c100000019a8d3eaa1000000170e4450d100000014689768c10000001022c34cc10000000e19b065b100000010b2b973d10000000b21cdbbe10000000e19c3600100000008e7d5ca610000000b21dd8c7100000006adeb42010000000a04ce31d10000000590df04e10000000590eed5710000000239f916010000000e819d7d310000000db11584410000000c3ea603410000000857db7fc1000000076bc523b10000000a04ce31d10000000590df04e1000000076bd81e010000000356e713610000000590eed5710000000239f916010000000590df23510000000239ec87810000000239f92e61000000000000000,0x400000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,5],⟨[0,1,2],[3]⟩⟩,[(22566,.vote 7 8),(10687,.both 4 5),(4951,.successor 5),(8349,.wait 6 7 6),(19818,.nested 7 8),(2340,.late 3 7),(31290,.late 3 9)],0x10000001db88c18f10000001ccf1bc2b10000001a9a9b98a100000017817761f100000012a121f001000000103d81bf11000000133b5868310000000cd2360631000000103d899e810000000a41cdbae10000000cd23c95b100000007b153f3010000000b8a00cbb1000000066917ae7100000006691e3df100000002906ee00100000010beeb75510000000fd2a2bb410000000e1a95715100000009a79de001000000088c351f110000000b8a0bc831000000066920d631000000088c3cfe8100000003d8b88ae100000006692765b10000000290763301000000066920bc61000000029070dec10000000290761e61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,7],⟨[0,1,2],[3,5]⟩⟩,[(15869,.vote 7 8),(12403,.both 4 5),(3589,.wait 6 7 6),(22717,.nested 7 8),(9389,.late 3 7),(36032,.late 3 9)],0x100000026d33e1e3100000024190fd251000000227c4dc1610000001d6bfb579100000018bf270081000000148fba78910000001a2c80c7b100000012176aaad1000000148fb9dcc10000000d3068492100000012176a28f10000000b7f4357810000000d6471af710000000770b36bf10000000770b2ea1100000002f9e3f201000000154bcbcc0100000011a743f0b10000000e548931810000000ba20ea291000000113ed4f1b10000000aa6b0cdd10000000ba20e06c100000005bfae6c210000000aa6b04bf1000000058b7b73810000000770ac790100000002f9decac100000002f9de62e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,15],⟨[0,1,2],[3,5]⟩⟩,[(19475,.vote 4 5),(13078,.vote 7 8),(11113,.both 4 5),(5148,.successor 5),(13663,.nested 7 8),(11930,.late 3 7),(25593,.late 3 9)],0x10000001f76a9bf110000001d35e28af10000001b5c7d8c6100000019552af05100000012caab4dc100000010e373ed5100000013ffd926b10000000d554107a100000012aa8def210000000aaa9d11610000000d553d77e100000007fff690810000000bffdd17f100000006aa99a60100000006aa96164100000002aaa3dc010000000eaa9b805100000008e38859510000000bffed92b100000006aaa761a10000000955506d210000000400036b6100000006aaa3d1e100000002aaaed88100000006aa96164100000002aaa3dc0100000002aaa102a1000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,23],⟨[0,1,2],[3,5]⟩⟩,[(35376,.vote 4 5),(2921,.vote 6 7),(41888,.vote 7 8),(225,.successor 5),(2062,.both 6 7),(4051,.both 7 8),(13477,.late 3 9)],0x10000000dba4462f10000000ceb1b9a110000000c38afe3f10000000ab6a839a100000009fe4f7291000000087efc2981000000081496a0e10000000728fba4a100000008c70c7e01000000062d00ae0100000005cb90ac1100000004d770e961000000046e35e9510000000329b8066100000003318f0871000000022c65b8e100000002247b973100000001bb5b2a91000000017bf4160100000000be025fd1000000007ea577a1000000007ea926c1000000000000000,0xc03070204100000020008000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,31],⟨[0,1,2],[3,5]⟩⟩,[(36214,.vote 4 5),(4000,.vote 6 7),(39657,.vote 7 8),(187,.successor 5),(1715,.both 6 7),(3368,.both 7 8),(14860,.late 3 9)],0x10000000f7d1ab7b10000000e98afbf310000000dd3f4d3b10000000c2cca87410000000b49cde2a100000009b0b1f491000000096ebcb571000000083c1b98810000000a2822d171000000072d45d97100000006dc49fa6100000005a8bf57e100000004e8d037b100000003726f1ec100000003e172dc81000000029fbe090100000001708c6dd1000000013bdf16a1000000009deac2f100000000694345e10000000069588ae1000000000000000,0x180c188104000100000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,47],⟨[0,1,2],[3,5]⟩⟩,[(32798,.vote 4 5),(8996,.vote 7 8),(11801,.both 4 5),(799,.successor 5),(10135,.nested 7 8),(12669,.late 3 7),(22803,.late 3 9)],0x10000001af0bd6db100000018cf7d07b10000001712b1930100000013bb651d11000000108729c3310000000e119b108100000014f81e8db10000000def51f2a10000000e1191e3210000000867ca21e10000000def4679e10000000850ee1a810000000cbe0701f100000007143e5381000000071432dac100000002d4de68010000000cbe177cb100000007144c0f21000000071440966100000002d4e964810000000714452a4100000002d4ed0e0100000002d4e3e0a1000000000000000,0x4084000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,63],⟨[0,1,2],[3,5]⟩⟩,[(41520,.vote 4 5),(5739,.vote 6 7),(34263,.vote 7 8),(1052,.both 6 7),(934,.both 7 8),(16491,.late 3 9)],0x100000011e15c4d4100000010e3df402100000010098c9c410000000e2f4d73210000000d49a6a4e10000000b740d46a10000000b83c3c56100000009ac41e6410000000c24d0554100000008b1631b4100000008b502e32100000006fdd06ac100000005dac86ba100000003ff58f2c100000005393b69e1000000037e1b57c10000000043d24401000000000199bb4100000000409ecd81000000000000000,0x1041000400000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,79],⟨[0,1,2],[3,5]⟩⟩,[(14949,.vote 4 5),(11120,.vote 5 6),(15970,.both 4 5),(11837,.nested 5 6),(5918,.successor 6),(17144,.late 3 8),(23062,.late 3 9)],0x10000002070a128010000001e069c30c10000001c13e8bfa10000001cbd3323c100000012d4236861000000113e4db1c100000015134618110000000cc5e4490100000015136c5cf10000000cc5f624e1000000113e6d26e100000009947808010000000cc5dfc7e100000005bf6c9201000000099474471100000003d4fcd0010000000d697328c100000005bf7be0c1000000099474471100000003d4fcd00100000003d4f9cf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,95],⟨[0,1,2],[3,5]⟩⟩,[(35824,.vote 4 5),(35874,.vote 5 6),(14151,.late 3 8),(14151,.late 3 9)],0x10000001ae2ad5501000000192fa34dc100000017b8f34b01000000148f39410100000011657f37010000000e3bc52d010000000ca6e828010000000a8b16cc010000000e3bc52d010000000a8b16cc010000000a8b16cc0100000007e8511901000000065374140100000004be970f0100000004be970f010000000329ba0a0100000004be970f010000000329ba0a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,111],⟨[0,1,2],[3,5]⟩⟩,[(32916,.vote 4 5),(21317,.both 4 5),(22884,.late 3 8),(22884,.late 3 9)],0x1000000234936d2c10000002089b30fc10000001e589b8fd10000001c2389d60100000013c416b5b100000011355dd1c10000001c21ddf821000000110cc6d001000000186b1264610000000d7ce6602100000017046e64310000000cc9951c01000000110cc2683100000007ac2644010000000cc9917021000000051d6ed8010000000cc9917021000000051d6ed801000000051d6be821000000000000000,0x200000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,47,127],⟨[0,1,2],[3,5]⟩⟩,[(54072,.vote 4 5),(13359,.vote 5 6),(16284,.late 3 8),(16284,.late 3 9)],0x10000001ef01cd4010000001cfb7fd7010000001b4c55ac0100000017a88e84010000001404c75c0100000010610034010000000e8f1ca0010000000c21ed30010000001404c75c010000000cbd390c010000000c21ed3001000000091971e40100000007478e50010000000575aabc010000000575aabc0100000003a3c7280100000003a3c72801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,175],⟨[0,1,2],[3,5]⟩⟩,[(20279,.both 4 5),(9394,.successor 5),(19195,.wait 6 7 6),(774,.late 3 7),(50358,.late 3 9)],0x1000000291e060c11000000260c0ea1910000002391c4e3c10000002063bb4c3100000018b03a97b100000016a8702b010000001df4fc73c10000001439adb54100000016a87065210000000ced2c88610000001439adef610000000a7e62d8010000001f7b3e72f10000001426f5ce110000001426f616b10000000b418204010000000c2a26dac100000004dda9074100000004dda94161000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,191],⟨[0,1,2],[3,5]⟩⟩,[(32092,.vote 4 5),(21950,.wait 6 7 6),(45958,.late 3 9)],0x1000000265b0be10100000023989c74c100000021382d6f010000001bf15dc7a10000001cd301384100000017eb0aae81000000192509fb8100000015289116c1000000128d3daa010000000d2f7dfa010000000e697d47010000000a809e22010000001ae1e328c1000000138c6c62a10000000f689b56010000000a45bce401000000055dcd0481000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,239],⟨[0,1,2],[3,5]⟩⟩,[(7713,.height 4),(27337,.wait 4 5 4),(64950,.late 3 9)],0x10000003a046cc7e1000000361e0eb9a1000000322ee1e9c10000002dfac412c1000000215e58d2010000001d2a3afb0100000031312482910000001d08f0080100000027bd3cc9c100000016ecb3b2010000002739fad0a100000015c6b406010000002739fad0a100000015c6b406010000001ca7f6c9310000000e8478040100000008684d69c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,255],⟨[0,1,2],[3,5]⟩⟩,[(37063,.vote 4 5),(7452,.wait 4 5 4),(27742,.late 3 9),(27742,.late 5 9)],0x1000000337194334100000033719433410000002efc9941010000002984db8141000000226dc820010000001d0f93400100000021bca7d58100000018cda3d00100000023b20cc90100000017233ba8010000001b14a50941000000129a3adc010000001b14a50941000000129a3adc01000000146ca23d010000000c66d1e801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,5,7,15,13,0,0,0,0,0,0] [0,0,1,7,7,15,15,63,1,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.all validated10)) (Vetted.join (Vetted.all validated11) (Vetted.join (Vetted.all validated12) (Vetted.all validated13)))) (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))) (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated20) (Vetted.all validated21)) (Vetted.join (Vetted.all validated22) (Vetted.join (Vetted.all validated23) (Vetted.all validated24)))) (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.join (Vetted.all validated26) (Vetted.all validated27))) (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,5,7,15,13],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,15,63],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,5,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,7,31],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,5,13],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,5,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,5,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,15,13],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,5,15,31],false⟩ [⟨[0],[1]⟩]]],.split [.split [.leaf ⟨[0,0,1,7,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,7],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,7,1,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,15,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,7,1,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,1,31],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,7,2,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,2,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,18],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,2,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,3,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,3,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,7],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,3,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,3,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,15,63],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,3,19],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,3,31],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,5,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,7],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,5,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,5,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,7],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,5,15,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,5,15,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,15,127],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,5,15,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,15,63],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,5,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,5,31],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,7,7,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,33],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,35],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,37],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,1,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,7,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,5],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,55],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,7,63],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,7,7,15,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,63],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,65],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,67],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,69],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,71],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,79],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,87],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,95],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,111],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,1,127],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,7,7,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,5],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,71],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,87],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,7,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,15],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,23,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,151],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,159],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,223],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,23,255],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,159],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,223],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,31,255],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,47,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,175],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,239],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,47,255],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,63,1],false⟩ [⟨[0],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,5,7,15,13,0,0,0,0,0,0] [0,0,1,7,7,15,15,63,1,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,5,7,15,13],⟨[0],[1]⟩⟩,[(25618,.vote 0 1),(40608,.vote 1 2),(2706,.vote 4 5),(5729,.vote 5 6),(4805,.both 4 5),(7688,.nested 5 6),(12846,.late 1 7)],0x10000000b4748b6e100000009124c09a100000008683ae2e100000008731603210000000702cea5f100000007ca2d0d310000000637de5751000000041a669811000000037570602100000002e1deab21000000012724a4010000000454bf2131000000035602bd5100000001272718210000000127271821000000000000000,0x8,6⟩,
  ⟨⟨[0,0,1,5,7,15,15],⟨[0],[1]⟩⟩,[(29470,.vote 0 1),(42643,.vote 1 2),(2287,.vote 4 5),(5052,.vote 5 6),(3896,.both 4 5),(6234,.nested 5 6),(10417,.late 1 7)],0x10000000928034901000000075ddb64a100000006d3f2830100000006da20ba8100000005b21b758100000005fbea4c41000000050edb5fc10000000353d63c0100000002ce0d22010000000256563e4100000000ef5a6a0100000002b87956c100000000ef584e0100000000ef50fb01000000000000000,0x10,6⟩,
  ⟨⟨[0,0,1,5,7,15,23],⟨[0],[1]⟩⟩,[(10716,.vote 0 1),(34462,.vote 1 2),(35931,.vote 3 4),(12595,.late 1 7),(6297,.slope 5 6)],0x100000009264a770100000006fc57dde10000000655996501000000065599650100000004ed40dc010000000384e85301000000021c8fca0100000001685fdc0100000000b4374101000000021c8fca0100000001685fdc01000000021c79d1010000000168513601000000000000000,0x2400620000,6⟩,
  ⟨⟨[0,0,1,5,7,15,31],⟨[0],[1]⟩⟩,[(36425,.vote 0 1),(50531,.vote 1 2),(3227,.vote 5 6),(4909,.late 1 6),(4909,.late 1 7)],0x1000000083ab6d901000000068ae743410000000608ec7d010000000608ec7d0100000004f0074f0100000004f0074f0100000003d722210100000004619f02810000000348b9d48100000001a557c5010000000118e52e010000000118e52e01000000000000000,0x8,5⟩,
  ⟨⟨[0,0,1,5,7,15,47],⟨[0],[1]⟩⟩,[(27039,.vote 1 2),(11259,.vote 4 5),(7645,.wait 1 2 1),(17473,.wait 4 5 4),(36584,.late 1 7)],0x10000001d92d801a10000001646108ae1000000153c7528e100000018d0642da1000000130a1f66c100000016ad9f08a100000010e75a41c10000000a7efca701000000085c3782010000000f8faf9f31000000082d5a700100000004459875c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,5,7,15,63],⟨[0],[1]⟩⟩,[(5526,.height 0),(13536,.vote 0 1),(60365,.vote 1 2),(20572,.late 1 7)],0x100000012648ea0010000001017f809810000000dcb6af8010000000dcb6af8010000000b7ed924010000000b7ed924010000000932475001000000093247500100000006e5b57c0100000006e5b57c01000000049923a801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,7,23],⟨[0],[1]⟩⟩,[(17154,.vote 1 2),(18672,.vote 3 4),(4000,.successor 0),(6616,.wait 1 2 1),(17853,.both 3 4),(5924,.successor 4),(29781,.late 1 6)],0x1000000156b17764100000011a8afba610000000f84618e4100000011a8b324b10000000f845d1861000000091773cf9100000006f32368210000000c052fed6100000005551bc6010000000448a42b21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,7,31],⟨[0],[1]⟩⟩,[(5357,.height 0),(37058,.vote 1 2),(37642,.vote 3 4),(19943,.late 1 6)],0x100000011d49728010000000f99ff11610000000d5f715e010000000d5f715e010000000b24de790100000008ea4b940100000006afb8af0100000006afb8af01000000047525ca01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,13],⟨[0],[1]⟩⟩,[(369,.height 0),(47735,.vote 0 1),(40727,.vote 1 2),(3044,.both 1 2),(8125,.late 1 5)],0x100000004eaf9e1810000000323a538610000000300749e81000000046cd17ac100000002b95fd501000000032edf30a100000001d0ea8e0100000000bafb3281000000000000000,0x310,5⟩,
  ⟨⟨[0,0,1,5,15,1],⟨[0],[]⟩⟩,[(24800,.height 5),(37933,.vote 1 2),(26245,.vote 4 5),(11022,.nested 4 5)],0x1000000158e993b0100000011dc8ef3810000000f65dc36010000000f65dc36010000000c517db3810000000c517db381000000093d1f31010000000314622c01000000093d108b010000000628b5b2010000000628b5b201000000049e884581000000049e88458100000003145ad901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,5,15,2],⟨[0],[1]⟩⟩,[(13846,.vote 0 1),(34892,.vote 1 2),(30935,.vote 4 5),(2633,.nested 0 1),(5444,.nested 4 5),(12250,.late 1 6)],0x100000009c1630e0100000009208a2cc1000000079b190801000000067d6cb5010000000615af17010000000531253b010000000490452601000000018571440100000003cd7dbec1000000030ac53c01000000024813ed010000000185629e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,15,3],⟨[0],[1]⟩⟩,[(29559,.vote 1 2),(41780,.vote 4 5),(8819,.nested 4 5),(19842,.late 1 6)],0x100000010c128e7010000000d196640010000000c51ca9b010000000bb4186d6100000009db0762c1000000095cdf3e410000000764442a810000000276bdba0100000004ed916d0100000003b22d11c10000000276c8b681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,15,5],⟨[0],[1]⟩⟩,[(15473,.vote 1 2),(29393,.vote 4 5),(5982,.wait 1 2 1),(15123,.nested 4 5),(34028,.late 1 6)],0x10000001aad325701000000140956c40100000012f1fde68100000016f49ee2a100000010e6e760c1000000125d4dbd410000000cad2fd2810000000439c0b6010000000a475cc0a100000006568599c100000007ccebf6410000000439ae6681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,5,15,7],⟨[0],[1]⟩⟩,[(12078,.vote 0 1),(38540,.vote 1 2),(27349,.vote 4 5),(6779,.nested 4 5),(15254,.late 1 6)],0x10000000c8070be8100000009e18bba410000000917997a8100000008ff5b1e610000000793aa90c10000000732b1204100000005aec2368100000001e4f1820100000002d74ecbc100000001e4df3281000000000000000,0x8,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,5,15,13],⟨[0],[1]⟩⟩,[(7788,.height 4),(25226,.vote 0 1),(49943,.vote 1 2),(9256,.vote 4 5),(7788,.late 1 6)],0x10000000c2f6e380100000009fa15f38100000008b42a280100000008b42a280100000006f688200100000006f68820010000000538e6180100000001bda20801000000029c730c0100000001bda20801000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,5,15,15],⟨[0],[1]⟩⟩,[(38745,.vote 0 1),(43263,.vote 1 2),(12516,.vote 4 5),(54,.late 1 5),(5423,.late 1 6)],0x100000004e27ef40100000003f19be42100000003a919760100000003a9197601000000030c66b701000000030c66b701000000026fb3f80100000001364e7a010000000003170401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,5,15,31],⟨[0],[1]⟩⟩,[(3387,.height 0),(33874,.vote 0 1),(50133,.vote 1 2),(12607,.late 1 6)],0x100000009dcd2fb010000000874278761000000070b722101000000070b72210100000005a2c1b40100000005a2c1b401000000043a11470100000002d160da01000000000000000,0x8,5⟩,
  ⟨⟨[0,0,1,7,1,1],⟨[0],[]⟩⟩,[(18683,.height 5),(40966,.vote 3 4),(23200,.vote 4 5),(6125,.nested 3 4),(11026,.nested 4 5)],0x10000000f673bc6010000000e71e2ef810000000cd608f9c10000000cd608f9c10000000a44d62d81000000052270950100000006d86b628100000005b460cfc100000005b460cfc1000000044749fb6100000001b6231601000000088eaf6e0100000006d88e2cc100000006d88e2cc100000005226ceb8100000001b62a6901000000036c3033010000000291242641000000029124264100000001b6181981000000000000000,0xe000,6⟩,
  ⟨⟨[0,0,1,7,1,2],⟨[0],[]⟩⟩,[(12590,.height 5),(44377,.vote 3 4),(34338,.vote 4 5),(2808,.nested 3 4),(5886,.both 4 5)],0x10000000a2ed33a510000000a0cd8548100000008b8ba0481000000089ff8cbc10000000723af47c100000003f999ce4100000004a6515861000000038e7862c100000004115a699100000002f98173f100000001985c58c100000003ab66f181000000032376cde1000000025a9a3d8100000000c8e11cc1000000012d44060100000000c8d80401000000000000000,0x78010000,7⟩,
  ⟨⟨[0,0,1,7,1,3],⟨[0],[]⟩⟩,[(11655,.height 5),(45014,.vote 3 4),(36440,.vote 4 5),(2226,.nested 3 4),(4666,.both 4 5)],0x10000000991c716f1000000096337764100000008394f51010000000825af9ec100000006c84fec4100000003e65122c1000000043f549321000000033193d1c100000003e131e27100000002d371211100000001a389a041000000027ceda02100000001ddb30b81000000009f3de24100000000eed2ea81000000009f374701000000000000000,0x78010000,7⟩,
  ⟨⟨[0,0,1,7,1,5],⟨[0],[]⟩⟩,[(11713,.height 5),(31570,.vote 1 2),(30438,.vote 3 4),(14919,.vote 4 5),(3669,.nested 3 4),(7691,.both 4 5)],0x10000000a83452d0100000008b4e94af100000007903727a100000007b08fbf810000000626dc70e1000000031375d3a10000000562d25401000000037640ea81000000036ad8ce9100000002902481b100000001067c9be10000000419db9df10000000313669d4100000001067c9be10000000189a4184100000001066d6581000000000000000,0x3c707800,8⟩,
  ⟨⟨[0,0,1,7,1,7],⟨[0],[]⟩⟩,[(8179,.height 5),(27818,.vote 1 2),(34488,.vote 3 4),(25973,.vote 4 5),(1144,.nested 3 4),(2398,.both 4 5)],0x100000007d4c6eb8100000006c319356100000005e65210c100000005e65210c100000004f4228dc100000002fb97de41000000045e68e36100000002c1cb016100000002c1cb016100000001f886fac10000000154e072c100000000f58135810000000051d6f8c10000000051d34401000000000000000,0x3c383c000,8⟩,
  ⟨⟨[0,0,1,7,1,15,1],⟨[0],[]⟩⟩,[(16634,.height 6),(30425,.vote 3 4),(14343,.vote 4 5),(22528,.vote 5 6),(6007,.wait 4 5 4),(10063,.nested 5 6)],0x100000011a006a8c100000010efd518010000000f6c06d2610000000f6c06d2610000000d3806fc0100000008d0074f4100000008d014c3410000000758106301000000075810630100000005e00c02c1000000046807a28100000003abf341d10000000177fee2010000000a480c3ec100000008d00bd96100000008d00bd96100000007580b740100000004680aa94100000003ac18ac4100000002f013bd0100000002f013bd0100000002340ecdc1000000017809de810000000177f6ec41000000000000000,0x1c0000,5⟩,
  ⟨⟨[0,0,1,7,1,15,2],⟨[0],[]⟩⟩,[(13138,.height 6),(38321,.vote 3 4),(20836,.vote 4 5),(15014,.vote 5 6),(4745,.wait 4 5 4),(7948,.nested 5 6)],0x10000000d5d9530c10000000dd23c81810000000c2e3d91610000000bbc8b1f610000000a70c6e38100000006f5d987c10000000667b9498100000005ccdef401000000055b2c820100000004a3e59001000000037aec2c0100000002e670f5b10000000128f9640100000008055d8d8100000006f5db4f6100000005cce15381000000037aed5bc10000000251f2c80100000001bd7616010000000128f964010000000128fa93c1000000000000000,0x64000000000,5⟩,
  ⟨⟨[0,0,1,7,1,15,3],⟨[0],[]⟩⟩,[(12703,.height 6),(40689,.vote 3 4),(22583,.vote 4 5),(11752,.vote 5 6),(4588,.wait 4 5 4),(7685,.nested 5 6)],0x10000000cec4965a10000000cef2534810000000bc6fd51c10000000b590e02410000000a18461a8100000006bad7ac010000000631692c61000000059bb09f01000000052dc14f81000000047c8cee41000000035d693d8100000002cddb2341000000011f21dc0100000006bae4f3c1000000059bbeaa81000000035d721801000000023e4b0b0100000001aeb84841000000011f258581000000011f270d01000000000000000,0x1068800000000000,5⟩,
  ⟨⟨[0,0,1,7,1,15,5],⟨[0],[]⟩⟩,[(12050,.height 6),(41333,.vote 3 4),(23015,.vote 4 5),(11960,.vote 5 6),(4352,.wait 4 5 4),(7290,.nested 5 6)],0x10000000c423aa3410000000c10ccb1810000000ac3b9bb810000000b2c02828100000009936f6901000000066249360100000005dfeeb6c100000004e99eaf010000000551e776010000000441853c81000000033123030100000002a8f0640100000001105e9001000000066258fa810000000551f5290100000003312d86010000000220cbc601000000019898d481000000011065e301000000011061c001000000000000000,0x434400000000000,5⟩,
  ⟨⟨[0,0,1,7,1,15,7],⟨[0],[]⟩⟩,[(11106,.height 6),(43987,.vote 3 4),(23320,.vote 4 5),(10856,.vote 5 6),(4011,.wait 4 5 4),(6719,.nested 5 6)],0x10000000b3459e8010000000b1ed2b2c100000009ebd7876100000009ebd7876100000008d364020100000005e2418a410000000552171181000000048719bc81000000048719bc8100000003ec2b42c100000002f11f1281000000027394fb9100000000fb06b20100000004e7493a0100000002f12d744100000001789a85c100000000fb11ae8100000000fb0a1741000000000000000,0x4d280000000000000,6⟩,
  ⟨⟨[0,0,1,7,1,15,15],⟨[0],[]⟩⟩,[(5242,.height 6),(18229,.vote 1 2),(38015,.vote 3 4),(21740,.vote 4 5),(13305,.vote 5 6),(1334,.both 4 5),(2135,.nested 5 6)],0x100000006072a55a10000000568c6620100000004d59af5e100000004d59af5e1000000043cd34601000000030b43e6410000000362b6692100000002831851210000000283185121000000021349452100000001b58da8410000000144a8783100000000b1c8b20100000000f5e9d0410000000051fc44410000000051f147c1000000000000000,0x1fdf380ec0003b3800fef989b40680100000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,7,1,15,17],⟨[0],[]⟩⟩,[(405,.height 5),(31216,.height 6),(49595,.nested 3 4),(18784,.successor 4)],0x10000001da559890100000016ad0ef88100000016a08521c100000016a08521c10000000f9bb0ba8100000001a9348a01000000246969bd010000001c0c7cf4c10000001c0c7cf4c100000013af902c8100000002f5b69c01000000017adb4e0100000002c75d60010000001bf08eb00100000014f75097c100000014f75097c10000000dfe127f8100000000172c9e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,1,15,19],⟨[0],[]⟩⟩,[(388,.height 5),(30578,.height 6),(49612,.nested 3 4),(19422,.successor 4)],0x10000001d7d704001000000166065ba010000001678f93b010000001678f93b010000000f748236010000000181c7c401000000238ce9fc010000001b545fc7010000001b545fc701000000131bd5920100000002aac128010000000155609401000000027e59f80100000014f73177010000000dfdd43e010000000016339801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,1,15,21],⟨[0],[]⟩⟩,[(385,.height 5),(30489,.height 6),(49615,.nested 3 4),(19511,.successor 4)],0x10000001d77bebb01000000165591828100000016735830c100000016735830c10000000f6ef1a681000000017c2c3801000000236e19cd010000001b3aa1cfc10000001b3aa1cfc1000000130729d28100000002a039d80100000001501cec0100000002742a8c0100000014f72bf8c10000000dfdc94181000000001607a601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,1,15,23],⟨[0],[]⟩⟩,[(375,.height 5),(30100,.height 6),(49625,.nested 3 4),(19900,.successor 4)],0x10000001d5f7bcb010000001626e7b581000000165b4c2f41000000165b4c2f410000000f571c9381000000016432860100000022e7b09f010000001aca6890410000001aca68904100000012ad208181000000027290640100000001394832010000000247a610010000000dfda4a2810000000015752a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,1,15,31],⟨[0],[]⟩⟩,[(28465,.height 6),(49509,.nested 3 4),(21699,.successor 4),(327,.slope 5 6)],0x10000001cc0448401000000152268b28100000015c2f2b84100000015c2f2b8410000000ec5a0ec8100000000cafd55010000001f5622fe0100000017a9fae54100000017a9fae5410000000ffdd2cc81000000016716450100000000cafd55010000000170714a010000000012b60a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,1,15,47],⟨[0],[]⟩⟩,[(11887,.height 6),(45249,.vote 3 4),(23945,.vote 4 5),(3983,.nested 3 4),(9957,.wait 4 5 4),(4979,.successor 5)],0x10000000b94c959410000000b265e04010000000a097cb1a10000000a097cb1a1000000087e300a01000000056796bac100000004a1f3840100000003dc4a51c100000003dc4a51c10000000316a11f810000000250f9c20100000003dc31e771000000018b476801000000018b46eac1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,1,15,63],⟨[0],[]⟩⟩,[(29457,.height 6),(49839,.nested 3 4),(20704,.successor 4)],0x10000001d14705e0100000015aacb3f810000001614d84bc10000001614d84bc10000000f15403981000000011f467b0100000021b814030100000019c74573c100000019c74573c100000011d676e48100000002ef46a901000000010cd9af0100000001f4d9c601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,1,17],⟨[0],[]⟩⟩,[(32907,.height 5),(49663,.nested 3 4),(17430,.successor 4)],0x10000001deed9740100000017430fd98100000016eb7a95c100000016eb7a95c10000000fe81bb78100000001e15dfb01000000262126fb010000001d7643b3c10000001d7643b3c100000014cb606c81000000037599de010000001bc059610100000014d04308c100000014d04308c10000000de02cb081000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,1,19],⟨[0],[]⟩⟩,[(32113,.height 5),(49674,.nested 3 4),(18212,.successor 4)],0x10000001dbf62930100000016e6b19c0100000016bc47748100000016bc4774810000000fb92c560100000001b2f6190100000025143000010000001c95fefb810000001c95fefb810000001417cdf701000000031b6bee0100000014d17128810000000de0f61b01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,1,21],⟨[0],[]⟩⟩,[(32011,.height 5),(49676,.nested 3 4),(18313,.successor 4)],0x10000001db9592a0100000016dad9620100000016b641b50100000016b641b5010000000fb32a400100000001acfb560100000024f1a058010000001c792bd5010000001c792bd5010000001400b75201000000030fce4c0100000014d1a817010000000de11aba01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,1,23],⟨[0],[]⟩⟩,[(31501,.height 5),(49683,.nested 3 4),(18817,.successor 4)],0x10000001d9b1b7701000000169fab3c8100000016982322c100000016982322c10000000f952ace81000000018f3a260100000024449025010000001be8de4dc10000001be8de4dc1000000138d2c768100000002d5c8c8010000000de19ae681000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,1,31],⟨[0],[]⟩⟩,[(31697,.height 5),(49717,.nested 3 4),(18586,.successor 4)],0x10000001da057cc0100000016b1a2d881000000169e218f41000000169e218f410000000f9beb528100000001977ed901000000231b9e14010000001ab27d84410000001ab27d844100000012495cf48100000002ee37aa01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,2,1],⟨[0],[]⟩⟩,[(9136,.height 5),(45315,.vote 0 1),(15081,.vote 3 4),(19186,.vote 4 5),(2421,.nested 0 1),(2862,.nested 3 4),(5999,.both 4 5)],0x10000000632a629e100000007c675bfc100000005ff715fc10000000532bdaa6100000004cc5bf2e10000000266311921000000040b0ad8e100000002aa63fd1100000001ffcbc5b100000000ccbb086100000002ffba08610000000332e2c27100000002662f0d1100000002662ad9c100000000ccbb086100000001330f2d8100000000ccb4c901000000000000000,0x61800c2020,6⟩,
  ⟨⟨[0,0,1,7,2,2],⟨[0],[1]⟩⟩,[(15591,.vote 0 1),(21436,.vote 3 4),(14596,.vote 4 5),(11383,.nested 0 1),(6324,.nested 3 4),(11383,.nested 4 5),(19287,.late 1 6)],0x10000000b7bd9edc100000011ec62fc610000000d4038d04100000009b794adc10000000a99c41f01000000054cdabc8100000009902c9c7100000005e3ac5b01000000046abf6f8100000001c44540010000000adb4dfc610000000711467041000000054cf45f0100000001c4503c81000000058e5d46e100000002a67dd90100000001c453e601000000000000000,0x4000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,7,2,3],⟨[0],[1]⟩⟩,[(11842,.vote 0 1),(20957,.vote 3 4),(13643,.vote 4 5),(12637,.nested 0 1),(6508,.nested 3 4),(13640,.both 4 5),(20772,.late 1 6)],0x10000000bd18e6e81000000126c6be2010000000da3015d010000000a0014c3010000000ae8cc8b01000000057462e70100000009f0460f01000000060f96b081000000048bb02cc100000001d1764d010000000745e34f81000000057469a40100000001d1764d0100000002ba3b8f0100000001d17d0a01000000000000000,0x6000,5⟩,
  ⟨⟨[0,0,1,7,2,5],⟨[0],[1]⟩⟩,[(37490,.vote 0 1),(16562,.vote 3 4),(13816,.vote 4 5),(3810,.nested 0 1),(4504,.nested 3 4),(9441,.both 4 5),(14377,.late 1 6)],0x1000000098f2eac510000000b4b75209100000009488a8b21000000082e19db21000000078cff2e2100000003c67ef4e100000005a1a10951000000043fd07eb100000003255f2c810000000142256fa100000003c696d47100000003c68edf4100000001423415a1000000014226b401000000000000000,0x60000,5⟩,
  ⟨⟨[0,0,1,7,2,7],⟨[0],[1]⟩⟩,[(23655,.vote 0 1),(19331,.vote 3 4),(13631,.vote 4 5),(10237,.nested 0 1),(5272,.nested 3 4),(11049,.both 4 5),(16826,.late 1 6)],0x100000009871e47210000000ed54071310000000add5809210000000819b1528100000008d63d6921000000046b181fe100000008349f8bb100000004f93b28f100000003aea48e410000000179080aa1000000046b2549410000000179080aa10000000179153401000000000000000,0xc00,5⟩,
  ⟨⟨[0,0,1,7,2,15],⟨[0],[1]⟩⟩,[(43814,.vote 0 1),(24008,.vote 3 4),(12871,.vote 4 5),(6436,.nested 0 1),(6436,.late 1 5),(6436,.late 1 6)],0x100000008458eba010000000b1860030100000008a1a0100100000007315ab80100000007315ab8010000000450d00801000000049f27f70100000002e08ab001000000022868040100000001704558010000000170455801000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,7,2,18],⟨[0],[1]⟩⟩,[(49739,.nested 3 4),(11322,.successor 4),(38939,.late 1 6)],0x10000001897bde6610000001ce469bce100000018393798c100000012e9d8544100000011377a35810000000333ff6f01000000292d69dc6100000022bcac0c41000000191655bca1000000062c41e6010000001974ad55e100000014d86a6fc10000000de59c4a81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,2,19],⟨[0],[1]⟩⟩,[(195,.vote 3 4),(30709,.nested 3 4),(15355,.successor 4),(53741,.late 1 6)],0x100000027ce1342d10000002a0dbbf391000000253c1159c100000020136109810000001ca4cb6f410000000cdec1080100000021f3f9e3a10000001c99931ec100000015732de1e1000000089476ec010000000cdeb7e04100000008947a9581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,2,23],⟨[0],[1]⟩⟩,[(29436,.nested 3 4),(14718,.successor 4),(2167,.late 1 4),(53679,.late 1 6)],0x100000028f2dfb9010000002b715dbb91000000265154f70100000020cd7218010000001d074e8d010000000d100ca90100000023d5d9a8410000001e7ae1d78100000015c57cbe8100000008b55dc60100000008b56c6c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,2,31],⟨[0],[1]⟩⟩,[(37836,.vote 3 4),(3461,.nested 0 1),(6923,.nested 3 4),(3461,.successor 4),(48319,.late 1 6)],0x1000000248b0fef610000002506c739e100000020fb0014c10000001f0be2d0410000001b000ba4810000000f0a22c4010000001b00278fe100000016f45917c100000010f95d54810000000a06cb9c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,3,1],⟨[0],[]⟩⟩,[(10178,.height 5),(37197,.vote 3 4),(50653,.vote 4 5),(704,.nested 3 4),(1267,.nested 4 5)],0x100000008e6b4638100000008d719070100000007c200234100000007b7ee03410000000690b53b01000000042e1f6a81000000027bc6ca010000000262997a0100000001fde43a0100000000ef237b8100000000c961584100000000bf4f38410000000097088d01000000003256f681000000004b87f00100000000325aa001000000000000000,0x70000000,6⟩,
  ⟨⟨[0,0,1,7,3,2],⟨[0],[1]⟩⟩,[(15994,.vote 0 1),(22540,.vote 3 4),(18045,.vote 4 5),(10217,.nested 0 1),(5676,.nested 3 4),(10217,.nested 4 5),(17312,.late 1 6)],0x10000000a4ee2cf410000000fc553f4010000000be4e122c100000008b8e825410000000983e74f0100000004c1f3a7810000000549438c0100000003f6f2a9010000000195faaa01000000096d694c010000000657f3cfc100000004c1f751010000000195fe53810000000260f7ff010000000195faaa01000000000000000,0xc000,5⟩,
  ⟨⟨[0,0,1,7,3,3],⟨[0],[1]⟩⟩,[(7458,.vote 0 1),(25320,.vote 3 4),(18482,.vote 4 5),(11468,.nested 0 1),(6371,.nested 3 4),(11468,.nested 4 5),(19432,.late 1 6)],0x10000000b921044e1000000110fad01810000000d59c1adc100000009ca5d07410000000aae35468100000005571c780100000005eefc794100000004733dd02100000001c7b42801000000071ecb21c1000000055718ce8100000001c7b4280100000002ab88bdc100000001c7b07e81000000000000000,0x6000,5⟩,
  ⟨⟨[0,0,1,7,3,5],⟨[0],[1]⟩⟩,[(49263,.vote 0 1),(20484,.vote 3 4),(19997,.vote 4 5),(1179,.nested 3 4),(2472,.both 4 5),(6604,.late 1 6)],0x100000005520eaae100000004f0c2f28100000004a6f67fc1000000049618df4100000003e1968b8100000002420ba1010000000239223721000000019df33a6100000000f6d4d90100000001362fe7c100000000fd180081000000005461ef010000000054542281000000000000000,0x1818003820080,7⟩,
  ⟨⟨[0,0,1,7,3,7],⟨[0],[1]⟩⟩,[(58506,.vote 0 1),(14049,.vote 3 4),(10060,.vote 4 5),(2765,.nested 3 4),(5795,.both 4 5),(8825,.late 1 6)],0x1000000067f524fd10000000607a6aa1100000005b2c7d0a10000000572dad64100000004a284b7e100000002514008a1000000029bc8eec100000001ee65d77100000000c5c002e1000000025144af4100000000c5c002e100000000c5c4a981000000000000000,0xc61800,6⟩,
  ⟨⟨[0,0,1,7,3,15,1],⟨[0],[]⟩⟩,[(12442,.height 6),(34907,.vote 3 4),(19547,.vote 4 5),(21084,.vote 5 6),(4494,.wait 4 5 4),(7527,.nested 5 6)],0x10000000d10bf39e10000000cab1a3e810000000b890818010000000b70e93b8100000009e32a628100000006976ef781000000057e2a07010000000464eec9c1000000034bb38c8100000002bf22832100000001193d120100000007928ddfe10000000697754701000000067f566a81000000057e361a81000000034bb7c181000000023272d10100000001a5d61cc10000000119396881000000011944f081000000000000000,0x1900000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,7,3,15,2],⟨[0],[1]⟩⟩,[(15695,.vote 0 1),(3037,.vote 3 4),(30144,.vote 5 6),(12029,.nested 0 1),(7182,.wait 4 5 4),(12029,.nested 5 6),(19884,.late 1 7)],0x10000000c5639ee81000000128bdee0f10000000de57b9c710000000a94c274810000000b757d9e8100000008c753f28100000008c73f69010000000705cd6d4100000005445b71810000000463b6fd2100000001c1777a010000000b8600f8f100000007c059717100000006311730810000000463a941810000000382d8fb0100000002a222bc4100000001c16c7d8100000001c1815081000000000000000,0x30000,4⟩,
  ⟨⟨[0,0,1,7,3,15,3],⟨[0],[1]⟩⟩,[(11654,.vote 3 4),(3379,.vote 4 5),(25081,.vote 5 6),(14091,.nested 0 1),(8412,.wait 4 5 4),(14091,.nested 5 6),(23292,.late 1 7)],0x10000000fbbced5010000001694109db100000011eb32ea710000000dad528f010000000eb49685c10000000ad97ebce10000000a48835701000000083a0192c1000000062b7fce8100000005243784c1000000020e7c46010000000ab87ff571000000088921b3c100000005b5480de1000000041d0e85010000000315cae3c1000000020e874281000000020e7cf101000000000000000,0x1800,4⟩,
  ⟨⟨[0,0,1,7,3,15,5],⟨[0],[1]⟩⟩,[(29316,.vote 3 4),(14190,.vote 4 5),(21369,.vote 5 6),(6452,.wait 4 5 4),(10808,.nested 5 6),(17865,.late 1 7)],0x100000012015ef64100000010d0c46ba10000000ff591ac81000000106d8c8d810000000e326ff2010000000976f455010000000748875601000000064f4e110100000004bb78b80100000003f186ad410000000193ce060100000009546d728100000007e337da0100000004bb8a4301000000025dcb02010000000193dcac010000000193d0eb01000000000000000,0x180000,5⟩,
  ⟨⟨[0,0,1,7,3,15,7],⟨[0],[1]⟩⟩,[(35485,.vote 3 4),(17943,.vote 4 5),(14426,.vote 5 6),(5905,.wait 4 5 4),(9891,.nested 5 6),(16350,.late 1 7)],0x100000010571cabd10000000f63b6dd810000000e9b1ae6a10000000e7b694ae10000000cfe3a150100000008a97c98c100000006aa6a0a8100000005c65389c10000000454bf1c81000000039bf59cb100000001719642010000000737e10d010000000454b9d2c1000000022a5be4c10000000171929881000000017194a1c1000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,7,3,15,15],⟨[0],[1]⟩⟩,[(43582,.vote 0 1),(23436,.vote 3 4),(14207,.vote 4 5),(8521,.vote 5 6),(1755,.both 4 5),(2807,.nested 5 6),(5692,.late 1 7)],0x100000005c3713601000000056dcb3e01000000052620e971000000051ebf5f91000000047f96b0810000000332823ea1000000027f671431000000020ec3a13100000001b5e4b86100000001551adc5100000000a514be0100000001434404a1000000006bbb3c61000000006bcd8be1000000000000000,0x181048000860200000000,6⟩,
  ⟨⟨[0,0,1,7,3,15,19],⟨[0],[1]⟩⟩,[(60635,.vote 3 4),(17099,.late 1 6),(20544,.late 1 7),(1722,.slope 5 6)],0x10000001b58612b010000001915c1c1e10000001723679a010000001723679a0100000012ee6e09010000000db3d07d010000000fdd8218010000000d61af19010000000a09452781000000064f815601000000043500e4010000000869e47c01000000064f6b5d010000000434f23e01000000000000000,0x1800000,5⟩,
  ⟨⟨[0,0,1,7,3,15,23],⟨[0],[1]⟩⟩,[(56382,.vote 3 4),(10961,.late 1 6),(25425,.late 1 7),(7232,.slope 5 6)],0x10000001a6e93a701000000183f469c41000000165d90a101000000165d90a101000000124c8d9b010000000c3530d4010000000e4201db010000000a30fed501000000082541af010000000619848901000000041103060100000006198489010000000411030601000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,7,3,15,31],⟨[0],[1]⟩⟩,[(59634,.vote 3 4),(6869,.late 1 6),(24621,.late 1 7),(8876,.slope 5 6)],0x100000016e015b70100000014fc0ab841000000135b261101000000135b2611010000000fd6366b01000000091e05c4010000000ca2f56a01000000091e05c4010000000599161e0100000005476779010000000384efa6010000000384efa601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,3,15,47],⟨[0],[1]⟩⟩,[(34777,.vote 3 4),(26952,.vote 4 5),(4948,.nested 3 4),(12370,.wait 4 5 4),(6185,.successor 5),(14768,.late 1 7)],0x10000000db7d60fa10000000cf72050010000000c783396c10000000bef06cd410000000a8d19220100000006b6e4388100000004cbced90100000003d63f140100000002e0af4f0100000004cbc223e100000001eb1f8a0100000001eb155f81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,3,15,63],⟨[0],[1]⟩⟩,[(59449,.vote 3 4),(3908,.nested 0 1),(3908,.nested 3 4),(32735,.late 1 7)],0x10000001b076d4a810000001b4d44436100000018a05240010000001788cca20100000014dbd030010000000d8ab3960100000013ee0fee010000000fb9bed2010000000af9aae7010000000a1a0ccf0100000007511c9a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,3,19],⟨[0],[1]⟩⟩,[(5878,.vote 3 4),(28961,.nested 3 4),(14480,.successor 4),(50681,.late 1 6)],0x1000000266f363221000000249ae36c2100000024695942410000001f85a9bd810000001c4916df410000000c23197b010000001af8d1aac1000000143a9ccae100000008177016010000000c232d9f41000000081773bf81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,3,23],⟨[0],[1]⟩⟩,[(3885,.vote 3 4),(29574,.nested 3 4),(14787,.successor 4),(51754,.late 1 6)],0x1000000273f8fe7410000002561544c41000000252ec089810000001fb7583f010000001c693d76810000000c64e72f010000001ceb7d944100000014a83520c1000000084344ca0100000008434c1d01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,3,31],⟨[0],[1]⟩⟩,[(10781,.height 0),(49086,.vote 3 4),(40133,.late 1 6)],0x10000001f658019010000001f657f32210000001ae9493a010000001ae9493a01000000166d125b010000000d74a49d0100000011f0db7c010000000d74a49d0100000008f86dbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,1],⟨[0],[]⟩⟩,[(14823,.height 5),(35494,.vote 1 2),(15515,.vote 3 4),(20561,.vote 4 5),(4860,.nested 3 4),(8748,.nested 4 5)],0x10000000db6e781010000000b531a690100000009e99595010000000a2f1b6f010000000825af8c010000000412d7c6010000000486b6dc010000000365092501000000015b9d4201000000079aa3d8010000000528ef2e01000000056e7508010000000412d7c601000000015b9d420100000002096be301000000015b9d4201000000000000000,0x62200,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,7,5,2],⟨[0],[1]⟩⟩,[(45851,.vote 0 1),(32353,.vote 1 2),(6040,.vote 3 4),(6897,.vote 4 5),(13,.nested 0 1),(1407,.nested 3 4),(2948,.both 4 5),(4490,.late 1 6)],0x100000003d24191c10000000314a6e0c100000002d21483c100000002e576ac41000000025baf1101000000012dd7018100000001531404c100000000fb9607c10000000064a1e28100000001821f56c10000000171ddeb01000000012dc969810000000064933c810000000064a2f081000000000000000,0x101840802,9⟩,
  ⟨⟨[0,0,1,7,5,3],⟨[0],[1]⟩⟩,[(16985,.vote 1 2),(26938,.vote 3 4),(41928,.vote 4 5),(1038,.nested 3 4),(2176,.both 4 5),(10934,.late 1 6)],0x10000000a7cb1b0810000000897395841000000080b0bac810000000819e4f18100000006d9a54d010000000446d8640100000003ade3cc810000000292c6860100000001fe49d401000000011109468100000000dec7d101000000004a44bc01000000004a3e5901000000000000000,0x400c2000,6⟩,
  ⟨⟨[0,0,1,7,5,5],⟨[0],[1]⟩⟩,[(14372,.vote 0 1),(22946,.vote 1 2),(19009,.vote 3 4),(16791,.vote 4 5),(4595,.nested 3 4),(8272,.nested 4 5),(14016,.late 1 6)],0x10000000c0b1df44100000009a2abec4100000008e91d744100000009a12dd0c100000007b425628100000003da14860100000004478e09410000000335aafc210000000148aca0010000000522d1a0c100000003da1f82810000000148bb460100000001ecfd71c10000000148a8f681000000000000000,0xc18210,6⟩,
  ⟨⟨[0,0,1,7,5,7],⟨[0],[1]⟩⟩,[(37921,.vote 0 1),(39045,.vote 1 2),(6650,.vote 3 4),(5904,.vote 4 5),(1651,.nested 3 4),(3459,.both 4 5),(5370,.late 1 6)],0x1000000048855b7c1000000039c27660100000003550f9bc1000000037b39eb2100000002d5c7cae1000000016dcb34a10000000198ece901000000012e7b0e31000000007be554e1000000016217cc410000000076008ae1000000007616b681000000000000000,0x630800,6⟩,
  ⟨⟨[0,0,1,7,5,15,1],⟨[0],[]⟩⟩,[(15051,.height 6),(38693,.vote 1 2),(2007,.vote 4 5),(24305,.vote 5 6),(5401,.gap 1 2),(5436,.wait 4 5 4),(9106,.nested 5 6)],0x10000000d2fb22d010000000a232a808100000009503560010000000ba8e084e100000008a419c80100000006fb2e408100000007da18f6010000000550d4cd8100000003fc9cdb01000000035280d2c100000001542cf601000000073436628100000004a8e68b8100000007024327e100000004a6e16e8100000003a8bdd98100000003dd92140100000001fe646681000000015442ef0100000001543a1901000000000000000,0x18000200000,5⟩,
  ⟨⟨[0,0,1,7,5,15,2],⟨[0],[1]⟩⟩,[(35393,.vote 3 4),(17904,.vote 4 5),(21912,.vote 5 6),(4554,.wait 4 5 4),(7628,.nested 5 6),(12609,.late 1 7)],0x10000000cb541d3210000000c75ba8ee10000000b983d5a410000000b439015c10000000a0527a50100000006ae199f810000000523f4c40100000004740f780100000003570b9a0100000002c88cb161000000011d03de0100000006e4a738e10000000695abf3410000000591182d0100000003570e058100000001ab85cd01000000011d03de01000000011d064981000000000000000,0x180000000000,5⟩,
  ⟨⟨[0,0,1,7,5,15,3],⟨[0],[1]⟩⟩,[(35512,.vote 1 2),(289,.vote 4 5),(28960,.vote 5 6),(6473,.wait 4 5 4),(10843,.nested 5 6),(17923,.late 1 7)],0x1000000104ca779410000000cead151e10000000c4b1787410000000b68de05f10000000a0e2074e100000007f61288d1000000074e94688100000006548c3ac100000004bf67cc8100000003f4d068b100000001951ef00100000006c12b3f41000000054ec3a4e100000004014530d1000000025fbee2c1000000019529ec8100000001952163c1000000000000000,0xc00600200,6⟩,
  ⟨⟨[0,0,1,7,5,15,5],⟨[0],[1]⟩⟩,[(19118,.vote 1 2),(20327,.vote 5 6),(8857,.wait 1 2 1),(8419,.wait 4 5 4),(15907,.nested 5 6),(26244,.late 1 7),(1128,.slope 4 5)],0x100000014e5289a010000000f35f7cbc10000000ed7ed484100000013e552ac910000000e6c403c210000000b3cb82a310000000db7c01ac1000000093dee19c100000006ee73088100000005c6b2cb11000000024f7ce6010000000bcf1d8791000000077dc98a210000000575ffeb3100000006c94968c1000000037735dac1000000024f793c81000000024f788941000000000000000,0x22100,5⟩,
  ⟨⟨[0,0,1,7,5,15,7],⟨[0],[1]⟩⟩,[(23002,.vote 1 2),(18238,.vote 3 4),(9753,.vote 4 5),(18632,.vote 5 6),(5580,.wait 4 5 4),(9346,.nested 5 6),(15449,.late 1 7)],0x100000010a0b0f3010000000df9385fa10000000d2cb13d010000000db04ea4410000000bc483f201000000082f43c101000000064c5459010000000574d2ab8100000004179eeb01000000036911eec1000000015d376a0100000006d20aef0100000004179d8301000000020bc82281000000015d301701000000015d3d5501000000000000000,0x181000,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,1],⟨[0],[]⟩⟩,[(16499,.height 7),(14522,.vote 1 2),(11465,.vote 5 6),(24957,.vote 6 7),(8218,.wait 1 2 1),(5136,.both 4 5),(8218,.nested 5 6),(10985,.nested 6 7)],0x100000010d8af5d410000000cfdb484810000000c5f5acc41000000104082bf110000000c19c819810000000a79b8d9810000000c4919748100000008b315a3410000000764fee00100000006297a75e100000003b27f7781000000058bc484810000000314c8a3410000000314bf7b81000000013b837c010000000a115c334100000006d38b1e410000000ab4b31111000000072bba298100000006296ca781000000075b0b84810000000462c9714100000003b2746c010000000314b1bfe1000000013b787f810000000314bf68c1000000013b836d01000000013b7c1a01000000000000000,0x310000000000,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,2],⟨[0],[1]⟩⟩,[(8981,.vote 5 6),(13177,.vote 5 7),(11153,.vote 6 7),(8387,.both 4 5),(13420,.nested 5 6),(17939,.nested 6 7),(26943,.late 1 8)],0x1000000185fd55c3100000018b661dd5100000016d1606eb1000000156e9fe8a1000000135fdbb0e100000010997d43e10000000f45a91bc10000000db31432010000000b91806e310000000a1001e83100000006099fee810000000a100e9fb10000000609aa1ae10000000507fe281100000002033688010000000f09290d810000000e25c2e2e10000000bb5d969110000000a100577f100000007299b47b10000000609a2c7e10000000507f99431000000020332de810000000508064bb100000002033d0ae100000002032e64e1000000000000000,0x30000,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,3],⟨[0],[1]⟩⟩,[(6631,.vote 5 6),(12037,.vote 5 7),(2462,.vote 6 7),(9919,.both 4 5),(15871,.nested 5 6),(21216,.nested 6 7),(31864,.late 1 8)],0x10000001c28360f510000001b5f18ac010000001a5100210100000018ad6ed981000000163e79433100000012f65b0e61000000116471a5210000000f885752210000000d031e0c910000000b1f85dd91000000065cf00e810000000be67a3f910000000723e55ae100000005f33641f1000000026148900100000010bb64fca10000000dd98266d10000000bd2815e6100000008647da221000000070fe8a49100000005f3489171000000026157360100000005f344d7910000000261543ae10000000261493e61000000000000000,0x40,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,5],⟨[0],[1]⟩⟩,[(13896,.vote 5 6),(14202,.vote 6 7),(6759,.both 4 5),(13372,.nested 5 6),(19060,.nested 6 7),(3197,.late 1 5),(29514,.late 1 8)],0x10000001dc97bc6b10000001be6dee4010000001a35d012a10000001ab827bb6100000017247c075100000013da6d752100000013bbf4e08100000010a89a60810000000e031b50310000000baec14c3100000007027da6010000000a839d1e2100000005d75eb1b100000005d75eb1b100000002562ec401000000105027f7410000000dcbc0f7510000000bae98c4710000000a650805b1000000087cc4e7b100000007025d396100000005d74c62310000000256201e0100000005d748797100000002561cfd6100000002561cfd61000000000000000,0x20,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,7,5,15,15,7],⟨[0],[1]⟩⟩,[(13736,.vote 5 6),(13526,.vote 6 7),(8468,.both 4 5),(14310,.nested 5 6),(19482,.nested 6 7),(952,.late 1 5),(29525,.late 1 8)],0x10000001bf2bffbf10000001a77dcbb2100000018e4614c0100000018596a33f100000016199444c1000000131475ae0100000011b499eec10000000fe58077410000000d77dec1810000000b393f1c6100000006bbf773010000000a19d8b801000000059c957761000000059c9e9f21000000023eaa42010000000d1eeb3cc10000000b3921c701000000080a2c904100000006bbdffb81000000059c957761000000023ea2ef01000000059c8a7181000000023e9a1d81000000023ea17081000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,15],⟨[0],[1]⟩⟩,[(23705,.vote 1 2),(13525,.vote 5 6),(11730,.vote 6 7),(7058,.gap 1 2),(5532,.both 4 5),(8851,.nested 5 6),(11831,.nested 6 7),(17769,.late 1 8)],0x100000010985faac10000000cc0ef3b610000000c9f9f94c10000000fafb547810000000c42be40810000000b481ee6210000000ba7260cc100000008b52ee9c100000007f6a45d0100000006a2e68e0100000003fb4f9a8100000005f911dc41000000035176800100000003517b13e10000000153c66c0100000006a2e86c2100000003fb51190100000003517680010000000153c2c28100000003518185e10000000153cb94010000000153cf3d81000000000000000,0x281400800,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,21],⟨[0],[1]⟩⟩,[(21762,.vote 1 2),(30919,.vote 3 4),(10424,.vote 4 5),(6894,.vote 5 6),(359,.successor 4),(4657,.nested 5 6),(9761,.both 6 7),(15224,.late 1 8)],0x100000011f400a0e10000000f566d63e10000000e8ce0d0e10000000ea16b9ae10000000ce3964de10000000967ebb3e1000000092f7a3fe100000007c007cac100000006818329f10000000456635d310000000340c3431100000005346d32910000000340bfe6e100000001f3b0a7d1000000014d1ae7a100000005dfff903100000004c8bbdd3100000003e74e06c1000000014d1ae7a1000000014d183781000000000000000,0x19400194020000,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,23],⟨[0],[1]⟩⟩,[(18533,.vote 1 2),(31509,.vote 3 4),(16045,.vote 4 5),(7573,.vote 5 6),(315,.successor 4),(4089,.nested 5 6),(8570,.both 6 7),(13366,.late 1 8)],0x1000000101272e6c10000000dc69766810000000d15a3e2c10000000d27aa24c10000000ba03f81c100000008916a3bc1000000083148d26100000006cde9ee8100000005b643a15100000003ced536e100000002db1e90a10000000491d90ae100000002db2510b100000001b6ad7a21000000012472a041000000043348f621000000036d5d1401000000012472a041000000012477d381000000000000000,0x22004201000,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,31],⟨[0],[1]⟩⟩,[(19375,.vote 0 1),(36043,.vote 1 2),(6159,.vote 4 5),(14911,.vote 5 6),(5662,.vote 6 7),(213,.successor 4),(2771,.nested 5 6),(5808,.both 6 7),(9058,.late 1 8)],0x10000000a3b7a6d0100000008ad17e44100000008352ce101000000081327621100000007381e2a0100000006a53af9210000000673179841000000057608e14100000004a539428100000002b59de60100000002529da4010000000318c0204100000001ef80d721000000012941d00100000000c6348c0100000002529b9e8100000000c6348c0100000000c6328681000000000000000,0x48001f0004800,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,47],⟨[0],[1]⟩⟩,[(33031,.vote 0 1),(43266,.vote 1 2),(531,.vote 3 4),(6874,.vote 4 5),(3110,.vote 5 6),(3238,.both 4 5),(1500,.successor 5),(3476,.late 1 7),(4975,.late 1 8)],0x1000000084099136100000006cce8ec41000000065d0721610000000607326c4100000005720d4541000000054480f5e100000003e86ec5810000000353499e8100000002efdde861000000037ef4bba100000001f12c9c8100000002b7fff641000000012a42e0c100000001f12c7bb100000000c6d7520100000001f13ecb3100000000c6e5f80100000000c6e5ddc1000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,63],⟨[0],[1]⟩⟩,[(42219,.vote 0 1),(47586,.vote 1 2),(4819,.vote 5 6),(2688,.late 1 7),(2688,.late 1 8)],0x10000000568470001000000047bd520010000000434a900010000000434a90001000000039ada000100000003010b0001000000039ada000100000003010b000100000002673c00010000000200b20001000000018085800100000001339e000100000000e6b6800100000000e6b680010000000099cf00010000000099cf0001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,5,15,15,79],⟨[0],[1]⟩⟩,[(10565,.gap 4 6),(19875,.nested 5 6),(15220,.successor 6),(14279,.late 1 5),(40063,.late 1 8)],0x10000002910fc7681000000289478664100000025c50aa88100000022fe3fc4810000001fb24df6810000001e8a87462100000016d8c66081000000138cd4928100000012827d96c1000000128283150100000008544ab30100000018fd068cc10000000de1df90a10000000de1e42481000000058d8722010000000de1f1e021000000058d921e81000000058d95c801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,95],⟨[0],[1]⟩⟩,[(26826,.nested 5 6),(13413,.successor 6),(6407,.late 1 6),(53353,.late 1 8)],0x1000000357f215e8100000031e88a44810000002ed1620e810000002ed1620e810000002823a2be8100000023b5830d0100000028ddc7550100000022300805010000001dc1e8538100000011dac530010000000d6413e4010000001dc1e8538100000016516d54410000000d6413e40100000008ed62980100000008ed5b4501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,111],⟨[0],[1]⟩⟩,[(10482,.vote 5 6),(29839,.gap 4 6),(59678,.late 1 8)],0x10000002eafcf16010000002e702e05c10000002b5a1bb9010000002804685c0100000024aeb4ff010000001fae27f3810000001aad9ae8010000001757e78b010000001402342e010000001aad9ae8010000000d56cd7401000000227592c1010000001402342e010000001902c139810000000d56cd740100000006ab66ba01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,5,15,15,127],⟨[0],[1]⟩⟩,[(36705,.vote 5 6),(6701,.successor 0),(6701,.nested 5 6),(49892,.late 1 8)],0x10000002ea0233ec10000002e403dddc1000000296c931e410000002aec024c4100000025589660410000001ff5185a0100000025b8722bc10000002025063fc10000001ac1883981000000146e64b6810000000f3ad4960100000018a4cd67e100000012998ebd8100000010ba43c4010000000b26d7d801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,5,15,21],⟨[0],[1]⟩⟩,[(53386,.vote 3 4),(6835,.gap 1 2),(4537,.late 1 6),(25007,.late 1 7),(10235,.slope 5 6)],0x100000014b1f4db0100000010a12c61010000000fdd98110100000012ebcc35010000000e176f6b01000000077ce9fb010000000a391b3f8100000005d6489f01000000042fa7430100000004f3e41401000000034d42b80100000008219f820100000004f3e41401000000034d42b801000000000000000,0x8000000,6⟩,
  ⟨⟨[0,0,1,7,5,15,23],⟨[0],[1]⟩⟩,[(59667,.vote 3 4),(2416,.late 1 6),(26083,.late 1 7),(11834,.slope 5 6)],0x100000012de1095010000001127ff58e10000000faeb3ac010000000faeb3ac010000000c7f56c30100000006209cf10100000007b84f0f010000000488f2260100000002f140080100000004c7006101000000032f55960100000004c7165a01000000032f643c01000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,7,5,15,31],⟨[0],[1]⟩⟩,[(60976,.vote 3 4),(5338,.gap 1 2),(923,.late 1 6),(22149,.late 1 7),(10613,.slope 5 6)],0x10000000eb28f55010000000b85bf9f010000000aed0599010000000d4fe85101000000098a5e950100000004622dd5010000000827b7910100000004622dd50100000001ce15750100000003de24900100000002941860010000000294186001000000000000000,0xc00000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,7,5,15,47],⟨[0],[1]⟩⟩,[(25833,.vote 1 2),(23328,.vote 3 4),(26105,.vote 4 5),(7994,.wait 4 5 4),(16739,.late 1 7)],0x1000000112c0148410000000e4bcc3d210000000d6e3116410000000d991907c10000000ba4bcf60100000007bc04d28100000005c7b1450100000004cd7efa0100000003d34caf01000000071eacaf6100000003bdd0320100000001f4538d81000000000000000,0x50000,6⟩,
  ⟨⟨[0,0,1,7,5,15,63],⟨[0],[1]⟩⟩,[(5091,.height 0),(9024,.vote 1 2),(66933,.vote 3 4),(18952,.late 1 7)],0x1000000127509600100000010f1c2b7010000000ed38c28010000000ed38c28010000000cb55390010000000878e260010000000a971af8010000000878e26001000000065aa9c801000000065aa9c801000000043c713001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,5,21],⟨[0],[1]⟩⟩,[(9745,.vote 3 4),(27771,.nested 3 4),(13885,.successor 4),(48599,.late 1 6)],0x100000024db0376e100000020c60a0da10000001e42a4424100000022ea6a40c10000001b28198c810000000ba378240100000019dd24d1410000001365dc122100000007c259dc010000000ba3814bc100000007c2563281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,23],⟨[0],[1]⟩⟩,[(9595,.vote 3 4),(27817,.nested 3 4),(13908,.successor 4),(48680,.late 1 6)],0x100000024eabdf42100000020d40775c10000001e4f8f24c100000022f94e82410000001b33afdb810000000ba8728e010000001b33c4ea21000000136e1ef06100000007c5ab780100000007c5a07b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,5,31],⟨[0],[1]⟩⟩,[(9709,.height 0),(54149,.vote 3 4),(36142,.late 1 6)],0x10000001c463766010000001c463830c1000000183c2f7c01000000183c2f7c0100000014322792010000000c1e17be0100000010281fa8010000000c1e17be0100000008140fd401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,1,1],⟨[0],[]⟩⟩,[(20130,.height 6),(15782,.vote 3 4),(22210,.vote 4 5),(13293,.vote 5 6),(5455,.nested 3 4),(9819,.nested 4 5),(13311,.nested 5 6)],0x100000014e1a828c10000001396c791c100000011fc4b574100000011fc4b57410000000f3df2ed010000000925307b81000000079ef7a1c100000004929a12810000000b1686c011000000094c121881000000094c121881000000079ee0be6100000003cf72a92100000003cf72a92100000001862fb2010000000d42b9aec10000000b2074b6410000000b2074b64100000009253425010000000492a1658100000003cf8064c100000001863aae810000000729cef4c100000005caa7538100000005caa75381000000049284198100000001862c088100000001862c0881000000000000000,0x18a000,5⟩,
  ⟨⟨[0,0,1,7,7,1,2],⟨[0],[]⟩⟩,[(16855,.height 6),(15275,.vote 3 4),(28149,.vote 4 5),(15231,.vote 5 6),(4341,.nested 3 4),(7814,.nested 4 5),(12335,.both 5 6)],0x1000000105d5d49210000000ffa8db6c10000000e5037de410000000e1c5743e10000000c21464e21000000074730bee100000006109d314100000003a399452100000008f36011b1000000076614489100000007704e42e100000006108665510000000308469bb100000003084207d10000000136838a6100000009e9fc02e100000008dae7ef9100000007473824a100000003a3a61fc100000003085457510000000136923061000000049be8464100000003a3819381000000013681bf0100000001367e1581000000000000000,0x7300000,6⟩,
  ⟨⟨[0,0,1,7,7,1,3],⟨[0],[]⟩⟩,[(16648,.height 6),(16384,.vote 3 4),(29582,.vote 4 5),(13197,.vote 5 6),(4288,.nested 3 4),(7718,.nested 4 5),(12183,.both 5 6)],0x10000001029e94b210000000f95136ba10000000e2336db810000000deff9e8210000000bfb23cba100000007304f6be100000005fd9adf2100000003982eac2100000008d74451f1000000074ed53d110000000758f1100100000005fd78103100000002fec027f100000002fec94fb10000000132ba396100000008bef0d95100000007303ae621000000039820bfc100000002fec94fb10000000132ba3961000000048d65108100000003980c3a010000000132ac4d010000000132b3a001000000000000000,0x1c7200000,7⟩,
  ⟨⟨[0,0,1,7,7,1,5],⟨[0],[]⟩⟩,[(16216,.height 6),(16066,.vote 3 4),(29846,.vote 4 5),(14311,.vote 5 6),(4177,.nested 3 4),(7518,.nested 4 5),(11867,.both 5 6)],0x10000000fbe83fc410000000f149556f10000000d935e0a610000000dc546c4410000000bab86f4a1000000070086126100000005d5ce5ee100000003804857a1000000089c9300710000000728298881000000071e51b8d100000005d5b3d6b100000002ead9af9100000002eae76b31000000012ac2c7e10000000884da40d100000007007bd52100000003803dbac100000002eae76b31000000012ac2c7e1000000046f3085410000000380337d81000000012ab82b01000000012ac32781000000000000000,0x38e400000,7⟩,
  ⟨⟨[0,0,1,7,7,1,7],⟨[0],[]⟩⟩,[(15545,.height 6),(16176,.vote 3 4),(30713,.vote 4 5),(14978,.vote 5 6),(4004,.nested 3 4),(7207,.nested 4 5),(11376,.both 5 6)],0x10000000f0bc833810000000e74d74b010000000d0390c4410000000d0390c4410000000b2fe8eb0100000006b65ae0810000000597f89e81000000035b304401000000085564584100000006dc5f9f0100000006dc5f9f010000000597ea7bc100000002cbf67ca100000002cbfb1081000000011e656c0100000006b6533b01000000035b2a9c8100000002cbfb1081000000011e656c01000000035b22f701000000011e5fc481000000011e636e01000000000000000,0x1c72000000,7⟩,
  ⟨⟨[0,0,1,7,7,1,15],⟨[0],[]⟩⟩,[(1211,.height 5),(9671,.height 6),(21389,.vote 3 4),(40421,.vote 4 5),(17379,.vote 5 6),(353,.nested 3 4),(3563,.nested 4 5),(6011,.both 5 6)],0x10000000af87077610000000aac309101000000099afa5e31000000099afa5e3100000008400aa1c1000000058011b5e100000003355ac9d100000002c0109ba1000000057864cb71000000049041ea31000000049041ea3100000003aaa565b1000000024ab154f1000000016007727100000000eab515e100000002bff2744100000000eaa66fe100000000eaa59481000000000000000,0xe1e40000000000000,8⟩,
  ⟨⟨[0,0,1,7,7,1,23],⟨[0],[]⟩⟩,[(5495,.height 5),(7693,.height 6),(23160,.vote 3 4),(44215,.vote 4 5),(12844,.vote 5 6),(4396,.nested 3 4),(2198,.successor 4)],0x10000000c67b4f5010000000c67b4f5010000000aee6529010000000aee65290100000009d3695001000000062421d201000000062421d20100000003af477e0100000005a65c8e0100000004ca43570100000004ca435701000000044c7e130100000001d7a3bf01000000031210e901000000013a6d2a01000000031210e901000000013a6d2a01000000013a6d2a01000000000000000,0x33b30000000000,7⟩,
  ⟨⟨[0,0,1,7,7,1,31],⟨[0],[]⟩⟩,[(5558,.height 5),(5558,.height 6),(25666,.vote 3 4),(47113,.vote 4 5),(16105,.vote 5 6)],0x10000000b2e4824010000000b2e48240100000009f040200100000009f040200100000008b2381c01000000063628140100000004591c0e0100000003ba180c0100000004591c0e0100000003ba180c0100000003ba180c01000000031b140a0100000001dd0c060100000001dd0c0601000000013e080401000000013e080401000000000000000,0x99000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,1,33],⟨[0],[]⟩⟩,[(32319,.height 6),(41369,.nested 3 5),(8274,.nested 4 5),(18039,.successor 5)],0x100000020497ecc01000000197b2589810000001945aabdc10000001945aabdc10000001241d6af81000000043a2e93010000000d79521f8100000001c1777a010000002900d7c5c10000002078eab0810000002078eab08100000017f0fd9b4100000006e12370c100000011f128638100000003311bb0010000001e0d4a6c01000000171deb2ec1000000171deb2ec1000000102e8bf181000000024fcd77010000000b8ef10381000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,7,7,1,35],⟨[0],[]⟩⟩,[(31808,.height 6),(41374,.nested 3 5),(8275,.nested 4 5),(18543,.successor 5)],0x1000000202a690881000000193f22fd010000001926bd42c10000001926bd42c10000001223117d01000000041bb9f1810000000d5b26bc0100000001a3aef701000000284508daa10000001fd9eeebe10000001fd9eeebe1000000176ed4fd210000000698a11fa1000000117d5b9d0100000002f7078601000000171ea249c1000000102f0c1e01000000024fdfc6810000000b8f4c9101000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,1,37],⟨[0],[]⟩⟩,[(31752,.height 6),(41375,.nested 3 5),(8275,.nested 4 5),(18598,.successor 5)],0x10000002026eb7a8100000019387c1b8100000019234533010000001923453301000000121f9eeb810000000418525c810000000d57d1768100000001a064ae010000002830890d210000001fc892f3a10000001fc892f3a100000017609cda210000000690b0a7210000001170b9f88100000002f0ad8c01000000171ebdc101000000102f1e6d81000000024fdfc6810000000b8f5ee081000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,1,39],⟨[0],[]⟩⟩,[(31436,.height 6),(41379,.nested 3 5),(8276,.nested 4 5),(18910,.successor 5)],0x10000002013adf101000000191351f28100000019101bcdc100000019101bcdc1000000120c89aa8100000004056564010000000d451b6c81000000018de93c0100000027bc8d95810000001f666151410000001f666151410000001710350d010000000663dc8481000000112924c68100000002ccbe5401000000102f8c4a81000000024ff216010000000b8fa81e81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,1,47],⟨[0],[]⟩⟩,[(30050,.height 6),(10690,.nested 3 5),(38983,.nested 4 5),(20277,.successor 5)],0x1000000206baf3d01000000191cd8e9810000001968874d410000001968874d4100000012655f5d810000000c46bbcb81000000045f0f7e01000000013d07ab010000002663a477010000001e5b96fa410000001e5b96fa410000001653897d810000000f42b6688100000006436e8401000000022f372e010000000ae4480c81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,1,55],⟨[0],[]⟩⟩,[(30050,.height 6),(38983,.nested 3 5),(10690,.nested 4 5),(20277,.successor 5)],0x1000000206baf3d01000000191cd8e9810000001968874d410000001968874d4100000012655f5d81000000045f0f7e010000000c46bbcb81000000013d07ab010000002663a477010000001e5b96fa410000001e5b96fa410000001653897d8100000006436e84010000000f42b66881000000022f372e010000000ae4480c81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,1,63],⟨[0],[]⟩⟩,[(21479,.height 6),(30220,.nested 3 4),(34585,.nested 4 5),(13716,.successor 5)],0x1000000185a582061000000135ac41ae100000013740938a100000013740938a10000000f65e0c9e1000000040c6b7c81000000099569bb0100000001010175010000001c36af43610000001683ba38a10000001683ba38a100000011a8eba6e10000000582d036810000000b0bce750100000001bc33d201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,2],⟨[0],[1]⟩⟩,[(55854,.vote 0 1),(7082,.vote 3 4),(7538,.vote 4 5),(6947,.nested 0 1),(3860,.nested 3 4),(6947,.nested 4 5),(11772,.late 1 6)],0x100000006f4a5a4610000000a9db1b68100000007df44d04100000005ee6171c1000000067863a501000000033c31d28100000002b238c701000000011416b601000000064d56de810000000418f55341000000033c1f83010000000114046681000000011416b601000000000000000,0x2100,5⟩,
  ⟨⟨[0,0,1,7,7,3],⟨[0],[1]⟩⟩,[(56328,.vote 0 1),(14294,.vote 3 4),(17623,.vote 4 5),(1460,.nested 3 4),(2628,.nested 4 5),(7667,.late 1 6)],0x1000000063d26d98100000005d0b2c2e1000000057dfe15010000000558660f01000000049a48a00100000002a9185a0100000001eaf398010000000120557a01000000018cd2ea01000000013948320100000000686d660100000000686d6601000000000000000,0x88620802,6⟩,
  ⟨⟨[0,0,1,7,7,5],⟨[0],[1]⟩⟩,[(35680,.vote 0 1),(39814,.vote 1 2),(8454,.vote 3 4),(8879,.vote 4 5),(866,.nested 3 4),(1558,.nested 4 5),(4749,.late 1 6)],0x10000000463c0aa010000000392e25b210000000354033c01000000036a4ccd0100000002dd7aff0100000001ab109d010000000131aa1f4100000000b6972a0100000000eb3bba0100000000b9b58101000000003de24901000000003df0ef01000000000000000,0x2312c000,6⟩,
  ⟨⟨[0,0,1,7,7,7,1],⟨[0],[]⟩⟩,[(16429,.height 6),(17740,.vote 3 4),(17526,.vote 4 5),(24975,.vote 5 6),(4452,.nested 3 4),(8014,.nested 4 5),(10864,.nested 5 6)],0x1000000105ede8c810000000fc37564810000000e3b2061810000000e3b2061810000000c708c24010000000776bbf30100000006383b158100000003bb5a500100000006383b1581000000031c1d8ac1000000031c146301000000013e6e8e010000000a26b5c68100000008a22ee28100000008a22ee2810000000776d1ec0100000003bb704901000000031c26b281000000013e7d340100000003bb5a5001000000013e75e101000000013e6e8e01000000000000000,0x2450000,5⟩,
  ⟨⟨[0,0,1,7,7,7,2],⟨[0],[1]⟩⟩,[(17906,.vote 3 4),(14885,.vote 4 5),(16605,.vote 5 6),(5667,.nested 3 4),(10200,.nested 4 5),(13827,.nested 5 6),(20910,.late 1 7)],0x100000013dea342a10000001394782b01000000121cbed6010000001156f2d9810000000fd518c601000000097fd7450100000007ea91e14100000004bfeba28100000007ea8425a100000003f53b350100000003f548f0a100000001954ae2010000000baa01c1010000000afceddd01000000097fed3e0100000004bff69f0100000003f556ac41000000019555de8100000004bfeba28100000001954ae201000000019555de81000000000000000,0x280000,5⟩,
  ⟨⟨[0,0,1,7,7,7,3],⟨[0],[1]⟩⟩,[(17903,.vote 3 4),(12769,.vote 4 5),(8653,.vote 5 6),(6794,.nested 3 4),(12230,.nested 4 5),(16578,.nested 5 6),(25071,.late 1 7)],0x100000017a0a9c381000000161c2d47610000001546d6de8100000014ca516d8100000012fbad26010000000b63cfc101000000097dcb968100000005b1e43701000000097de70dc100000004bef81ac100000004bee5cb4100000001e5f92e010000000d2c9691810000000b63c86e0100000005b1e4370100000004bedca38100000001e5f1db0100000005b1f2dd0100000001e600810100000001e5f1db01000000000000000,0x1c0,5⟩,
  ⟨⟨[0,0,1,7,7,7,5],⟨[0],[1]⟩⟩,[(18261,.vote 3 4),(13419,.vote 4 5),(9150,.vote 5 6),(6626,.nested 3 4),(11927,.nested 4 5),(16168,.nested 5 6),(24450,.late 1 7)],0x1000000173bcd5441000000158a26e681000000144675ef4100000014fd16dd41000000128348d6010000000b1b8e708100000009419b4341000000058dc1ba010000000941a46b0100000004a0cda1a100000004a0c90dc100000001d9e65c010000000cd9324d410000000b1baf6601000000058ddb5c8100000004a0db5d4100000001d9f50201000000058dd0600100000001d9f1588100000001d9edaf01000000000000000,0x70,4⟩,
  ⟨⟨[0,0,1,7,7,7,7],⟨[0],[1]⟩⟩,[(18763,.vote 3 4),(14439,.vote 4 5),(10114,.vote 5 6),(6348,.nested 3 4),(11426,.nested 4 5),(15488,.nested 5 6),(23423,.late 1 7)],0x1000000160a94bb8100000014a289dae1000000136c718e81000000136c718e8100000011bc36ec010000000aa41f7d0100000008de267281000000055213680100000008de267281000000046f133941000000046f1c610100000001c60b5a010000000aa40984010000000551fd6f01000000046f0a118100000001c5fcb401000000055213680100000001c604070100000001c60b5a01000000000000000,0x1a0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,7,7,7,15],⟨[0],[1]⟩⟩,[(27111,.vote 3 4),(34996,.vote 4 5),(20240,.vote 5 6),(2184,.nested 4 5),(4578,.both 5 6),(10890,.late 1 7)],0x10000000b417cfbe10000000a9a1832210000000a09ec3de10000000a09ec3de100000008eb9aff810000000649fa8441000000042cce20e100000003951915c100000003adeb77a1000000029ecd2711000000022763e1a1000000017c6de34100000001d4b0da81000000009c3d4f41000000009c363c01000000000000000,0x8c0000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,7,23],⟨[0],[1]⟩⟩,[(39948,.vote 3 4),(11540,.nested 3 4),(5770,.successor 4),(6301,.late 1 6),(28318,.late 1 7),(8124,.slope 5 6)],0x10000001880d99c01000000166cb5d0e100000014a2647b0100000014a2647b0100000011bb8e7701000000085b631b010000000b94ce7a81000000052202b8010000000b48c65e0100000004d6059801000000080f70f7810000000339591001000000080f834701000000033967b601000000033967b601000000000000000,0xc200000,5⟩,
  ⟨⟨[0,0,1,7,7,7,31],⟨[0],[1]⟩⟩,[(71874,.vote 3 4),(8612,.vote 5 6),(40,.wait 5 6 5),(19474,.late 1 7)],0x10000001165668481000000103a0f2fc10000000f383eae810000000f383eae810000000d0b32538100000008f0dab30100000008f0dab30100000006e2be8c810000000adc0e56010000000684089a010000000684089a01000000045805bc01000000000280e601000000000000000,0x8000000000,6⟩,
  ⟨⟨[0,0,1,7,7,7,39],⟨[0],[1]⟩⟩,[(12412,.nested 3 5),(20154,.nested 4 5),(16283,.successor 5),(9677,.late 1 4),(41475,.late 1 7)],0x100000027ac6c8e41000000249a26704100000021f4f41e4100000021f4f41e410000001ef8460fc100000012c5091c8100000012c4fe200100000008723f28010000001956c874810000000e13c7bfc10000000e13be980100000005a17f70010000000e13c7bfc100000005a186c30100000005a17f7001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,47],⟨[0],[1]⟩⟩,[(5124,.vote 4 5),(29193,.nested 4 5),(14596,.successor 5),(51087,.late 1 7)],0x10000002998d5af4100000026878f58a100000023e339524100000023e339524100000020a0033c010000001c55421b41000000104ffdf4810000000c3bfd8d010000001b30209a41000000146418e8e10000000c3c0c3301000000082808220100000008280bcb81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,55],⟨[0],[1]⟩⟩,[(23675,.nested 3 4),(7686,.gap 3 5),(11837,.successor 4),(3843,.successor 5),(52959,.late 1 7)],0x10000002ac0cb10c10000002792be4c2100000024d59fc3c100000024d59fc3c10000002154666f0100000010aa2be4810000001bc67826c10000000c7faea7010000001bc6670fc10000000c7fa0010100000014d4db7ca100000008551f1a0100000008552a1681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,7,63],⟨[0],[1]⟩⟩,[(2906,.vote 3 4),(28886,.gap 3 5),(14443,.successor 5),(53765,.late 1 7)],0x10000002a8c509e010000002751e03121000000248a15ff01000000248a15ff01000000202513110100000011940bb80100000019a6222d010000000d2f08ca010000001a22d872010000000d2f08ca0100000013a3e78e0100000008ca05dc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,1,1],⟨[0],[]⟩⟩,[(29756,.height 7),(2114,.vote 6 7),(5008,.wait 4 5 4),(33588,.nested 5 6),(29534,.nested 6 7)],0x10000001c22a0ffc1000000189ba954c1000000170bd1b641000000170bd1b641000000120272fac10000000cde3323410000000e6e82ad8100000009e6fb14010000000295b3744100000000d7ebe10100000019037c0101000000144beeb401000000144beeb4010000000fa1d1f5010000000adcd41a010000000c8584cb01000000085d3f2e010000000152d86401000000000cb3f4010000001be31d3bc100000016d2a7ec4100000016d2a7ec4100000011cfa32ac10000000cb1bd4d410000000e420cd78100000009c0df38010000000275f1924100000000be83f90100000018ca52370100000014191ee40100000014191ee4010000000f755c1f010000000ab6b83e010000000c65c2e9010000000843d746010000000139707c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,1,2],⟨[0],[]⟩⟩,[(19992,.height 7),(33798,.vote 5 6),(16054,.vote 6 7),(5739,.wait 4 5 4),(9613,.nested 5 6),(14803,.both 6 7)],0x100000013a071994100000013267e3101000000112f4656c100000010f10489e10000000e7faf96c10000000bed28e2b10000000a85f7bb81000000086b2be9e10000000703f6795100000004359446a10000000b4d290a7100000009727f071100000009753bdfd100000007b7848521000000065054067100000004ad454e110000000381f38ef10000000381f4cea100000001672c8ae10000000c229f7aa10000000adefde5d100000008e2fd6b4100000007040cfca1000000059cdbd5710000000435a649410000000382071e2100000001673b30e100000005f5aebac100000004ad4bd8a10000000381f90271000000021ac7db4100000001672fe781000000016730e741000000000000000,0x2039a0000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,1,3],⟨[0],[]⟩⟩,[(19883,.height 7),(34222,.vote 5 6),(15904,.vote 6 7),(5708,.wait 4 5 4),(9561,.nested 5 6),(14722,.both 6 7)],0x100000013850abe7100000012cdd55f810000001117473c8100000010d95ca5410000000e6b6ff4010000000bdc80a4210000000a773fd8c1000000085f65bdc100000006fa2e2bf1000000042fb187c10000000b3d82c961000000096568e621000000096822e7f100000007acd3cd51000000064795dca100000004a6ca2ba1000000037d174af1000000037d1a3ad100000001653b2d410000000acfbcf0e100000008d6833f0100000006fa3185c10000000594f0ba61000000042fb43601000000037d1a3ad100000001653b2d4100000005ed6dd28100000004a6d1b741000000037d1d94a10000000217dcc94100000001653ddb810000000165403501000000000000000,0x1039a0000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,1,5],⟨[0],[]⟩⟩,[(19671,.height 7),(35395,.vote 5 6),(15263,.vote 6 7),(5647,.wait 4 5 4),(9459,.nested 5 6),(14565,.both 6 7)],0x1000000134fc40771000000127be2315100000010ab6035a100000010e8a1c3c10000000e44151c810000000bbc2114310000000a5ab2778100000008488e1f2100000006e72155c10000000424456e610000000b1ed46de1000000094e763601000000094bc35d710000000797e159f10000000636709351000000049a1a3b710000000373934441000000037392247100000001616c7a210000000ab2399e3100000008be63340100000006e72568c10000000585b6cc11000000042448b0c1000000037392247100000001616c7a2100000005dd3df2c1000000049a1dc5a100000003739637710000000212279ac100000001616fbc8100000001616ed641000000000000000,0x1039a0000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,7,7,15,1,7],⟨[0],[]⟩⟩,[(19211,.height 7),(35573,.vote 5 6),(16238,.vote 6 7),(5515,.wait 4 5 4),(9238,.nested 5 6),(14225,.both 6 7)],0x100000012cd2e24f1000000120d34165100000010478f8ca100000010478f8ca10000000deea791c10000000b75d96f910000000a1cae45410000000816eeff2100000006bdc366a1000000040b7072e10000000aefc303a10000000916bc0b210000000916bc0b21000000076a6bb011000000061138c1d1000000047e8683f1000000035ee31fc1000000035edf971100000001592099a1000000088a252b4100000006bde755e10000000564bc2b91000000040b8d3241000000035ef1e69100000001592f3fa1000000047e976c61000000035ef136d10000000205c60c8100000001592eb30100000001592bdf41000000000000000,0x20e680000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,1,15],⟨[0],[]⟩⟩,[(17108,.height 7),(41254,.vote 5 6),(15880,.vote 6 7),(5060,.both 4 5),(8096,.nested 5 6),(12602,.both 6 7)],0x100000010a65838e10000000ffd87b6a10000000e68793bc10000000e68793bc10000000c353e31e10000000a520e11c100000008d0f51a810000000748fea5c10000000612277b9100000003a481cac10000000a08c926910000000866552091000000086655209100000006ce850dd10000000576b3e0e100000003f59c2591000000030910a7f1000000030910a7f10000000136d5ee410000000612214fe100000003a47cdb01000000030910a7f10000000136d5ee4100000003090a7c410000000136d0fe810000000136d0fe81000000000000000,0x23ce8000000000000000,7⟩,
  ⟨⟨[0,0,1,7,7,15,1,23],⟨[0],[]⟩⟩,[(2235,.height 6),(12920,.height 7),(7314,.vote 4 5),(46628,.vote 5 6),(17596,.vote 6 7),(526,.wait 4 5 4),(4959,.nested 5 6),(7822,.both 6 7)],0x10000000fce3c4b210000000f666641e10000000de8babd810000000de8babd810000000c04a28e210000000a6b4d1a510000000982899b41000000079ba1c64100000004702c272100000003cdd21c410000000839b85fa100000006f684816100000006f684816100000005b4ba0161000000050b4ac681000000043a016a61000000032b815e1100000001e6ef3be100000001449b5ec1000000051269cfa100000003cdcfaa0100000001449b5ec100000001e6e562c1000000014498ec81000000000000000,0x1ee9c00000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,7,7,15,1,31],⟨[0],[]⟩⟩,[(13,.height 6),(14237,.height 7),(6966,.vote 4 5),(46341,.vote 5 6),(17454,.vote 6 7),(652,.both 4 5),(4816,.nested 5 6),(9520,.both 6 7)],0x10000000f0a2df2810000000e9d3f6c810000000d3c0491810000000d3c0491810000000b6f3a2e4100000009f205dc4100000008e9c14fc10000000743a33781000000043cd69d0100000003a1d774010000000824f95f8100000006f1c93c8100000006f1c93c8100000005bff8174100000004d066b5010000000411f473a10000000306cf996100000001d0eeaf810000000135f27c0100000003a1cbc3810000000135f27c010000000135e6cb81000000000000000,0x1ed380000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,7,7,15,1,47],⟨[0],[]⟩⟩,[(12352,.height 7),(9969,.vote 4 5),(45125,.vote 5 6),(15837,.vote 6 7),(165,.successor 3),(4480,.both 4 5),(3931,.nested 5 6),(8141,.both 6 7)],0x10000000cbbb176110000000c61389e710000000b2d104a410000000b2d104a4100000009ac93557100000008995658a10000000673088fd1000000055fd61f01000000055fe476b100000003398655610000000648c96a510000000543b9c0110000000543b9c011000000044cce4cd100000003c322d1910000000226668a51000000019cc59b1100000002affa9f61000000011331a92100000002afe84fe100000001132303210000000113307001000000000000000,0x1e72e0800000000000000000000000,7⟩,
  ⟨⟨[0,0,1,7,7,15,1,63],⟨[0],[]⟩⟩,[(5944,.height 6),(5944,.height 7),(6326,.vote 4 5),(58645,.vote 5 6),(23140,.vote 6 7)],0x10000000caa0dd2010000000caa0dd2010000000b55ef82010000000b55ef82010000000a01d13201000000090831630100000007f8b5e00100000006a497900100000004a66a180100000003fc5af001000000055079400100000004a66a180100000004a66a180100000003fc5af00100000003524bc80100000002a83ca00100000001fe2d780100000001fe2d780100000001541e500100000001541e5001000000000000000,0x769c0000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,1,65],⟨[0],[]⟩⟩,[(29048,.height 7),(6377,.nested 4 6),(43043,.nested 5 6),(21533,.successor 6)],0x1000000264f0eb0810000001ebbf870810000001f4671a8810000001f4671a881000000183dd4a0810000001135379881000000138719e5c10000000d628c0b810000000323fd888100000001197057010000002b0bad4ae1000000234d462ce1000000234d462ce10000001b8edf0ee100000013d077f0e1000000163d0ad2c10000000f62b2e2810000000453a9b4e100000001ae030201000000244d1a6c810000001d65b4cf810000001d65b4cf81000000167e4f32810000000f96e99581000000120a034dc10000000c06acde8100000001c81e5b81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,1,67],⟨[0],[]⟩⟩,[(32403,.height 7),(8986,.nested 4 6),(40438,.nested 5 6),(18173,.successor 6)],0x100000027c82ee10100000020f54cbb0100000020bfaf250100000020bfaf250100000019b72f690100000012aeafad01000000132e71f9810000000d674f8701000000049db0350100000001d90aa201000000319689a2c10000002917dfc4c10000002917dfc4c1000000209935e6c1000000181a8c08c100000018e625018100000011a8d86d01000000071d384cc1000000032e3f44010000001e20e3830100000017395947010000001051cf0b0100000010f286d7810000000b4c59e5010000000282ba9301000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,7,7,15,1,69],⟨[0],[]⟩⟩,[(32395,.height 7),(8986,.nested 4 6),(40438,.nested 5 6),(18180,.successor 6)],0x100000027c77f190100000020f436690100000020bf06b00100000020bf06b00100000019b68e470100000012ae15de01000000132ddf7d810000000d66c45e01000000049d250c0100000001d88e1f01000000319351a941000000291515a841000000291515a8410000002096d9a74100000018189da64100000018e3ffb08100000011a720f901000000071c25a441000000032d638a010000001e20e3830100000017395947010000001051cf0b0100000010f286d7810000000b4c59e5010000000282ba9301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,1,71],⟨[0],[]⟩⟩,[(32238,.height 7),(8987,.nested 4 6),(40440,.nested 5 6),(18335,.successor 6)],0x100000027bde3fdc100000020e1b1cf4100000020b574bc8100000020b574bc8100000019ad057b4100000012a4963a0100000013247229010000000d5d6959010000000493b7b78100000001cf57b9010000003150ff34e100000028db94e4a100000028db94e4a100000020662a946100000017f0c0442100000018b794d701000000118390f8010000000705eba3a1000000031b893a010000001739bdfc41000000105218490100000010f2bdc6010000000b4c7e84010000000282cce281000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,1,79],⟨[0],[]⟩⟩,[(31153,.height 7),(8718,.nested 4 6),(40722,.nested 5 6),(19406,.successor 6)],0x1000000276856bf01000000204eac7b010000002060363a010000002060363a01000000195815b501000000124ff53001000000130127bc810000000d30cee401000000043fb4260100000001901d33010000002f6ca4c2c100000027347271c100000027347271c10000001efc4020c100000016c40dcfc100000017a16b1f8100000010a1007b010000000653a92dc100000002a02b3201000000103fc8c9010000000b60aa1701000000026f8f5901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,1,87],⟨[0],[]⟩⟩,[(30625,.height 7),(11354,.nested 4 6),(38106,.nested 5 6),(19915,.successor 6)],0x10000002800bedc0100000020c9ab4c0100000020f904e10100000020f904e10100000019f14ae60100000012e990eb0100000011c53db6810000000c5390b50100000004da1cf501000000017036b2010000002f4b902201000000273051ed01000000273051ed010000001f1513b80100000016f9d5830100000015f46876810000000f6f373b0100000006c35919010000000264d4c4010000000ff8548c810000000aa58db301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,1,95],⟨[0],[]⟩⟩,[(33884,.height 7),(10380,.nested 4 6),(39085,.nested 5 6),(16652,.successor 6)],0x10000002874408fc100000021f7d08a41000000216c9ab901000000216c9ab9010000001a64f4e241000000135d4f0b8100000012e795b7410000000d53279d81000000054e035e01000000022a4b6a0100000034db8efac10000002c058a71010000002c058a7101000000232f85e7410000001a59815d8100000019d9cccca10000001276ffffe100000008ad784a0100000003da05e0010000000aeb93b981000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,1,111],⟨[0],[]⟩⟩,[(27659,.height 7),(7462,.nested 4 6),(42015,.nested 5 6),(22864,.successor 6)],0x1000000263b6c71c10000001e5b5c62410000001f340fd9010000001f340fd901000000182cb34041000000112556a78100000012ba89bbc10000000cbe09c98100000003169d760100000000c509e50100000028e6e10b41000000217441f381000000217441f3810000001a01a2dbc1000000128f03c40100000013c076f4c10000000d58b4838100000003f21eb2c100000001125f42010000000215b94d01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,1,127],⟨[0],[]⟩⟩,[(28682,.height 7),(10023,.nested 4 6),(39461,.nested 5 6),(21835,.successor 6)],0x1000000272b368d810000001f85ee19810000002023f915810000002023f91581000000191cbb9d8100000012157e258100000011e15f40410000000c40951681000000040703358100000000ff00c3010000002b7c7bc58100000023cee74b8100000023cee74b810000001c2152d1810000001457ca948100000013994870410000000d5227448100000005189563810000000187c9da01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,2],⟨[0],[1]⟩⟩,[(36406,.vote 0 1),(21789,.vote 5 6),(9836,.nested 0 1),(5872,.wait 4 5 4),(9836,.nested 5 6),(16260,.late 1 7)],0x100000009c7c4fe810000000efcc3a7810000000b1f9f1e0100000008601894010000000917d33301000000072dc3698100000005be404701000000044eb20a010000000396dfd101000000016f959001000000093e6d6781000000061913a60100000004c91283010000000396cd818100000002274a5f01000000016f86ea01000000016f83e401000000000000000,0x80000,4⟩,
  ⟨⟨[0,0,1,7,7,15,3],⟨[0],[1]⟩⟩,[(39510,.vote 0 1),(23946,.vote 5 6),(8599,.nested 0 1),(5133,.wait 4 5 4),(8599,.nested 5 6),(14214,.late 1 7)],0x1000000088ca4e9e10000000c9f01654100000009b948b84100000007523c53c100000007f2e3776100000006467b029100000005053c62c100000003c3ebea81000000032331d5f100000001414afa010000000554c24d41000000042f02896100000003233f919100000001e200f1c1000000014155f6810000000141434ac1000000000000000,0x200000,4⟩,
  ⟨⟨[0,0,1,7,7,15,5],⟨[0],[1]⟩⟩,[(28133,.vote 0 1),(42623,.vote 1 2),(11275,.vote 5 6),(123,.successor 3),(3347,.both 4 5),(5453,.nested 5 6),(9046,.late 1 7)],0x100000007ece03321000000065f04c6e100000005e7426f21000000063543eaa1000000051602f6510000000403e99c9100000003364ee5b10000000268bc96610000000201fbac1100000000cd97d6010000000365b07da100000002ad3b74510000000201ee05910000000134534eb100000000cd8cea6100000000cd97e6e1000000000000000,0x80080000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,1],⟨[0],[]⟩⟩,[(21348,.height 7),(24768,.vote 5 6),(22335,.vote 6 7),(6452,.wait 4 5 4),(10807,.nested 5 6),(14291,.nested 6 7)],0x1000000157ff6200100000014b386eb8100000012b6f919c100000012b6f919c1000000104c98e2410000000d684d15a10000000bd47a87010000000976c9278100000007e305286100000004bb66688100000008ace5c2c100000007191df4410000000541fd5d4100000003f17e7b2100000003f186ad410000000193ce06010000000d9cf002010000000b9dd9fec10000000b9dd9fec100000009fd60ca4100000007e2fc00a1000000064f29720100000004bb5f158100000003f18219610000000193ca5c81000000054201b4c100000003f1821961000000025daf8ac10000000193ca5c810000000193d0eb01000000000000000,0x19400000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,2],⟨[0],[1]⟩⟩,[(7447,.vote 5 6),(19863,.vote 5 7),(8866,.wait 4 5 4),(14850,.nested 5 6),(19638,.nested 6 7),(29335,.late 1 8)],0x10000001b169b7c010000001ab2d82ba100000018a204e7c100000017891866c1000000155048e781000000115705b9610000000f2c1a71c10000000bebcd98c100000009c0ff63c1000000056b33e6c10000000dba2874c10000000ad657e32100000008ab6c9b810000000680925f01000000056b364be1000000022adde60100000010f1efcbe10000000ff68b7b010000000dba3e6dc10000000ad66a32a100000008ab7eeb010000000680a10501000000056b3f73a1000000022ae5390100000007398ec2c1000000056b2d2421000000034041dc81000000022ad69301000000022ae72381000000000000000,0x200,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,7,7,15,7,3],⟨[0],[1]⟩⟩,[(4473,.vote 6 7),(6551,.wait 4 5 4),(31035,.nested 5 6),(27993,.nested 6 7),(29949,.late 1 8)],0x100000018c33599d1000000175af6e3510000001696b1a4f1000000150640377100000013652f4c910000000e548e29710000000e8d1844810000000a4978b38100000004334be33100000001c239918100000010582deb610000000bb8bd39010000000be739b8c10000000814ca98810000000279dbd441000000006fec5801000000149f0a18f100000011a57dec910000000cccd2f5710000000d055d108100000008f9b3ab81000000031b7d073100000000e260e1810000000ed072b7610000000a68f831010000000acf6adcc10000000734f1e881000000019a032441000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,5],⟨[0],[1]⟩⟩,[(4244,.vote 6 7),(6568,.wait 4 5 4),(31117,.nested 5 6),(28090,.nested 6 7),(29981,.late 1 8)],0x100000018c59ff401000000169451cc61000000150767634100000016993c0a410000001366bf88810000000e53e095410000000e8d07c9c10000000a47b29981000000042e22aec100000001bd08390100000010552904410000000bb499fb810000000be544034100000008123ebd8100000002737bea01000000006c34320100000014b251294100000011b5eec0810000000cd929e6410000000d12511ac10000000903160381000000031fa031c100000000e49fd5010000000eda7255410000000a6ffd65810000000ad6c186410000000739d65981000000019b138601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,7],⟨[0],[1]⟩⟩,[(4315,.vote 6 7),(6575,.wait 4 5 4),(31148,.nested 5 6),(28082,.nested 6 7),(29880,.late 1 8)],0x10000001843659bd100000016781a0ed100000014ec85f3d100000014ec85f3d1000000134ef0c4710000000e3ec6a3d10000000e7743e3810000000a34db9a01000000041e72629100000001b00b070100000010465af9a10000000ba75478810000000bdaafe20100000008096b380100000002694776410000000066e1e40100000011b36934710000000cd6b005d10000000d0f2d4581000000090035ee01000000031d3da89100000000e2473f010000000ede445ba10000000a72aecc810000000ad97b2801000000073ba77001000000019b83ae41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,15],⟨[0],[1]⟩⟩,[(27503,.vote 5 6),(12763,.vote 6 7),(8286,.both 4 5),(13257,.nested 5 6),(8377,.both 6 7),(13159,.late 1 7),(16656,.late 1 8)],0x10000001a61a27441000000189756aea1000000170c9edf41000000170c9edf41000000143977c6b100000010e6253e010000000ea313f2c10000000bedbb276100000009f0d1af4100000005f6e0c9e10000000b5f46ad9100000008f24e647100000006af3bf52100000004f85df61100000004f86bb1b100000001fcf598a100000009f0c9a7d100000005f6da5d8100000004f86bb1b100000001fcf598a100000004f863aa4100000001fcef2c4100000001fcfa28c1000000000000000,0xa000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,23],⟨[0],[1]⟩⟩,[(37739,.vote 5 6),(9130,.vote 6 7),(543,.successor 4),(8765,.nested 5 6),(14774,.both 6 7),(3862,.late 1 7),(25187,.late 1 8)],0x100000019a84e69e100000017e9c8e5810000001669352ee10000001669352ee10000001397677c810000000feb02b8e1000000125dee77c10000000eb18a844100000008923931a10000000758c29d410000000a9c9fcc610000000829b558c10000000829b53661000000061f473f9100000003ac5b9be10000000272e6a7c100000009cbc72ca10000000758d68d010000000272f54dc100000003ac61ea410000000272ebf181000000000000000,0x2b00000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,31],⟨[0],[1]⟩⟩,[(103,.vote 4 5),(38250,.vote 5 6),(9429,.vote 6 7),(624,.successor 4),(8106,.nested 5 6),(16990,.both 6 7),(26498,.late 1 8)],0x100000017a3bec3e1000000160c6f952100000014ada19de100000014ada19de100000012271389c10000000ec16751e100000010b50888410000000d96cb2ac100000007ed37b32100000006cb67864100000009ea82aca1000000078f8b6a0100000007a5d2dcd100000005a97c15b10000000365a88e610000000243cd2cc100000006cb63a4810000000243cd2cc10000000243c94b01000000000000000,0x4600000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,47],⟨[0],[1]⟩⟩,[(11742,.vote 4 5),(32781,.vote 5 6),(9162,.vote 6 7),(7286,.wait 4 5 4),(5829,.nested 5 6),(12615,.wait 6 7 6),(20585,.late 1 8)],0x100000014431146010000001306a617a100000011f6203b0100000011f6203b01000000100848a0210000000e403ff8410000000ab033a9e100000008e82b020100000008e824aef1000000055819b241000000072030f241000000063c29178100000003901d964100000002ac15bb810000000474139f2100000001c80c0c0100000004740690f100000001c8019a4100000001c803a681000000000000000,0x104000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,7,63],⟨[0],[1]⟩⟩,[(2947,.vote 4 5),(53290,.vote 5 6),(18835,.vote 6 7),(8057,.wait 6 7 6),(16870,.late 1 8)],0x1000000117a70718100000010772001410000000f97c8df810000000f97c8df810000000dcac08e610000000bd279bb810000000bd1aacc6100000009d963f98100000006e4faaac100000005e8d653c10000000541062c01000000046f0a118100000003f0915c0100000002f46d050100000002f46d050100000001f848ae0100000001f844f7c1000000000000000,0x440000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,7,71],⟨[0],[1]⟩⟩,[(10781,.gap 4 6),(38811,.nested 5 6),(15504,.successor 6),(34903,.late 1 8)],0x10000001e146dd0810000001bfbec76e10000001a2dd89b810000001a2dd89b8100000019186f26c10000001260ae318100000012e390a9c10000000d60421b8100000004f12c47010000000259a4ff01000000219d01784100000018ffbb9aa10000001a62530e4100000012f97f97a1000000086ea44e010000000456050a01000000164a33f6c10000000fa9c43e810000001043f7f3c10000000ad7faa2810000000268e4ce01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,79],⟨[0],[1]⟩⟩,[(10578,.gap 4 6),(39026,.nested 5 6),(16757,.successor 6),(33639,.late 1 8)],0x10000001d542014010000001b4f0ca4610000001991b4af010000001991b4af0100000018c5d7f681000000120cdde50100000012af5478810000000d24fdfd01000000049ae9c201000000021051060100000020c73395410000001841e2d5c100000019af5e11410000001258b0e7c100000007ac179e0100000003c5feec010000000fa1e9bf010000000ae75b6701000000025d472c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,87],⟨[0],[1]⟩⟩,[(15081,.nested 5 6),(7540,.successor 6),(25494,.late 1 6),(51885,.late 1 8)],0x1000000419724b7010000003cf1b9d0e100000038f14ffe0100000038f14ffe01000000318f1203c100000027a5a68c010000002af3889141000000210a179b4100000013d2cf9c810000000ede1acb010000002af39c1941000000210a28b241000000210a29eac100000018c79efae10000000ede29710100000009e970f6010000000ede2eef4100000009e9749f81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,95],⟨[0],[1]⟩⟩,[(14305,.nested 5 6),(7152,.successor 6),(26755,.late 1 6),(51788,.late 1 8)],0x1000000423da7ab010000003d86585c610000003976858e010000003976858e0100000031e2537dc100000027e84154010000002be5f4dec1000000214198974100000013f41d00810000000ef714d6010000002be60960c10000002141a9ae4100000022eb5934a100000018f13fb7e10000000ef7237c0100000009fa17a80100000009fa1b5181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,7,111],⟨[0],[1]⟩⟩,[(12136,.gap 4 6),(37521,.nested 5 6),(20589,.successor 6),(29754,.late 1 8)],0x10000001b5e5844810000001994fc88c1000000180b137681000000180b13768100000018113c0041000000116489da810000001121e994410000000bd06e2681000000040b258f01000000012d774b010000001bf540c661000000140e158fc100000013d26ae7410000000d8e596c8100000005f390f581000000020c6cee0100000002b66d7001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,7,7,15,7,127],⟨[0],[1]⟩⟩,[(3586,.nested 0 1),(16882,.nested 5 6),(79532,.late 1 8)],0x1000000493fef9b01000000467a67c481000000415cff7601000000408fce2a0100000038f2518f810000002ddb646c810000002f6de3f98100000024bb96b9c10000001ed638690100000016e44a60010000003516e25b8100000029731560c10000002aa0f50a810000001f61c7f3010000001aaa494c0100000011c6db8801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,1],⟨[0],[]⟩⟩,[(13678,.height 7),(16392,.vote 4 5),(18792,.vote 5 6),(31005,.vote 6 7),(4249,.both 4 5),(6798,.nested 5 6),(9087,.nested 6 7)],0x10000000e627271610000000de074dae10000000c9a1efc210000000c9a1efc210000000adabae4310000000a38a4a9610000000738353f1100000006230144a1000000051d35316100000003125dd081000000051b0d2f51000000028e967d81000000028e9fa5410000000106b2fa0100000008bd9a12610000000778a01a210000000778a01a21000000063c957f31000000061dd8c16100000003a0c2d411000000030ee856a1000000028c75c0610000000104f7dc81000000030ef12be10000000104f89da10000000104fff0a1000000000000000,0x610000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,2],⟨[0],[1]⟩⟩,[(6737,.vote 5 6),(25321,.vote 6 7),(8545,.both 4 5),(13672,.nested 5 6),(18276,.nested 6 7),(27449,.late 1 8)],0x10000001924c5bb6100000018c5a5328100000016d787c8e100000015d21712e1000000135574fab10000001081c14c610000000d8d59b5310000000b618a88010000000a406ba3810000000626a65a010000000939fc0de100000005203658810000000520365881000000020ce21e010000000f517929010000000e69ccce610000000bee2b0f310000000a406cb111000000074c054fd10000000626a731a10000000520365881000000020ce21e010000000520376611000000020ce2f5a1000000020ce2f5a1000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,3],⟨[0],[1]⟩⟩,[(5115,.vote 5 6),(14774,.vote 6 7),(11004,.gap 4 6),(8803,.nested 5 6),(24649,.nested 6 7),(35654,.late 1 8)],0x10000001efd0916110000001d312357310000001c096be4310000001aa8d08eb1000000175d0c8771000000134e168f81000000105a819b010000000d27ecb8810000000c4c6e3ae10000000761172d810000000b1181cec10000000626303fa1000000062634d3810000000275b60e01000000123293ac310000000ec10f56710000000becf4658100000008f95f71010000000701a5958100000006262717e10000000275ab118100000006261df0210000000275a3be810000000275a76801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,5],⟨[0],[1]⟩⟩,[(14556,.vote 5 6),(14372,.vote 6 7),(5547,.both 4 5),(12673,.nested 5 6),(18701,.nested 6 7),(4748,.late 1 5),(29403,.late 1 8)],0x10000001f1cffb8c10000001ccd2c42410000001b090d0ce10000001c1492286100000017c968539100000014556641d100000011245b77710000000e5a616c610000000bf601adb1000000072d310b810000000ac3bc94e100000005faee1cb100000005fafbd85100000002645f94010000001150e40e610000000e37ea03910000000bf617bbd100000008c50cf171000000072d42b06100000005fb12bbb1000000026471e38100000005fafb031100000002645ee961000000026469e5e1000000000000000,0x10,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,7],⟨[0],[1]⟩⟩,[(14478,.vote 5 6),(14014,.vote 6 7),(6919,.both 4 5),(13394,.nested 5 6),(18980,.nested 6 7),(2903,.late 1 5),(29311,.late 1 8)],0x10000001d7812dfa10000001b88e6e56100000019de6c7da100000019de6c7da100000016db143b5100000013a0c56cb10000001074f8d9310000000ddaed60610000000b8bb0bc3100000006ed6f06010000000a643390a100000005c5efae7100000005c5d43731000000024f2502010000000d9e8033510000000b8bc3e5b1000000085ff7523100000006ed7e5a6100000005c5d43731000000024f25020100000005c5e760b1000000024f345661000000024f1e5d61000000000000000,0x10,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,15],⟨[0],[1]⟩⟩,[(18057,.vote 4 5),(23195,.vote 5 6),(19038,.vote 6 7),(4821,.both 4 5),(7713,.nested 5 6),(10310,.nested 6 7),(16867,.late 1 8)],0x1000000103fdaa2610000000f3c9600410000000e5d4909610000000e5d4909610000000c84daba710000000ccd5c5a6100000008ab70f45100000007ddd9cda1000000068e43ce61000000041679f301000000062b64e63100000003471be481000000034729a021000000017731ce0100000006f095226100000003784463a100000002e4474b6100000001281657010000000378521d61000000012817b5a1000000012822b221000000000000000,0x188000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,1],⟨[0],[]⟩⟩,[(20477,.height 8),(14645,.vote 5 6),(10888,.vote 6 7),(23325,.vote 7 8),(408,.successor 4),(5298,.nested 5 6),(11104,.both 6 7),(13854,.nested 7 8)],0x10000001811d83281000000174ba955810000001564e6bd010000001564e6bd0100000012c3a18f810000001048425d810000001148ba46010000000ecd5a06010000000a5c89cb8100000008e19f5801000000095ff49d010000000766b9060100000005ebc280810000000470d5f10100000008d10c29010000000766b2814100000003b35dd48100000003b3645941000000017af89a010000000f300496810000000d408f6e010000000d408f6e010000000b5cc68d81000000099ee3a8810000000a9f5b910100000008e1779e01000000052e23b0810000000470b58a0100000004ef0acf0100000003b34b8501000000023854ff81000000017ae4bd0100000005713afb810000000470c96701000000017aec1001000000017af14701000000000000000,0x2000000000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,2],⟨[0],[1]⟩⟩,[(7746,.vote 7 8),(21038,.nested 5 6),(24497,.both 6 7),(22567,.nested 7 8),(24151,.late 1 9)],0x10000001479c00de1000000149a0bfb6100000012b8e6f6c100000011761424410000000f648658810000000cda22ed910000000f46b6ff310000000c88d01b71000000049d674a7100000003e50d86b10000000964780a1100000009677f39410000000254b04a9100000001f0b088210000000b6ac42ff1000000094a92704100000001e23a23a10000000696078901000000005aa32001000000128d7c95a100000010d9a921010000000db29a12c10000000b558837d10000000ddc2a7f310000000b4b952b7100000003736fb4b1000000030275b6b100000008273d1a11000000085795d9410000000172187a91000000013b6a48210000000a2d893ff1000000083aa91041000000012cf3e3a100000005e0c14901000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,23,3],⟨[0],[1]⟩⟩,[(2059,.vote 7 8),(27581,.gap 5 7),(5139,.both 6 7),(31731,.nested 7 8),(33490,.late 1 9)],0x10000001ae746eae10000001955f86741000000187d8ea04100000016b7a43bc100000013dc7158010000000f46228a3100000012a0746a510000000dff57221100000005ee4b04d10000000491e2a7d10000000b7697dbb10000000a9e0672c1000000035a6b9d31000000026c3d3f610000000d9f222c5100000009cf7ce9c10000000204f87ae100000006f37fc2010000000064a69a0100000016864d9e41000000121783a3010000000db3882231000000110dda02510000000c9f10071100000004c05736d100000003964226d10000000a1650c0b1000000097012a4c1000000025ecb1c3100000001a2f00b610000000c3edb115100000008a1891bc1000000013bab46e1000000062a328e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,5],⟨[0],[1]⟩⟩,[(2387,.vote 7 8),(21740,.nested 5 6),(25314,.both 6 7),(24486,.nested 7 8),(26073,.late 1 9)],0x1000000166d82b1c100000014852a4f21000000132bfcbc81000000148a43258100000010f12b96010000000e28ce712100000010a321d9610000000da5896ae100000005552a7ce100000004676ee3610000000a7b4515210000000a561ca88100000002de993821000000024efa38410000000bc23f12e1000000099154ae8100000001ec963b4100000006c8956e01000000005acf120100000012c437cb810000000f5887c5010000000cbd9229210000000f37e591610000000c67b4abe10000000444bd46e10000000384693661000000093d7056210000000945af728100000001fb938b2100000001995c14410000000a846a53e10000000880e778810000000136f817410000000612f74a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,7],⟨[0],[1]⟩⟩,[(14265,.vote 6 7),(2767,.vote 7 8),(19454,.nested 5 6),(18334,.both 6 7),(21874,.nested 7 8),(23306,.late 1 9)],0x1000000154b99588100000013e55adec100000012b0cf1a8100000012b0cf1a8100000010b2795a010000000e2cedb361000000106f174ec10000000dc2fde9c1000000065b0a12a100000005a3fecc410000000bbd7a36e10000000a7ce50cf100000003f89bd2e100000002f4750fc100000007be35a461000000063a663741000000006bfb098100000006135681010000000051f090010000000f18c68a010000000cbc332b610000000efe5cc6c10000000c7b3ba9c1000000053c401aa100000004ae2d1c410000000a9eb03ee100000009b00ba4f1000000032bc26ae1000000025093efc100000006e456ffa100000005897fda81000000000d053cc1000000056f756101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,15],⟨[0],[1]⟩⟩,[(20162,.vote 5 6),(14895,.vote 6 7),(18198,.vote 7 8),(302,.successor 4),(6807,.nested 5 6),(8207,.both 7 8),(15316,.late 1 7),(16113,.late 1 9)],0x10000001f336c5ff10000001d50516b110000001bb03b80f10000001bb03b80f10000001835ae8bf100000014ebcbd361000000164ea6e6e10000001304c9ef210000000d503e20810000000b6947bde10000000c0b9d7121000000098266ab01000000079b90522100000005b4a571210000000bd8e211210000000982711f9100000004c13cd07100000004c1383c9100000001e6e6b2610000000c5cbdb0b10000000b692f25a100000006a816b03100000005b493a6c10000000656e95a0100000004c125ed1100000002da4f943100000001e6d80c6100000005b4a7008100000001e6e38e0100000001e6dfe481000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,23],⟨[0],[1]⟩⟩,[(14266,.vote 3 4),(10512,.vote 5 6),(5594,.vote 7 8),(5048,.nested 3 4),(2424,.nested 5 6),(11645,.both 6 7),(16693,.nested 7 8),(7047,.late 1 6),(26770,.late 1 9)],0x10000001d38679fc10000001b3097bf610000001970e484c10000001970e484c100000015cd7c93c1000000115729d15100000017078aea0100000011d4a533510000000b12d144110000000b12d251a10000000b12d29ef10000000b12d459f100000006919a02f100000006919b2a410000000f877f02110000000b430a22d100000005a185116100000005a186c30100000002409c4e010000000f878278010000000b430d051100000005a187f3b100000005a189a54100000002409e9ca10000000a17d6cfb100000006c1d2344100000002409af32100000002409c4e01000000000000000,0x12100000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,31],⟨[0],[1]⟩⟩,[(20697,.vote 5 6),(16138,.vote 6 7),(7681,.vote 7 8),(6504,.nested 5 6),(7316,.both 6 7),(13887,.both 7 8),(6781,.late 1 7),(20997,.late 1 9)],0x10000001b54efeec100000019a9f3e001000000183a33c8c1000000183a33c8c1000000151f77a2c10000001242a3170100000014f1bccec1000000120585d6c10000000b915b96810000000ae74ef5610000000ad62a54f1000000091611ce8100000006b147e2010000000573a73fa10000000b19cb9a4100000009162a49b1000000048b1b8091000000048b0e357100000001d13df8610000000ae73295a10000000573950c41000000048af6e19100000001d12b4ee10000000573b0a90100000001d13e6e8100000001d133cc01000000000000000,0x508000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,47],⟨[0],[1]⟩⟩,[(5882,.vote 4 5),(33587,.vote 5 6),(25552,.vote 6 7),(16202,.vote 7 8),(306,.both 4 5),(4465,.both 6 7),(8930,.late 1 8),(5077,.late 1 9)],0x100000010c06bc1210000000fe91d63810000000f2fad6c210000000f2fad6c210000000d9f93d1c10000000c711102d10000000b5c7eb3c100000009d5264f6100000007b8c08ef1000000069e5408e100000004da63603100000003c817ed210000000471b0ba11000000035748cba1000000054f6bb9e10000000451359d5100000002c1f8590100000001a38a36410000000122821e0100000003bff925f10000000336cdaee1000000019b6b6f110000000112448fa10000000112448fa1000000000000000,0x42440000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,23,63],⟨[0],[1]⟩⟩,[(29874,.vote 5 6),(26135,.vote 6 7),(15798,.vote 7 8),(4643,.both 6 7),(8651,.both 7 8),(14899,.late 1 9)],0x100000010ed75fc810000001008718c610000000f433273810000000f433273810000000d98eeea810000000bf86ed8f10000000d51d05e910000000b955bbda1000000089060d81100000007f5649e0100000005b6b25f5100000004ad39beb1000000052852d73100000004310b4e8100000006214bebb100000004f37752210000000350df90f1000000022a763ff10000000189e59fe10000000357b3be61000000011d400ec1000000011d33a0e1000000000000000,0x22400000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,79],⟨[0],[1]⟩⟩,[(18026,.vote 5 6),(18217,.nested 5 6),(9108,.successor 6),(22771,.late 1 8),(31879,.late 1 9)],0x100000032633718c10000002f1b2c25010000002c47aa8ac10000002c47aa8ac1000000262c1dfcc100000022c77547410000001f3768c8010000001bfe3197e1000000160e1d460100000010f72825010000001bfe5636e100000016e75f8f4100000010f7393c010000000cb96aed0100000013d97852c100000011d048dc8100000007a264b5010000000cb96f80e10000000516f7920100000010f73eba410000000cb96f80e100000007a2735b010000000516f792010000000516fb3b81000000000000000,0x20000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,95],⟨[0],[1]⟩⟩,[(17689,.vote 5 6),(18291,.nested 5 6),(9146,.successor 6),(22864,.late 1 8),(32010,.late 1 9)],0x100000032983736410000002f4cbace810000002c764208410000002c7642084100000026544cda4100000022ec1f43c10000001f584ac0010000001c1bb65b21000000167c8cc20100000011090757010000001e062b9b6100000016ff46f1c100000011e30290010000000cc6b8b00100000013ee6d504100000011e31c328100000007aa7d76010000000cc6b41c21000000051c49e0010000000cc6b41c21000000051c49e001000000051c463681000000000000000,0x20000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,111],⟨[0],[1]⟩⟩,[(55708,.vote 5 6),(15120,.late 1 8),(24488,.late 1 9),(4684,.slope 7 8)],0x100000023698d40010000002108b973010000001efc5b98010000001efc5b98010000001a8f29f001000000179bb380010000001621f8480100000012d0130a01000000114d5240010000000de1f67401000000114d5240010000000de1f674010000000ce020980100000009c1f58a010000000d4794f8010000000b10fc240100000006a3ca7c0100000006a3ca7c01000000046d31a80100000006a3ca7c01000000046d31a801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,127],⟨[0],[1]⟩⟩,[(54131,.vote 5 6),(15249,.late 1 8),(25497,.late 1 9),(5124,.slope 7 8)],0x1000000246e04f00100000021fbb30a410000001fe04452010000001fe04452010000001b5283b401000000184958a00100000016c4c31601000000135a729f8100000012e41cec010000000e3982900100000012e41cec010000000e398290010000000e81a2eb0100000009f3e24d010000000da941da010000000b62618b0100000006d4a0ed0100000006d4a0ed01000000048dc09e01000000048dc09e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,151],⟨[0],[1]⟩⟩,[(829,.successor 4),(22561,.both 6 7),(26366,.late 1 6),(2147,.late 1 7),(48097,.late 1 9)],0x10000003f49acc9810000003ab013f2c100000036b9d8638100000036b9d863810000002e41bbc48100000025c9a0db510000002b4f754a9100000022d758ab910000001a004deb7100000016e1db2c010000001a004a7fd100000016e1d60a910000000e36ffbdd10000000b44b26ca10000002a6c1c1cb100000021ce3e167100000014ce06870100000014ce0240810000000ac021e60100000014417feab10000000ebbb4088100000005e4b01fa100000005e4acb401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,159],⟨[0],[1]⟩⟩,[(801,.successor 4),(21796,.both 6 7),(26602,.late 1 6),(3204,.late 1 7),(47597,.late 1 9)],0x10000003fcb769a210000003b25ad43010000003724f219210000003724f219210000002e95584b210000002605be88610000002b9c41a561000000230ca7d7610000001a21630ac100000016f2d350010000001a2162f44100000016f2d32e410000000e3d077c410000000b43f0a9810000002cb417968100000021cbd1dac100000014bb2060a100000014bb2044810000000aa385ae010000000edd72722100000005f22dd28100000005f22dbc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,191],⟨[0],[1]⟩⟩,[(27528,.wait 6 7 6),(7416,.late 1 7),(65055,.late 1 9)],0x100000041db5341010000003d81599f6100000039c1e9cc0100000039c1e9cc0100000031a880570100000029d8f6f1010000002dfa1be601000000262a92800100000024a0c7f401000000200fbdfa01000000191263e9010000001563ff780100000013da34ec010000000fa88cf70100000032208db001000000273d6f32010000001ca92c860100000015cfb727010000000e8a7a1a010000000863431e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,223],⟨[0],[1]⟩⟩,[(6973,.nested 5 6),(3486,.successor 6),(38669,.late 1 6),(50872,.late 1 9)],0x10000004d1916b3c100000047b8b99ee100000043174cd4c100000043174cd4c1000000391582f5c10000002fa955428100000033c9cd31410000002a5d9f7e010000001a7a892d01000000152ed368810000002a5dc07381000000234e190d41000000152ee5b8010000000fe32c4a010000002cba35a981000000234e07f6410000000fe31da4010000001a7a916a610000000a9772dc010000000a9767df81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,23,255],⟨[0],[1]⟩⟩,[(4777,.nested 0 1),(15457,.gap 5 7),(79766,.late 1 9)],0x10000004e76e099c10000004c581fae8100000046e26e734100000045d116dd410000003df84ed141000000340c37c18100000036912253e10000002c929e2a01000000263d1d2f010000001f56ec68810000002b6bcc880100000023a87e88010000001e79cf2f010000001749ea0001000000329e6abc8100000027fa10a7810000001abe5ee6010000001e32d3cc0100000011d43f4401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,31,1],⟨[0],[]⟩⟩,[(22785,.height 8),(8976,.vote 5 6),(4460,.vote 6 7),(29659,.vote 7 8),(454,.successor 4),(5895,.nested 5 6),(12355,.both 6 7),(15416,.nested 7 8)],0x100000019d12c68f100000018f4a554f100000016d7068bf100000016d7068bf100000013e9dde0f10000001119e47ff10000001129fbe3410000000e9af36c610000000aee06709100000008fba1c7b10000000a6e7adf01000000083c46cbb10000000696a2057100000004f0fa5ce1000000083c23de51000000041e143911000000041e20432100000001a5a8560100000010c20e8ff10000000e9abcddf10000000e9abcddf10000000c80685df10000000a903e9ca10000000b662eb64100000009a9fa6a6100000005c3c08f5100000004dd7cf0b1000000057d81dd01000000041e21f4b100000002787d2e7100000001a5a9b0e100000004f0dac24100000001a59b0ae100000001a5a4ac81000000000000000,0xc0000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,2],⟨[0],[1]⟩⟩,[(28402,.gap 5 7),(3604,.both 6 7),(33857,.nested 7 8),(34137,.late 1 9)],0x10000001b38adc2a10000001b895bb62100000018d341eec100000016eeede54100000014106d0f010000000f552c538100000011f96b90810000000d45bef94100000005c05a4b81000000043187b1a10000000c5c7045010000000b0c46480100000003a4ff7d81000000027d71b4010000000844001d0100000000fd6c60810000000679380c0100000000100590010000001b313d1e210000001883261ec100000013c85407010000000f1516138100000011b95550810000000d0dab81410000000590499b81000000040979c9a10000000c245ccd010000000ae4386001000000037cf19581000000025d6694010000000813ef6d0100000000dd61408100000006592cec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,3],⟨[0],[1]⟩⟩,[(27896,.gap 5 7),(4099,.both 6 7),(33211,.nested 7 8),(34793,.late 1 9)],0x10000001c46f41de10000001aa6e933a100000019c7d54f4100000017ecbefec100000014f6da9c01000000102e7e863100000012f6bfccf10000000e37025491000000067b4be4d100000004db6c18510000000cd356dcb10000000b6bf7a431000000041bed683100000002e6f3b361000000093e6a91f100000001abe2c11100000006f1447801000000005a85d4010000001803382b41000000135f8062010000000ec467363100000011919a90c10000000cff200261000000056bba68d100000003f91d86510000000b968276b10000000a89a9123100000003399ed6310000000231e80b610000000833cb29c100000000fbc92ce1000000063c38d001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,5],⟨[0],[1]⟩⟩,[(27972,.gap 5 7),(4083,.both 6 7),(33198,.nested 7 8),(34748,.late 1 9)],0x10000001c313d2dc100000019a464160100000017d85d8c8100000019b344418100000014e3aaf301000000101ca7a4f100000012ed988e510000000e2f2b40b1000000066c49071100000004d01401710000000cc6568bf10000000b6749a7d10000000410c580f100000002dedc07e1000000093c6f0f7100000001a85e509100000006f1f440010000000058b1140100000017f7cedd8100000013548e19010000000eb9e354f1000000118ea5a8a10000000cfc90e501000000056235cb1100000003f2594f710000000b8feac5f10000000a898ef5d100000003330acef1000000022d79dfe100000008362d3dc100000000facd92e10000000640921801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,7],⟨[0],[1]⟩⟩,[(21797,.nested 5 6),(24502,.both 6 7),(26181,.nested 7 8),(27520,.late 1 9)],0x100000017b2c61f01000000160bc14f01000000149f6b9f01000000149f6b9f01000000124753f6c10000000f482448a100000010c641f5110000000dfa9870d1000000060c0e45e100000004cee301c10000000bef3816210000000b29674e7100000003b4f66d2100000002d6e1414100000009008e7701000000019b10ddc100000006b0478181000000004c9e420100000010ee8bcdc10000000e15ab40a10000000f93c8ed110000000cee6e89d10000000526337fe1000000040f575cc10000000ae30e2f210000000a69dba97100000002f56ac821000000023da4bd41000000081ab3b1010000000101d459c100000006170afd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,15],⟨[0],[1]⟩⟩,[(8206,.vote 5 6),(1311,.vote 6 7),(13427,.vote 7 8),(615,.successor 4),(7982,.nested 5 6),(16731,.both 6 7),(20875,.nested 7 8),(30853,.late 1 9)],0x10000001f474d59010000001d6d0cfc210000001bd4973a010000001bd4973a01000000187379800100000015f751cdd100000014947b0cb1000000124821ab510000000e45860d510000000b5f0169d10000000e1fe902010000000b26a7d7b100000008ebc0f4b100000006b0ceb0610000000b26cc11f100000005936a9cd10000000593541e41000000023af21c010000000da4549e810000000b9748ac610000000794afb95100000005cba423d1000000076f12ae0100000005934a91b1000000035863aeb1000000023aea786100000006b0e458c1000000023afcc7e1000000023aeac901000000000000000,0x80,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,23],⟨[0],[1]⟩⟩,[(19333,.vote 5 6),(9846,.vote 6 7),(7765,.vote 7 8),(2778,.nested 5 6),(11620,.both 6 7),(16369,.nested 7 8),(6224,.late 1 6),(26065,.late 1 9)],0x10000001f2ccbb7410000001d3c789be10000001b910004410000001b9100044100000017f53451410000001485b6af01000000185f05d80100000014a3904c210000000cf58327810000000c7c8c77a10000000c6f9023810000000ad608f4410000000790263301000000068063ca010000000ad617f801000000056b076821000000056b0f47c1000000022acf40010000000fb78223c10000000d00c6fe0100000006805ada81000000056b02d441000000022ac54a010000000680772001000000022ad04681000000022ad69301000000000000000,0x4100,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,31],⟨[0],[1]⟩⟩,[(19264,.vote 5 6),(10217,.vote 6 7),(7629,.vote 7 8),(7307,.nested 5 6),(10928,.both 6 7),(15406,.nested 7 8),(4709,.late 1 7),(24540,.late 1 9)],0x10000001cd8fd3dc10000001b1764b66100000019942b2ac100000019942b2ac1000000164f5917c10000001355c56801000000163650b3a100000013c1e91d610000000c35a47b810000000beb934bc10000000bb73c27c10000000a3525e7e1000000072026b981000000061fe18f010000000a35208f21000000051a929181000000051a9c7e21000000020aa6d4010000000c3f955381000000061fc30801000000051a84d5e1000000020a93e701000000061fd99e81000000020a9b3a01000000020aa32a81000000000000000,0x8200,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,31,47],⟨[0],[1]⟩⟩,[(6436,.vote 4 5),(32150,.vote 5 6),(24533,.vote 6 7),(15756,.vote 7 8),(666,.both 4 5),(3396,.both 6 7),(6328,.both 7 8),(10736,.late 1 9)],0x10000000db77cfa010000000d127630010000000c84542a010000000c84542a010000000b5291e1210000000a91723d010000000933c413a10000000830a69cc100000006aa3dfe4100000005b676028100000003e2bbf221000000030ded638100000003f21e028100000002fe597f81000000036dd94c0100000002614e4fe100000001645737c10000000116d76b0100000002da4c07c10000000271efc181000000013903770100000000d0aaa98100000000d09a6e81000000000000000,0x2225200000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,63],⟨[0],[1]⟩⟩,[(30018,.vote 5 6),(27979,.vote 6 7),(21369,.vote 7 8),(2535,.both 6 7),(4723,.both 7 8),(13377,.late 1 9)],0x10000001045d86f810000000f783928210000000ec7205c810000000ec7205c810000000d486849810000000bcf04e1310000000c6d0f81510000000b02ef4c2100000008c6eb65d100000007dc4f6a8100000006a28ca391000000057b9ea8b100000005bed1ea7100000004a1d278010000000475ffb4e1000000033a7ae3a100000002f0b5e67100000002030ca4e100000001d3297be1000000009bb92e41000000009bb71f61000000000000000,0x9000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,79],⟨[0],[1]⟩⟩,[(12942,.vote 5 6),(19346,.nested 5 6),(9673,.successor 6),(24183,.late 1 8),(33856,.late 1 9)],0x1000000367c460e8100000033002330e10000002fffc3b9810000002fffc3b981000000298341648100000024efaaa28100000022980bd3c10000001dbaa83f41000000176c4db60100000012048a8c010000001dbaa83f410000001852e3408100000012048a8c010000000d8367e90100000012eb23c001000000081ba4bf010000000d835ec1410000000567c32a0100000012047f8f810000000d835ec141000000081ba4bf010000000567c32a010000000567bbd701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,95],⟨[0],[1]⟩⟩,[(11382,.vote 5 6),(19693,.nested 5 6),(9846,.successor 6),(24616,.late 1 8),(34463,.late 1 9)],0x100000037763034c100000033ea10e12100000030dbecafc100000030dbecafc10000002a41a92ac1000000259910b9410000002336b8dc210000001e43028ee100000018359f4f0100000012572ae40100000020534f010100000018c2882f410000001341fc6a810000000dc16b27810000001341edc4810000000840d63b010000000dc16fbb6100000005809896010000000dc15d6be1000000058089f00100000005808d9981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,111],⟨[0],[1]⟩⟩,[(54415,.vote 5 6),(19973,.late 1 8),(23732,.late 1 9),(1880,.slope 7 8)],0x1000000288a5ae30100000025ea8d26a100000023a7f1e80100000023a7f1e8010000001ec588ed010000001a0cce5b0100000019a49a548100000014c231598100000014a3f9c1010000000fee60f10100000014a3f9c1010000000fee60f1010000000f94c09b010000000baf8e9f810000000c35f424010000000753927c010000000753927c0100000004e261a8010000000753a8750100000004e2704e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,127],⟨[0],[1]⟩⟩,[(53151,.vote 5 6),(20143,.late 1 8),(24519,.late 1 9),(2188,.slope 7 8)],0x1000000296da8570100000026bf24c0c1000000246fde1501000000246fde15010000001f7213d3010000001a9ee160010000001a3465da8100000015369b9881000000157913f401000000103af7e001000000157913f401000000103af7e00100000010dbc46d010000000bddfa2b010000000c7a79a501000000077caf6301000000077caf630100000004fdca420100000004fdca4201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,159],⟨[0],[1]⟩⟩,[(9995,.gap 5 7),(21493,.wait 6 7 6),(13514,.late 1 6),(54998,.late 1 9)],0x100000039cb02731100000035ade3b7110000003222dd93110000003222dd93110000002a7ab8b311000000230c41c47100000027da185111000000206ba162710000001889d60cc100000015e935aac10000001889d56a0100000015e93508010000000e076288010000000b66c2260100000022341b742100000015ef42e5f100000015ef421a810000000c4b02c4010000000d22fe1671000000054132c0c10000000541321e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,191],⟨[0],[1]⟩⟩,[(2008,.vote 6 7),(1172,.successor 4),(31883,.both 6 7),(64937,.late 1 9)],0x10000003c82ff5231000000389cd46bd1000000354122873100000035412287310000002e20cdb83100000027007485210000002a59de923100000023bfa0eb1100000022085d3ed10000001e35195ca100000017b393cf410000001472c8fd5100000012bb7c88f10000000ee8416ee10000002615d681d10000001bb4b817d100000015c59661010000000e83b9960100000007a67349e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,223],⟨[0],[1]⟩⟩,[(9199,.nested 5 6),(4599,.successor 6),(35052,.late 1 6),(51150,.late 1 9)],0x10000004af3c20a4100000045c6b81e8100000041517fbc4100000041517fbc4100000037af3d6e410000002ed25b1481000000327b6b62c1000000299e8909010000001a0316900100000014cf448481000000299ea9fe8100000022aee08dc100000014cf56d4010000000f9b811f0100000022aecf76c10000000f9b7279010000001a0327f5210000000a67ab6a010000000a67a7c081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,31,255],⟨[0],[1]⟩⟩,[(2631,.nested 0 1),(18026,.nested 5 6),(79343,.late 1 9)],0x1000000503ed9ba010000004cf39c7861000000481d0349810000004786773f810000003f3efdcc8100000036f76400410000003635fe1d010000002dd8e73781000000264aec57010000001e6ec4090100000033e416518100000029c3bc59c1000000237815f4010000001a9a10770100000024ba6a6ec100000016929bbb010000001fa362620100000011bc0afa01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,47,1],⟨[0],[]⟩⟩,[(25688,.height 8),(13654,.vote 4 5),(23563,.vote 7 8),(8319,.both 4 5),(3854,.successor 5),(8164,.wait 6 7 6),(16758,.nested 7 8)],0x10000001bddf8ee910000001aee3f4d9100000018872b961100000018872b96110000001541dc9bc100000012f64ac7a10000000e7748bc410000000ca4283c710000000ef851299100000009fad79c010000000df8db23a100000007fbe5bde100000009fae3c13100000005fce8510100000008fb6c821100000004fd6e65c100000004fd7a8af100000001fefa8c0100000010e396ec910000000e8c46da110000000e8c46da110000000c467525c10000000afa6097a1000000077adbd24100000006a738987100000008fb61859100000004fd653e0100000006fc6e39a100000002fe735fe100000004fd71633100000001fef3390100000004fd7692b100000001fef75f0100000001ff011661000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,2],⟨[0],[1]⟩⟩,[(2391,.vote 7 8),(31514,.both 4 5),(4844,.wait 6 7 6),(30431,.nested 7 8),(30819,.late 1 9)],0x100000016c23baf610000001708a72d610000001496fbd34100000012e3aa2cc1000000108ddad62100000010b5e2ccc10000000772851f6100000006fc0372c100000015fda583f10000000a0c5f9a810000000d5c9f600100000004d1ecd30100000012f181eb710000000797d268810000000a30bd1c41000000015b93fd0100000007bc2fea4100000000163398010000001683719d61000000141ce00f41000000101ed8de210000001051faa0c10000000719b6bf6100000006ae4edec100000015aff0eff100000009c9c4d2810000000d0eeacc01000000049a6bd70100000012ba00ef71000000076b6b388100000009ee225441000000012f2ccd01000000078fc8ba41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,3],⟨[0],[1]⟩⟩,[(8404,.vote 7 8),(14431,.both 4 5),(23090,.nested 7 8),(15492,.late 1 7),(38582,.late 1 9)],0x100000030cebbbfd10000002d92c92bb10000002b6c0ec6f10000002abf9cb84100000025780a9bf100000020038833310000001bb28c9331000000175b67f8f10000001e74044a11000000150ca122c1000000175b6215e10000000f586174e1000000150c9b3fb10000000d6071b7010000000f950a1b9100000008a825fc0100000008a82018f100000003767598010000001db7d8ba1100000018e1334ec1000000148a0fe1e100000010c2b145410000000d88eba6f10000001410a382110000000c647b26c10000000d88e4968100000006b03b78e10000000c647543b1000000067386870100000008a82018f10000000376759801000000037670e261000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,5],⟨[0],[1]⟩⟩,[(8229,.vote 7 8),(14459,.both 4 5),(23134,.nested 7 8),(15522,.late 1 7),(38656,.late 1 9)],0x100000030d643c8110000002d916ba6a10000002ac429bb610000002b70eeb2b10000002579fd8ad10000002002cd97f10000001bafacd3f10000001756685bb10000001e830ac7510000001517002a4100000017566388810000000f5fe893610000001516fb57110000000d670649010000000f9cc4ebd100000008ac709e0100000008ac6bcad100000003782d0c010000001dc65ef45100000018ed5a0cc10000001494168b8100000010cae090410000000d8f8889b1000000141a83a3510000000c6a8f8c410000000d8f82bf8100000006b377f5610000000c6a8ab9110000000676ac310100000008ac6bcad100000003782d0c010000000378292fe1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,7],⟨[0],[1]⟩⟩,[(8639,.vote 7 8),(14394,.both 4 5),(23031,.nested 7 8),(15452,.late 1 7),(38484,.late 1 9)],0x100000030c0ce72f10000002d83bd20f10000002ab9af62f10000002ab9af62f100000025759011510000002004a087e10000001bb678cfe100000017622b6fa10000001e60264a2100000014feea16a100000017622aaf710000000f4e6ee80100000014fee956710000000d57c2d0810000000f8ad9866100000008a27f738100000008a27eb35100000003743a4e0100000018d0e42941000000147c9a98f100000010b7b168010000000d800a00e100000014037760210000000c5c5853a10000000d80091a4100000006abdd25010000000c5c579371000000066f4e348100000008a26c63d100000003742ba80100000003742b0e41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,15],⟨[0],[1]⟩⟩,[(3050,.vote 4 5),(17240,.vote 7 8),(13134,.both 4 5),(6084,.successor 5),(16147,.nested 7 8),(14099,.late 1 7),(30246,.late 1 9)],0x10000002a23bd3ce1000000277a191081000000252f04c1e1000000252f04c1e10000002055eab4410000001d91d20a1100000016353ce38100000013f575b62100000017a2ba8ce10000000fc1cf55a100000014a4031d410000000c9b0839810000000fc1d5b99100000009744bf2810000000e2e691c2100000007e0e0cd0100000007e0e730f10000000326c0520100000011553145510000000a8134c0210000000e2e7996e100000007e0ee88a10000000b07aea08100000004ba276c8100000007e0f4ec910000000326cb4e8100000007e0e730f10000000326c052010000000326c56ec1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,23],⟨[0],[1]⟩⟩,[(40415,.vote 4 5),(29450,.vote 7 8),(403,.successor 5),(2469,.both 6 7),(8511,.both 7 8),(3796,.late 1 7),(14956,.late 1 9)],0x1000000129ff15521000000117fb31d21000000108771952100000010877195210000000e6ef1d5210000000c450db8710000000ba4de3d71000000098b318f5100000007fe6604f1000000078d9856b100000008fe3b4231000000061ca8e631000000051cb4f1b1000000049a01894100000004e546917100000003c6d03621000000023b137f31000000019494a261000000061cd6052100000004cd73a831000000039a24c0c100000002293550410000000170d844810000000170debc21000000000000000,0x810402000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,31],⟨[0],[1]⟩⟩,[(39617,.vote 4 5),(23974,.vote 7 8),(615,.successor 5),(5322,.both 6 7),(11400,.both 7 8),(980,.late 1 7),(18093,.late 1 9)],0x1000000133df7c6a10000001218ca6741000000111c48f3a1000000111c48f3a10000000efa9a20a10000000cdb63f4b10000000bf6416d410000000a0954f3e1000000085249e4e100000007f2b0bfe10000000971b1ef210000000673bdf32100000005545644c100000004dcc42941000000051c90ed6100000003f962721100000002566ff38100000001aeebeb0100000004fc9132e100000003bd62f461000000023e7027a1000000017eec5341000000017efc7041000000000000000,0x1040000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,47,47],⟨[0],[1]⟩⟩,[(24723,.vote 4 5),(19917,.both 4 5),(18453,.late 1 7),(18453,.late 1 8),(18453,.late 1 9)],0x10000002d1e7a193100000029cb89309100000026eea4ac3100000026eea4ac3100000020e8b12ac10000001ba0af45b1000000165b9c5fb1000000128f7d55410000001e04695671000000128f8047010000001337067c610000000a4fb79221000000138ace01b10000000a4fb90b01000000138ace01b10000000a4fb90b010000000b21247be1000000041fe39e01000000138ace01b10000000a4fb90b010000000b21247be1000000041fe39e010000000b21247be1000000041fe39e0100000004c76cc521000000000000000,0x100000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,63],⟨[0],[1]⟩⟩,[(52518,.vote 4 5),(10307,.vote 7 8),(3027,.both 4 5),(11383,.late 1 7),(11383,.late 1 8),(11383,.late 1 9)],0x10000001fc72159d10000001dba3708f10000001bf61e9ad10000001bf61e9ad1000000182b7962410000001454ca844100000012d5fa1e410000000f61ef4eb10000000fcf3714310000000cb8b3d2010000000ebd0750a1000000098ce2e2e10000000a5b90d0c100000007a2057e0100000009540fbab1000000065c59e901000000048af29de1000000028b572a01000000065c59e901000000028b572a01000000028b572a01000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,79],⟨[0],[1]⟩⟩,[(12516,.vote 4 6),(21871,.gap 4 6),(10935,.successor 6),(21871,.late 1 8),(32806,.late 1 9)],0x10000003011f997010000002cc984642100000029f5a7480100000029f5a7480100000023d954f901000000216787e50100000017a0b05b01000000152ef45e010000001ae2ef4001000000104b7ed5010000001ae313df01000000104b8fec0100000015ff9be5010000000c38abf101000000111c069f0100000007552551010000000c38abf10100000004e377fa01000000104b8fec01000000075533f7010000000c38abf10100000004e377fa0100000004e377fa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,95],⟨[0],[1]⟩⟩,[(26039,.vote 4 5),(36412,.vote 5 6),(18774,.late 1 8),(18774,.late 1 9)],0x100000027825fc901000000254136348100000023501e050100000023501e05010000001f1ddc41010000001b46ab7a01000000171469b60100000012e227f20100000010c90710010000000dfcdb380100000012e227f2010000000dfcdb38010000000dfcdb38010000000a7da46a010000000864838801000000064b62a601000000064b62a601000000043241c401000000064b62a601000000043241c401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,111],⟨[0],[1]⟩⟩,[(31953,.wait 4 5 4),(34023,.late 1 8),(34023,.late 1 9)],0x10000003bad8f1ce100000037979a1da10000003412bf52e10000003412bf52e10000002ccdaf9ec100000028c50e97c10000001cec8fdf0100000018e3eed8010000002a15c838b100000019595f4c01000000235a997cc1000000137979bd0100000022883be8a1000000130307790100000019a8f427a10000000b6837af01000000134558dab1000000079acfca01000000134558dab1000000079acfca0100000007cfddb1c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,127],⟨[0],[1]⟩⟩,[(24214,.vote 4 5),(25262,.both 4 5),(25262,.late 1 8),(25262,.late 1 9)],0x10000002bf9de488100000028f13f620100000026545d748100000026545d748100000020e3fbebe10000001eb0996401000000152ebbad2100000012911a8e810000001f9312ca7100000012d25818010000001aa77f7e410000000e8800a8c100000019e4b769e10000000e1dc2120100000012deb0ed710000000878413e010000000e8800a8c100000005a580d40100000005a580d401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,175],⟨[0],[1]⟩⟩,[(1697,.vote 4 5),(24132,.both 4 5),(11179,.successor 5),(25906,.late 1 7),(37085,.late 1 9)],0x1000000363749fbc1000000326f08b5210000002f2d1a1ec10000002f2d1a1ec10000002855a93d0100000023fde39a610000001b4e65cac100000018693666010000002118c14e2100000014f79f540100000018693208810000000cd485eb8100000014f798c7c100000009ef5d13010000001dce10acc1000000119977a88100000011997233a1000000084a054e010000000e79dc992100000005ca5a6c0100000005ca560e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,191],⟨[0],[1]⟩⟩,[(13685,.vote 4 5),(27899,.wait 6 7 6),(58415,.late 1 9)],0x10000003747d65f8100000033c5ebece100000030c092228100000030c09222810000002a394de58100000023845ab11100000024a32578a10000001e66c02c410000001ff5d95cc10000001ae4b89ce100000017949d890100000010c279d10100000012519301810000000d5967f501000000222b2e29e100000018d8d5e4910000001395ccb7010000000d0e887a0100000006d222a341000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,239],⟨[0],[1]⟩⟩,[(23696,.height 4),(17004,.wait 4 5 4),(59300,.late 1 9)],0x100000046b5a9b281000000432624b9010000003d6f20d6810000003d6f20d681000000345639ed010000002f9c20c501000000216de450010000001cb3cb280100000030060717c10000001a8258b001000000299db4450100000016b55ea801000000267b063f8100000013e1c28401000000267b063f8100000013e1c284010000001c62a38e410000000d412c58010000000974234d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,47,255],⟨[0],[1]⟩⟩,[(12076,.vote 4 5),(8474,.nested 0 1),(8474,.wait 4 5 4),(70976,.late 1 9)],0x100000047a3281941000000481c60874100000042129fec41000000402dbd10410000003a3ab9e9010000003364764da10000002c6fb1bc0100000025737f6a010000002ac4c040410000001fba8f00010000002b420b72410000001dd5ac2401000000225184eae100000017cbeb4001000000225184eae100000017cbeb400100000019de4995810000000fdd478001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,1],⟨[0],[]⟩⟩,[(47807,.height 8),(6344,.wait 6 7 6),(45849,.nested 7 8)],0x100000030f87ad8410000002e689acac10000002a58c5e4810000002a58c5e48100000023b910f0c10000001d300f31010000001d0e026301000000167f53d641000000167f53d6410000000fce987b810000001818da1301000000122ea5f741000000122ea5f7410000000c4471db81000000026d21c601000000007009a4010000002e9045d241000000282895b081000000282895b08100000021c0e58ec10000001b6fe8a1010000001b4ddbd30100000014f732184100000014f73218410000000e7e7b8f8100000016c8bd270100000011168ddd4100000011168ddd410000000b645e9381000000018d0e7e01000000000000000,0x2,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,5,7,15,13,0,0,0,0,0,0] [0,0,1,7,7,15,15,63,1,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.all validated32)) (Vetted.join (Vetted.all validated33) (Vetted.join (Vetted.all validated34) (Vetted.all validated35)))) (Vetted.join (Vetted.join (Vetted.all validated36) (Vetted.all validated37)) (Vetted.join (Vetted.all validated38) (Vetted.join (Vetted.all validated39) (Vetted.all validated40))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated41) (Vetted.all validated42)) (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45)))) (Vetted.join (Vetted.join (Vetted.all validated46) (Vetted.all validated47)) (Vetted.join (Vetted.all validated48) (Vetted.join (Vetted.all validated49) (Vetted.all validated50))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H3_R1.H3 := by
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
