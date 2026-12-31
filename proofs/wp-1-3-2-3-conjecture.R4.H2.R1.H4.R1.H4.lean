import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H2_R1_H4_R1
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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,2,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,34],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,35],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,2,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,13],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,2,31,31,55,0,0,0,0] [0,0,1,1,7,3,13,15,35,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31],⟨[],[0]⟩⟩,[(15284,.height 7),(5102,.vote 4 5),(53093,.vote 5 6),(19222,.vote 6 7),(7300,.wait 6 7 6)],0x10000001045562d210000000e7c1667710000000ed8e71a810000000d10088f010000000ce25275810000000b86a85c010000000c4d166e410000000ab531d9810000000a8e037a8100000008ec534e01000000063f02c701000000055a96370100000005ec838a01000000050816fa01000000046ca67f010000000391b2400100000002ad45b00100000002ad45b00100000001c8d9200100000001c8e3f701000000000000000,0x880000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,2,34],⟨[],[0]⟩⟩,[(38550,.height 7),(8827,.gap 4 6),(40981,.nested 5 6),(11642,.successor 6)],0x10000001f95e503810000001a0ddee0a1000000202b5e6501000000196a3ec1410000001485d8bdc100000012a91f1d81000000140ca49aa100000014658f5c410000000f812958c10000000ea0fa99810000000526dfd6010000000317d114010000002c9fd3aa1100000023eea276c10000001ac34f3de10000001e036130c100000015d498d8e100000009f5dbac010000000603b028010000001cd1a25101000000161b7f2d410000000f655c0981000000112cc8c8410000000b7330858100000001f915c201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,35],⟨[],[0]⟩⟩,[(38260,.height 7),(8817,.gap 4 6),(40992,.nested 5 6),(11931,.successor 6)],0x10000001f6bbcc70100000019e7d63e81000000201a33dd0100000019590768010000001463efb6010000001297daf30100000013e870b8810000001455e385010000000f60cbd3010000000e90f8b30100000005158209010000000307230f010000002d6430110100000023bcaa1b010000001a9972fe810000001dd320490100000015ac2acf8100000009d1d67b0100000005e28eb601000000161b3f17010000000f65007c01000000112df6e8010000000b73f9f00100000001f8834601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,39],⟨[],[0]⟩⟩,[(36552,.height 7),(8555,.gap 4 6),(41263,.nested 5 6),(13630,.successor 6)],0x10000001e69f93a8100000018fdaa6de10000001fae66350100000018eb8b73c100000013915ba1410000001228b0b281000000132c463fe1000000140ee9f6c10000000eb4ba24410000000e40d1e68100000004a2fb300100000002a4a1c6010000002c28ffe52100000022e0c169e1000000199882eea10000001d243143e100000014d0b579a100000008cb691581000000051f9b7c010000000f5a66dc810000000b875c188100000001e9856201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,43],⟨[],[0]⟩⟩,[(27714,.height 5),(51714,.height 7),(13714,.nested 5 6),(6857,.successor 6)],0x100000042bc48a9010000003948b1fcc10000003c285f1e010000003221a5d1810000002fd51b5081000000281aec850100000032ca9069a10000002b72784b810000002925ef0301000000216bc03781000000140d79ec010000000f0a1b710100000035793198010000002b72784b81000000216bc03781000000216bbdc6810000001910cf3f410000000f0a1b71010000000a06bcf6010000000f0a1074810000000a06b5a301000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,47],⟨[],[0]⟩⟩,[(28873,.height 5),(51625,.height 7),(13001,.nested 5 6),(6501,.successor 6)],0x1000000435567e10100000039cad8c6210000003c844f7e81000000326e423ec1000000304049ab41000000285834ff01000000339fe580310000002c60fb02c10000002986e39181000000219ecee541000000142c1a7f810000000f2114ca010000003676ec6d810000002c60e680c1000000219ebdce41000000234d14bca100000019370ecfe10000000f210624010000000a160418010000000a1607c181000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,55],⟨[],[0]⟩⟩,[(34059,.height 7),(9840,.gap 4 6),(40007,.nested 5 6),(16094,.successor 6)],0x10000001bc9cfdd4100000017f1b3cbe10000001f3c37400100000018832cb3c100000012adf6bd4100000011ca22278100000011470b7fe100000012f20ab7c10000000d1cd4c1410000000d52867b8100000004580d0f0100000002137e03010000002817a23c010000001f655d4ec100000016b318618100000018cc376ec1000000113378d18100000007c4c4c1810000000403f72e0100000002330ca001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,63],⟨[],[0]⟩⟩,[(70442,.height 7),(29558,.vote 5 6)],0x1000000456beefd810000003d0db8fc010000003e5ffcb00100000035d77e38010000003430a997010000002c514cf901000000352e5c5e010000002df8219a010000002c514cf9010000002471f05b010000001f7d727801000000179e15da010000002f3c2bb401000000275ccf16010000001f7d7278010000001f7d727801000000179e15da01000000179e15da010000000fbeb93c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,3,0],⟨[],[0]⟩⟩,[(31087,.height 7),(6283,.wait 4 5 4),(32657,.nested 5 6),(29973,.nested 6 7)],0x10000001b241b287100000016c3de2b110000001716ef8e3100000013c1969cd100000011ee6d1b510000000e775b2cb100000011612c57a10000000f238359010000000d5059d7810000000a9de6788100000003e2e44c710000000192acb781000000104aa428610000000b8a00b8010000000c33ccfe410000000837c81d810000000208b9d741000000003fbe5c0100000019e5635c7100000015a5058d1100000015f816f03100000012c29d2cd100000010ef73ab510000000d9840eab1000000106232e7a10000000e446917010000000c713f958100000009deab6481000000034388667100000001132fff810000000f6b89e6610000000acac5a4010000000b9471184100000007b84b658100000001893d1f41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,3,0],⟨[0],[]⟩⟩,[(20515,.height 6),(21587,.vote 4 5),(27393,.vote 5 6),(4842,.wait 3 4 3),(10445,.nested 4 5),(13760,.nested 5 6),(1459,.slope 3 4)],0x10000001143b172a100000011aa35bc810000000f548df4010000000ea63c19410000000c6d2170410000000cdbf9aaa10000000b52f3f5410000000abd8939c1000000090f28d581000000078ca243e100000004879296010000000848c840e100000006630a3b01000000050870b2c100000003c65410e100000003c652c6e100000001828632010000000c76f062510000000a785591a10000000aded9db81000000094a752c01000000089c23514100000007244bc14100000006d1e0e2a1000000060a1e46410000000574b38ac10000000487963f8100000003c652c6e1000000018286320100000004c2e29601000000035dfc44410000000243cec941000000018289db81000000018288d381000000000000000,0x8d20000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,3,1],⟨[],[0]⟩⟩,[(3175,.height 4),(30336,.height 7),(4784,.vote 5 6),(20723,.vote 5 7),(3297,.wait 4 5 4),(14130,.nested 5 6),(19763,.nested 6 7),(3792,.slope 4 5)],0x10000001c9dc60331000000197f257ec100000018ca5605d10000001606d9247100000015467693e10000001177a69ee100000012af6725c100000010097996410000000f5fbf93210000000c9e5b21610000000aa28cd86100000005e8888ea10000000e42df9a210000000ac1c9f1f1000000097402b4810000000717011d0100000005e87f8f31000000025cfdee01000000100b2dc6c10000000dc16063710000000d00fdd2e10000000a60acd4e10000000a69ee64c100000008f27fcc410000000848c5c92100000006b5e04e6100000005e88d4ad1000000025d08ea81000000072be5d02100000004d94f1ef1000000038b87e181000000025d054101000000025d01b7c1000000000000000,0x260,3⟩,
  ⟨⟨[0,0,1,1,7,3,2],⟨[],[0]⟩⟩,[(6079,.height 4),(26644,.height 7),(24331,.vote 5 6),(11874,.vote 6 7),(3570,.wait 4 5 4),(10842,.nested 5 6),(16660,.nested 6 7)],0x10000001ce4d78a8100000018d8ec12110000001ad739ae81000000170efad3c10000001543fd9b4100000012f7b275a100000012297bf1c100000010bc656b810000000f32fa16810000000d6388bb010000000b285d3c6100000006b1cf5a010000000c45d2a0e10000000a0aa918c1000000077023b78100000005941d88c10000000594368be1000000023b4a000100000010cc6cae810000000e21d2d3c10000000b282f75a100000008ece26b8100000006b1aabb010000000594243c61000000023b3b5a01000000077020c5c100000005941b14a10000000358ce0a81000000023b340701000000023b480981000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,7,3,3],⟨[],[0]⟩⟩,[(4433,.height 4),(26542,.height 7),(24222,.vote 5 6),(11633,.vote 6 7),(4752,.wait 4 5 4),(11507,.nested 5 6),(16911,.nested 6 7)],0x10000001b879b131100000017d1d18d6100000018dcf8cd41000000163ec8b7c1000000146481ec41000000124c68c1e10000001163df90c100000010255935010000000e8ed362010000000ceaab91810000000ac37c6fa10000000675504a810000000bd71b368100000009aff2abc1000000072d0bd0410000000561c77ca10000000561b4f3010000000227171a010000000da26c4fc10000000ac397e6e1000000089c885a0100000006756643810000000561c2aea10000000227221681000000072d060c410000000561c2aea1000000033ab321c100000002272216810000000227134201000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,7,3,5],⟨[],[0]⟩⟩,[(22753,.height 7),(25387,.vote 5 6),(17601,.vote 6 7),(6730,.both 4 5),(10768,.nested 5 6),(16761,.both 6 7)],0x100000014622b5a6100000011bab239010000001248f3c8c1000000103c668b310000000f88b0af310000000db9c76b610000000ced3b7ff10000000bb995b0410000000b1f8c184100000009b04be5610000000812e836a100000004d820a9e1000000090d7b9ae100000007443abab10000000544065b210000000409718e910000000409718e91000000019d5b56a100000009134354b1000000081307bc310000000578cc691100000004d839e181000000040983de11000000019d69fca100000004097ec4a1000000019d65e841000000019d65e841000000000000000,0xc800000,5⟩,
  ⟨⟨[0,0,1,1,7,3,7],⟨[],[0]⟩⟩,[(21684,.height 7),(33201,.vote 5 6),(12467,.vote 6 7),(6414,.both 4 5),(10262,.nested 5 6),(15973,.both 6 7)],0x1000000135dc1780100000010d07b0471000000116d0c49410000000f7923ce310000000e7f8011e10000000d14b719e10000000c40f694210000000b2c914d810000000a56973e61000000093bc70c6100000007b1d92ae1000000049de4286100000008a0a55f5100000006ecdd6bf10000000504b61be100000003d8e736d100000003d8f05e910000000189f6b82100000007b1d79571000000049de2e40100000003d8f05e910000000189f6b82100000003d8eec9210000000189f573c10000000189fcc6c1000000000000000,0x6a000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,9],⟨[],[0]⟩⟩,[(22492,.height 7),(5752,.vote 4 5),(32924,.vote 5 6),(17001,.vote 6 7),(530,.successor 4),(6880,.nested 5 6),(14421,.both 6 7)],0x100000015e6bac6a1000000136a30be410000001373a18751000000114ed3f36100000010afc21f410000000e6ca0df5100000010866785b10000000e6b0b24c10000000dcbf950a10000000b88d87aa100000006ba87ff3100000005c473266100000008a6841711000000070cfd15c10000000668669b3100000004ce4eaea100000002e23a671100000001ec26622100000008d5cdfd3100000007b084cd51000000071172f93100000005c465544100000001ec26622100000002e224d80100000001ec189001000000000000000,0xe9800000,5⟩,
  ⟨⟨[0,0,1,1,7,3,11],⟨[],[0]⟩⟩,[(21760,.height 7),(6378,.vote 4 5),(33641,.vote 5 6),(17348,.vote 6 7),(384,.successor 4),(6618,.nested 5 6),(13871,.both 6 7)],0x100000015690a626100000012f51abae1000000130ca8bff100000010f59758a1000000105c9527410000000e2f8abff10000000fd5b5a1f10000000e10a58ac10000000d3d4cff010000000b4366c4e1000000068003f49100000005a8e939210000000859578f3100000006e9fa31c1000000063f7c2e1100000004b16a983100000002cd45f63100000001e7c6e06100000007656d7971000000058c1223c100000001d95b786100000002c608cc8100000001d95b3301000000000000000,0x3a6000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,13],⟨[],[0]⟩⟩,[(18845,.height 7),(9640,.vote 4 5),(35273,.vote 5 6),(19332,.vote 6 7),(5462,.nested 5 6),(11448,.both 6 7)],0x1000000132ff3440100000010f98bc9a1000000115d713b810000000f816c5a810000000ef61e91010000000d8c74ad810000000e24f132410000000c5c74ed810000000c0e527c810000000a1a3ace0100000005c0e42f8100000005357b590100000007c9182c010000000663a50f0100000005b47ded8100000004359961810000000292f68a8100000001d7681901000000059c66250100000004940283010000000186ab27010000000186ac3501000000000000000,0x1a6000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,2,31,31,55,0,0,0,0] [0,0,1,1,7,3,13,15,35,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,2,31,31,55,0,0,0,0] [0,0,1,1,7,3,13,15,35,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,2,31,31,55,0,0,0,0] [0,0,1,1,7,3,13,15,35,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,2,31,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,63],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,2,31,31,95,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,34],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,255],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,351],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,383],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,479],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,95,511],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,2,31,31,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[9]⟩,⟨[0,1,2,3,5,7,9],[23]⟩,⟨[0,1,2,3,5,7,9,23],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,31,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,2,31,34],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,2,34],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,2,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,2],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,3,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,99],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,107],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,3,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,69],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,5,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[9]⟩,⟨[0,1,2,3,5,7,9],[11]⟩,⟨[0,1,2,3,5,7,9,11],[13]⟩,⟨[0,1,2,3,5,7,9,11,13],[15]⟩,⟨[0,1,2,3,5,7,9,11,13,15],[23]⟩,⟨[0,1,2,3,5,7,9,11,13,15,23],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,7,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,73],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,107],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,9,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,107],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,1,7,3,13,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,13,15,35],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,2,31,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,34],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,31,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,2,34],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,2,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,3,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,13],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,2,31,31,55,0,0,0,0] [0,0,1,1,7,3,13,15,35,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,55],⟨[0,1],[]⟩⟩,[(4202,.height 7),(3062,.height 8),(6043,.vote 3 4),(56454,.vote 4 5),(21143,.vote 5 6),(7229,.vote 6 7),(1868,.nested 6 7)],0x100000008e4497e010000000814765e010000000814765e010000000767921d010000000767921d010000000697befd010000000697befd0100000005c7ebdd01000000046b0c57010000000428459d0100000006d038ff01000000060065df010000000532049e810000000462317e8100000003925e5e81000000036d3f320100000002cfe7a78100000002098ba0010000000181f3b6010000000254d6870100000001820605810000000106d0460100000000af35840100000001fb92f7010000000190b7020100000000858d740100000000859c1a01000000000000000,0x3da477b9bb2bb6d5ad31bb29ad94c4594c420c000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,63],⟨[0,1],[]⟩⟩,[(3416,.height 7),(4043,.height 8),(7812,.vote 3 4),(59432,.vote 4 5),(17427,.vote 5 6),(6353,.vote 6 7),(1518,.nested 6 7)],0x100000008e6fda18100000008119648810000000811964881000000073c2eef81000000073c2eef810000000666c796810000000666c796810000000591603d8100000004abaf94c100000003e6918b8100000006d891d64100000006032a7d41000000052dc3244100000004585bcb410000000382f472410000000382f4724100000002b868a3c1000000024b08c30100000001a8eef581000000026a73f98100000001a8e5cdc1000000015b03730100000000e757a2010000000145c8e101000000006c9abc01000000006c936901000000000000000,0x7b56f7376ad3626251bb35b1300b098000300050000000001000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,2],⟨[0,1],[]⟩⟩,[(16066,.height 9),(6911,.vote 4 5),(18063,.vote 5 6),(35443,.vote 8 9),(5094,.wait 5 6 5),(2738,.successor 6),(5190,.both 7 8),(10494,.nested 8 9)],0x10000001432574fb100000012302a74a10000001168ae1d910000000ffe8678f1000000118e0a2c010000001048ac19d10000000f85a5cde10000000e12b9a1a10000000d4cfff4a10000000bd4c15b310000000d9dc934c10000000c18d0ca410000000a93d85fc10000000a93d85fc1000000090edff541000000090edff54100000007e3272fa1000000095717b081000000063a0cb8a100000008b7babfe100000004fb457861000000063a132b9100000003bc701ec1000000059aaf2661000000031d0af031000000031d116321000000013ed518010000000cb958bfb10000000b569670a100000009c45d00f10000000a0e82a1d10000000877fab5a100000007b24108a100000006d96cfb3100000007639fbcc1000000067e11de41000000059883ffc1000000059883ffc100000004b2f6214100000004b2f621410000000426a7e7a1000000059a986881000000031cf7fca1000000045bd0ebe100000001de30bc61000000031cfe6f91000000013ec5eec1000000031d079751000000013ecd41c1000000013ed26a81000000000000000,0x18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,3],⟨[0,1],[]⟩⟩,[(14466,.height 9),(11167,.vote 4 5),(20868,.vote 5 6),(32325,.vote 8 9),(4587,.wait 5 6 5),(2465,.successor 6),(4673,.both 7 8),(9449,.nested 8 9)],0x100000012a04a2cc10000001142c0127100000010471e64010000000f05da952100000010845081310000000f7da9aa010000000e875539510000000d395a08b10000000bf9dc7bb10000000aa713f0610000000bbb6a47a10000000ae45bf5610000000986225da10000000986225da10000000827e8c5e10000000827e8c5e1000000071a08fef1000000086903d001000000059b510ef100000007d9723cd1000000047c3fc611000000059b5f9df1000000035d357721000000050bd06e5100000002cda63d8100000002cdb4cc91000000011f1336010000000b08b889d1000000096a7a872100000009b5f6d221000000082d8395b100000006ee0608b1000000062ac7186100000005d88582610000000509d585a10000000509d585a1000000043b2588e1000000043b2588e100000003bccf5cf1000000050bca2e0100000002cda107f100000003ecaeffd100000001ae8fbf1100000002cdaf96f1000000011f0f0b2100000002cdab0311000000011f0b61a1000000011f170741000000000000000,0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,5],⟨[0,1],[]⟩⟩,[(11566,.height 9),(21217,.vote 4 5),(24396,.vote 5 6),(2062,.vote 6 7),(23830,.vote 8 9),(3667,.wait 5 6 5),(1971,.successor 6),(3736,.both 7 8),(7555,.nested 8 9)],0x10000000f5ef879010000000e0a3949610000000e629dfaa10000000ceb83b8010000000e4e20d1310000000cf6f700810000000d4f5bb1c10000000bd8416f2100000009d5f21c4100000009356cf5510000000954574ec10000000872594dc100000007d8681fc1000000076c54e34100000006c060808100000006c060808100000005e8981dc100000006b95391a1000000047b8d5a210000000646ac2b010000000396190d41000000047b9419f100000002b08db7810000000408c35161000000023dbfcf41000000023dc68f1100000000e582e20100000009018caea100000007fd33dd0100000008610bd6c1000000075cb3052100000005cd252341000000059f616d5100000004425c97c1000000039d166981000000039d16698100000003380f77c10000000408caeba1000000023dc625210000000323621401000000015851d841000000023dcce4f100000000e587f381000000023dbf295100000000e57cf70100000000e5825d41000000000000000,0xc01020000000000000000000000000000000000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,7],⟨[0,1],[]⟩⟩,[(10287,.height 9),(25304,.vote 4 5),(25461,.vote 5 6),(2227,.vote 6 7),(21664,.vote 8 9),(3261,.wait 5 6 5),(1753,.successor 6),(3323,.both 7 8),(6719,.nested 8 9)],0x10000000db71e80a10000000c880deb410000000c768d3a810000000b890c31210000000cc2dd60510000000ba9ada7e10000000b982cf7210000000aaaabedc100000008cacd4fe100000008527d9cb10000000857955ce1000000078e9166e10000000705a13fe100000006a5838961000000060c8e6ea1000000060c8e6ea1000000054c9fd75100000005faf8bf8100000003fcafbbd100000005950446f100000003309b71b100000003fca92a6100000002646e16610000000396920df100000001fe5a27d100000001fe53967100000000cc29a001000000072627412100000006addbcdc1000000053411ffe10000000521d71cb100000003d4fabfe10000000341fcbea10000000341fcbea100000002e822f75100000003967bdf8100000001fe47abd100000002ca7296f100000001323361b100000001fe411a6100000000cc1ad66100000001fe45ae4100000000cc1e7fe100000000cc193ec1000000000000000,0x300408000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,9],⟨[0,1],[]⟩⟩,[(11178,.height 9),(59186,.vote 2 3),(174,.vote 4 5),(9343,.vote 8 9),(3757,.nested 2 3),(3544,.wait 5 6 5),(1905,.successor 6),(3611,.both 7 8),(7302,.nested 8 9)],0x10000000a61b4f1d10000000959cbb7e100000008423ab1a100000007776c6fa10000000d2d58fdc10000000b7193e7110000000a6cdb68c1000000090255b34100000006c994eb2100000007f148cb510000000826f3d9e100000007676a09a100000005ccb50be10000000868b86621000000064d5c3a21000000050ded5321000000057cd15391000000067f8c6721000000045506d571000000057cd1bcc100000003774200710000000455072d1100000002996956e100000003e61c68d1000000022a7ed6d1000000022a7f2e8100000000ddc9580100000008b3fdd0810000000766e22981000000065b9ef431000000055ffdeab100000004c420474100000004f193062100000003451b862100000002e3754b9100000003e6305f21000000022a8f797100000002e375b4c1000000014ccaa471000000022a8fd11100000000ddd6a6e1000000022a86a95100000000ddcf53e100000000ddcf9a01000000000000000,0xa000040000000000000000000000000000000140000008000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,11],⟨[0,1],[]⟩⟩,[(9478,.height 9),(49000,.vote 2 3),(7582,.vote 4 5),(7445,.vote 5 6),(9435,.vote 8 9),(3186,.nested 2 3),(3005,.wait 5 6 5),(1615,.successor 6),(3062,.both 7 8),(6191,.nested 8 9)],0x100000009d9dd710100000008d96bc42100000007e5696c61000000073975e8c10000000c116398b10000000b3207f0e1000000098c77f7a100000008b1a58d4100000005c14d000100000006fabf828100000006e98d8ac10000000647259d4100000004eae64ee100000007215d430100000005580221c1000000044924174100000004a72d626100000005829abd2100000003ac68948100000005248b3de100000002f05094a100000003ac65234100000002343d6a41000000034e5ebcc100000001d636943100000001d63322f100000000bc156a010000000740a9bf410000000563453041000000040a69da810000000431079b0100000002c5b72ec10000000272ed2461000000034e5a7f2100000001d6330b810000000292404ae1000000011a1b0ba100000001d62f9a4100000000bc12964100000001d6342e2100000000bc163fc100000000bc137ec1000000000000000,0x4000810000000000000000000000000000020020010000000800000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,13],⟨[0,1],[]⟩⟩,[(7442,.height 9),(11731,.vote 2 3),(29183,.vote 4 5),(24005,.vote 5 6),(3286,.vote 6 7),(11036,.vote 8 9),(2421,.nested 2 3),(2421,.both 5 6),(1211,.successor 6),(2421,.both 7 8),(4843,.nested 8 9)],0x1000000081f3d03c100000007568bdd71000000069f336fd10000000614a3d4e10000000abc75787100000009b291391100000009408063f1000000084e090dc100000004eb276ec1000000065ef853e100000005cc53b161000000054dfdc621000000044001de4100000005aba76f6100000004917a7f2100000003c1ab08a1000000040c040501000000045b6b6c5100000002e7a01bf1000000041138e3b10000000252fb0af100000002e7a01bf100000001be3006a1000000029d3651610000000173c930210000000173c930210000000094b74a01000000060e904cf10000000566749bc1000000040c1b2be10000000288f8fc21000000024dde2701000000029d458e510000000173d5e2f10000000208b760b100000000df30d1f10000000173d5e2f10000000094c172a10000000173c827510000000094b676210000000094b67621000000000000000,0x180042000000000040800000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,15],⟨[0,1],[]⟩⟩,[(7227,.height 9),(36283,.vote 4 5),(28269,.vote 5 6),(3918,.vote 6 7),(11369,.vote 8 9),(2352,.nested 2 3),(2352,.both 5 6),(1176,.successor 6),(2352,.both 7 8),(4703,.nested 8 9)],0x100000007e803760100000007251fd2010000000673011c0100000005ec79b2010000000a6b4240810000000979dac00100000008c7bc0a01000000081f8d834100000004cba242010000000634da0cc100000005a6392a01000000052b923d01000000042570d4a10000000586b75e410000000474a6d88100000003aacad20100000003f3136a41000000043b4cefc100000002d22853a100000003f2f786410000000241aa51c100000002d22853a100000001b1406e81000000028a0f460100000001691f9b8100000001691f9b8100000000906ca801000000054d6b09c100000003f3243b41000000027b275b010000000241ca40c1000000028a06f7c1000000016918afa100000001f97b3a4100000000d89aadc1000000016918afa10000000090671e8100000001692f93010000000090796e010000000090796e01000000000000000,0x3000080000000040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,23],⟨[0,1],[]⟩⟩,[(5503,.height 9),(39781,.vote 4 5),(31883,.vote 5 6),(5312,.vote 6 7),(9464,.vote 8 9),(1791,.both 5 6),(895,.successor 6),(1791,.both 7 8),(3581,.nested 8 9)],0x1000000075f07b25100000006bdd25f2100000006b64a12c1000000061c9d0bf10000000735373d31000000069d6c49810000000695e3fd2100000005fc36f65100000004da32659100000004b9cc4ff1000000047877e371000000040e44637100000003a855b911000000039b873831000000033153b83100000003648dbbb10000000301e0b3510000000338eed5f10000000225ed22510000000301c00d1100000001b7d816d10000000225ed22510000000149ed41e100000001ef0265210000000112fd6ef10000000112fd6ef1000000006dfa4c0100000002eb49b9010000000301e0c96100000001e39f5b2100000001b7ef78c100000001eefff1f10000000112fb64510000000180d4031100000000a4e658d10000000112fb6451000000006df8a9e10000000113091ff1000000006e03a661000000006e03a661000000000000000,0x801df70ab326cc9b25087e07080030e08000020000000084010003110c2310000000000008040000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,31],⟨[0,1],[]⟩⟩,[(5516,.height 9),(41426,.vote 4 5),(31315,.vote 5 6),(4978,.vote 6 7),(8689,.vote 8 9),(1795,.both 5 6),(897,.successor 6),(1795,.both 7 8),(3589,.nested 8 9)],0x100000006fcd0ef71000000065b3a3e010000000653ada32100000005b9a38c9100000007399203b100000006a16b13e10000000699de790100000005ffd4627100000004767629b100000004bca6ff910000000472a907d10000000408339cd1000000039dbe31d1000000039dbe31d1000000033348c6d1000000033348c6d10000000303b57171000000033ae59d310000000227417d9100000003039c8cd100000001b8ed8b910000000227417d91000000014abea46100000001f02cf5a10000000113a79c910000000113a79c91000000006e438a0100000003039916e100000001b8eb12c100000001f01aff31000000011398a4910000000181b029d100000000a544b291000000011398a491000000006e3790610000000113a66031000000006e428ce1000000006e428ce1000000000000000,0x2040c20010800000800000084006226211000000000000804000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,34],⟨[0,1],[]⟩⟩,[(3255,.height 7),(3255,.height 8),(3255,.height 9),(56069,.vote 4 5),(30410,.vote 5 6),(3756,.vote 6 7)],0x10000000b14ca430100000009fd69440100000009fd69440100000008e608450100000009fd69440100000008e608450100000008e608450100000007cea7460100000006d8b0f701000000061e704d0100000007f011f6010000000735d14c010000000676642b810000000676642b8100000005833a6a0100000005833a6a01000000048ae43201000000040063a701000000034622fd01000000034622fd01000000026cd78c01000000026cd78c0100000001d1a1a901000000026cd78c0100000001d1a1a901000000011760ff0100000000ba40aa0100000005c14ff80100000005070f4e01000000044ccea401000000044ccea40100000003928dfa0100000003928dfa0100000002d84d500100000001d1a1a901000000011760ff0100000000ba40aa0100000000ba40aa01000000000000000,0xe030403180000305003000000000008000000000000000000000800000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,35],⟨[0,1],[]⟩⟩,[(3150,.height 7),(3150,.height 8),(3150,.height 9),(56145,.vote 4 5),(30518,.vote 5 6),(3887,.vote 6 7)],0x10000000aceec850100000009c08ea70100000009c08ea70100000008b230c90100000009c08ea70100000008b230c90100000008b230c90100000007a3d2eb0100000006a75e030100000005f31f6f01000000080fdb2b0100000007017d4d0100000006442cf20100000006442cf201000000055ceb4901000000055ceb4901000000046c97d90100000003df582e01000000032b199a01000000032b199a010000000258d098010000000258d0980100000001c29c72010000000258d0980100000001c29c7201000000010e5dde0100000000b43e940100000004e4c19101000000043082fd01000000043082fd01000000037c446901000000037c44690100000002c805d50100000001c29c7201000000010e5dde0100000000b43e940100000000b43e9401000000000000000,0x380c100cc00001821030000000000000000000000000000000000040000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,39],⟨[0,1],[]⟩⟩,[(2901,.height 7),(2901,.height 8),(2901,.height 9),(57204,.vote 4 5),(29507,.vote 5 6),(4586,.vote 6 7)],0x10000000a0cf251010000000913f3a4010000000913f3a401000000081af4f701000000095194020100000008589555010000000858955501000000075f96a8010000000628f79d010000000582f87f0100000007c207b93100000006c9090c3100000005c55e8b0100000005eab7f1c100000004f1b944c100000004f1b944c1000000041b4fbe010000000390fb250100000002eafc070100000002eafc070100000002295264010000000229526401000000019efdcb010000000229526401000000019efdcb0100000000f8fead0100000000a5ff1e0100000003e3fab401000000033dfb9601000000033dfb96010000000297fc7801000000019efdcb0100000000f8fead0100000000a5ff1e0100000000a5ff1e01000000000000000,0x780c028600000381003000010020000000c000000000000000000000000000800000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,43],⟨[0,1],[]⟩⟩,[(2630,.height 7),(2630,.height 8),(2630,.height 9),(53987,.vote 4 5),(31235,.vote 5 6),(4134,.vote 6 7),(2755,.vote 8 9)],0x10000000a342bd20100000009526fbc0100000009526fbc010000000870b3a60100000009526fbc010000000870b3a6010000000870b3a601000000078ef7900100000006c2a1fe0100000005e0e5e80100000007a45e140100000006c2a1fe0100000005e0e5e80100000005e0e5e80100000004ff29d20100000004ff29d201000000041d6dbc01000000033bb1a60100000002f072f4010000000386f058010000000259f59001000000020eb6de0100000001c3782c0100000001f5a1f8010000000178397a0100000000e1bc160100000000967d64010000000386f0580100000002f072f4010000000259f590010000000178397a0100000000e1bc160100000000967d640100000000967d6401000000000000000,0x1c0601300000c040200000010000000340010000000000000000020000000080000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,47],⟨[0,1],[]⟩⟩,[(1774,.height 7),(1774,.height 8),(1774,.height 9),(5645,.vote 3 4),(46438,.vote 4 5),(30937,.vote 5 6),(8007,.vote 6 7),(3652,.vote 8 9)],0x10000000788ac3c0100000006f068be0100000006f068be010000000658254001000000065825400100000005bfe1c20100000005bfe1c20100000005279e4401000000048f5ac60100000003f717480100000005bfe1c20100000005279e4401000000048f5ac60100000003f7174801000000035ed3ca01000000035ed3ca0100000002c6904c01000000022e4cce0100000001fb8ba40100000002610df80100000001960950010000000163482601000000013086fc0100000001525d180100000000fdc5d2010000000098437e01000000006582540100000001fb8ba401000000019609500100000000fdc5d2010000000098437e0100000000658254010000000065825401000000000000000,0x16400201800300520000201042220020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,55],⟨[0,1],[]⟩⟩,[(1801,.height 7),(1801,.height 8),(1801,.height 9),(6584,.vote 3 4),(50288,.vote 4 5),(30188,.vote 5 6),(4144,.vote 6 7),(3392,.vote 8 9)],0x100000007a606e201000000070b722101000000070b7221010000000670dd60010000000670dd600100000005d6489f0100000005d6489f01000000053bb3de0100000004a11f1d0100000004068a5c0100000005d6489f01000000053bb3de0100000004a11f1d0100000004068a5c01000000036bf59b01000000036bf59b0100000002d160da010000000236cc19010000000203452e01000000026a530401000000019c3758010000000168b06d01000000013529820100000001578374010000000101a29701000000009a94c10100000000670dd6010000000203452e01000000019c3758010000000101a29701000000009a94c10100000000670dd60100000000670dd601000000000000000,0x1c1000033c00020000001e0004000000000000000000500000400000001000000020000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,63],⟨[0,1],[]⟩⟩,[(1529,.height 7),(1529,.height 8),(1529,.height 9),(8312,.vote 3 4),(48348,.vote 4 5),(30113,.vote 5 6),(4491,.vote 6 7),(4149,.vote 8 9)],0x1000000067e4fc20100000005fb13910100000005fb1391010000000577d760010000000577d7600100000004f49b2f0100000004f49b2f0100000004715efe0100000003ee22cd01000000036ae69c0100000004f49b2f0100000004715efe0100000003ee22cd01000000036ae69c0100000002e7aa6b0100000002e7aa6b0100000002646e3a0100000001e132090100000001b5734e01000000020cf0c401000000015df5d8010000000132371d0100000001067862010000000123a2340100000000dab9a70100000000833c310100000000577d7601000000015df5d80100000000dab9a70100000000833c310100000000577d760100000000577d7601000000000000000,0x3b4000018700002100000000038000e040020010080000000000000000000e000000040040000000008000000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,95],⟨[0,1],[]⟩⟩,[(643,.height 7),(3829,.height 9),(8111,.vote 3 4),(45916,.vote 4 5),(30426,.vote 5 6),(3009,.vote 6 7),(2957,.vote 8 9),(1527,.wait 5 6 5),(396,.successor 6),(2158,.nested 8 9),(1027,.slope 7 8)],0x100000005d6479a0100000005523ca0e10000000541d85c6100000004ce31a7c100000004c3f2fcf1000000044a26aea10000000441f48c6100000003c61bb58100000002f04a6a4100000002be05c34100000003393bc40100000002e4f9f1010000000290b81e01000000023c764b0100000001e834780100000001e8347801000000019f470901000000024d6ffb91000000016427898100000001d2b066c1000000011380908100000001c1a98311000000010828830100000001ae1e176100000000eef7898100000000eefbcbd1000000005f9d8a01000000014aee0111000000008bca220100000000eef2a411000000005f96370100000000eee97c51000000005f8ee401000000005f924c41000000000000000,0x8833e48678848040c3310c2000042900888410600800000080000000000000070000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,127],⟨[0,1],[]⟩⟩,[(1210,.height 7),(1210,.height 8),(1551,.height 9),(8975,.vote 3 4),(46774,.vote 4 5),(32783,.vote 5 6),(4270,.vote 6 7),(3228,.vote 8 9)],0x100000005a7349e810000000535982581000000053598258100000004c3fbac8100000004c3fbac8100000004525f338100000004525f338100000003e0c2ba81000000036f26418100000002fd89c88100000004525f338100000003e0c2ba81000000036f26418100000002fd89c881000000028bed4f81000000028bed4f81000000021a50d68100000001b756b401000000018af6d70100000001e3b691010000000145ba3b0100000001231bed0100000000f6bc1001000000010a8fbf0100000000c57b6b8100000000851f97010000000058bfba0100000000ad17860100000000453c9c0100000000453c9c01000000000000000,0x1e44f010c0220006284200840c0420c08000000003200000400000010000001c000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,159],⟨[0,1],[]⟩⟩,[(1966,.height 8),(3928,.height 9),(43807,.vote 4 5),(30828,.vote 5 6),(13981,.vote 6 7),(2341,.both 5 6),(1735,.nested 6 7),(868,.successor 7),(547,.slope 8 9)],0x100000006d40137b10000000626740aa1000000061c9b94810000000578e6dd9100000006e08b49f1000000063f4cb0910000000635743a710000000591bf8381000000041dcc83710000000436a5296100000003f3a70251000000038e000f510000000328591c510000000328591c5100000002c2b2295100000002c2b22951000000028735bea10000000314d68bb100000001c54cec0100000002c899f93100000001a9032141000000025ff561b100000001405cf08100000001df63903100000000d7bfef0100000001677df8a1000000008fcb860100000001f743cc6100000000d7ae8da100000001677df8a1000000008fcb8601000000008fcc7421000000000000000,0x180280000000400c1300800000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,191],⟨[0,1],[]⟩⟩,[(97,.height 8),(5819,.height 9),(41533,.vote 4 5),(28959,.vote 5 6),(20731,.vote 6 7),(2861,.slope 8 9)],0x100000006ff1611010000000655d3fd010000000655d3fd0100000005ac91e9010000000655d3fd0100000005ac91e90100000005ac91e90100000005034fd501000000045a0dc10100000003b0cbad0100000005034fd501000000045a0dc10100000003b0cbad0100000003b0cbad0100000003078999010000000307899901000000025e47850100000001b5057101000000010bc35d01000000016064670100000000b7225301000000010bc35d010000000062814901000000015284280100000000fde31e0100000000fde31e0100000000a942140100000000fde31e0100000000a9421401000000000000000,0x908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,223],⟨[0,1],[]⟩⟩,[(1846,.height 8),(4051,.height 9),(44615,.vote 4 5),(29782,.vote 5 6),(15907,.vote 6 7),(2696,.wait 5 6 5),(1102,.slope 8 9)],0x100000006d8455d0100000006285243010000000619d9e50100000005785f2901000000066a9a148100000005ccbd700100000005be451201000000051cca5601000000041878f50100000003bce4220100000003cb513a01000000036fbc67010000000314279401000000031427940100000002b892c10100000002b892c101000000025cfdee0100000003878d4d8100000001fdd8050100000002c5500181000000016569cd8100000002a86d5d010000000156f712810000000232779c0100000000fd1d5d0100000001a5d97f0100000000a8be3e0100000001a5c72f8100000000a8af980100000000a8bc8e01000000000000000,0x308000000082808030000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,255],⟨[0,1],[]⟩⟩,[(2841,.height 8),(2841,.height 9),(48155,.vote 4 5),(34644,.vote 5 6),(11519,.vote 6 7)],0x1000000074d7a6d0100000006aaea370100000006aaea370100000006085a010100000006aaea370100000006085a010100000006085a01010000000565c9cb0100000004c33995010000000420a95f010000000565c9cb0100000004c33995010000000420a95f010000000420a95f01000000037e192901000000037e19290100000002db88f301000000028a40d801000000021de0b401000000037e1929010000000238f8bd01000000021de0b40100000001966887010000000145206c0100000000f3d8510100000000f3d8510100000000a290360100000000a2903601000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,95,351],⟨[0,1],[]⟩⟩,[(6211,.height 9),(42650,.vote 4 5),(32429,.vote 5 6),(6841,.vote 6 7),(2967,.wait 5 6 5),(3023,.successor 6),(3023,.both 7 8),(2857,.successor 8)],0x100000007ee79f1710000000734d0db510000000724e42111000000067b27c53100000008944bb93100000007ee8a8be100000007de9dd1a10000000734e175c10000000507d598f100000005c18f498100000004aaf2b8b1000000044e22f4b100000003f15330b100000003f15330b10000000394836cb10000000394836cb100000003948c24e1000000040047bfb1000000026f0e120100000002e9b84b710000000176661f31000000026f1093d1000000011997c061000000034cf5b4f100000001d802c97100000001d804e05100000000bfeadc0100000001d03c83c100000000b9b0f86100000000b9b2a441000000000000000,0x824000090248100600000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,383],⟨[0,1],[]⟩⟩,[(6334,.height 9),(48587,.vote 4 5),(33152,.vote 5 6),(4543,.vote 6 7),(1321,.successor 6),(3692,.both 7 8),(2371,.successor 8)],0x1000000089b181e8100000007e5e0848100000007e5e084810000000730a8ea8100000007e5e084810000000730a8ea810000000730a8ea81000000067b71508100000005fb07895100000005bb18e82100000006b03f235100000005fb0789510000000545cfef510000000545cfef51000000049098555100000004909855510000000408ef8a11000000038b2043e100000002f3f0000100000002a84decc100000001c58a2ac100000001c58e24e100000001542af08100000002f3e9d0410000000236f005e1000000015425a30100000000e2c3c20100000000e2c90f81000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,479],⟨[0,1],[]⟩⟩,[(7663,.height 9),(51417,.vote 4 5),(35472,.vote 5 6),(3660,.wait 5 6 5),(1788,.nested 6 7)],0x10000000913b7ef01000000082ea7fb81000000081b030e81000000074998080100000008af00b4c100000007e27ee98100000007ced9fc8100000006fd6ef601000000057f78210100000005334f0f01000000050cecc501000000049a65ec010000000427df13010000000427df130100000003b5583a0100000003b5583a01000000034f9b4e01000000050f31c90100000002ed12b20100000005656f1701000000031b6bee01000000047b7cc4810000000291b877010000000404202081000000022b690f010000000342707ac100000001b67afa0100000000e5123501000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,95,511],⟨[0,1],[]⟩⟩,[(7238,.height 9),(46822,.vote 4 5),(45612,.vote 5 6),(327,.vote 6 7)],0x100000009be535d0100000008ef3eab0100000008ef3eab01000000082029f90100000008ef3eab01000000082029f901000000082029f9010000000751154701000000068200950100000005b2ebe3010000000751154701000000068200950100000005b2ebe30100000005b2ebe30100000004e3d7310100000004e3d731010000000414c27f01000000040b677a01000000033c52c80100000004da7c2c01000000033c52c801000000033c52c801000000026d3e1601000000033c52c801000000026d3e1601000000026d3e1601000000019e296401000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,127],⟨[0,1],[2]⟩⟩,[(64529,.vote 4 5),(6367,.late 2 8),(21525,.late 2 9),(7579,.slope 7 8)],0x100000018eff8e00100000015d1f9c40100000013ddc855e100000012b3faa80100000013ba0df2a100000012b3faa80100000011073e00810000000f95fb8c010000000e77cb63010000000b59cc470100000014b3c99b010000001195ca7f010000000e77cb63010000000e77cb63010000000b59cc47010000000b59cc4701000000083bcd2b01000000083bcd2b01000000051dce0f01000000063bfe380100000004acfeaa0100000004acfeaa01000000031dff1c01000000031dff1c01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,127],⟨[0,1,2],[3]⟩⟩,[(66361,.vote 4 5),(4551,.late 3 8),(20909,.late 3 9),(8179,.slope 7 8)],0x100000013eaea4401000000122255e89100000011127fa8010000001201b906a100000011127fa8010000000f8b2510810000000e3a150c010000000c807bbb0100000009a8111f0100000010a9f65b810000000f58e657010000000c807bbb010000000c807bbb0100000009a8111f0100000009a8111f0100000006cfa6830100000006cfa6830100000003f73be70100000005b0d5380100000004449fea0100000004449fea0100000002d86a9c0100000002d86a9c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,127],⟨[0,1,2,3],[5]⟩⟩,[(64231,.vote 4 5),(7279,.nested 2 3),(2195,.late 5 8),(18262,.late 5 9),(8034,.slope 7 8)],0x10000000bbf9568010000000a468eda010000001102a0dfa10000000e85cd96210000000db79e9c010000000b6e571101000000075481be0100000006f1272c010000000b7b7cfb610000000a037f6ed10000000731cc3e810000000a089db12100000006f1272c010000000550a5320100000004a7dfa10100000004a7dfa101000000025e9816010000000492807001000000036de05401000000036de05401000000024940380100000002494ede01000000000000000,0x48000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,127],⟨[0,1,2,3,5],[7]⟩⟩,[(91,.vote 2 3),(63397,.vote 4 5),(3208,.vote 6 7),(8972,.nested 2 3),(2584,.late 7 8),(15360,.late 7 9),(6388,.slope 7 8)],0x10000000820ead8010000000fff0d3b010000000de7263d010000000b656c03010000000a77dcec01000000061f8910010000000675195c010000000a1afdff8100000008e3b1c90100000005f4c0ea0100000009e462ad010000000675195c010000000473b794010000000473b794010000000473b79401000000027255cc010000000402c39001000000030212ac01000000030212ac01000000020161c801000000020161c801000000000000000,0x10400000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,127],⟨[0,1,2,3,5,7],[9]⟩⟩,[(134,.height 7),(3271,.height 8),(27151,.vote 3 4),(63873,.vote 4 5),(545,.vote 6 7),(5026,.late 9 9)],0x100000007915ecc0100000006a0284f0100000006a0284f0100000005aef1d20100000004639975c100000003cc84d801000000070a2bfd31000000063f964d910000000561b0374100000004bdbb550100000003cc84d801000000037f433d4100000002db4e5b0100000002db4e5b0100000001ea17de0100000003b5842c0100000002c823210100000002c823210100000001dac216010000000007aae401000000000000000,0xed3b4ed34d2403b14c100c100800380a00d1a1a21040e000000040d0000d1a1a2104038000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,127],⟨[0,1,2,3,5,7,9],[23]⟩⟩,[(633,.height 7),(6842,.height 8),(6243,.vote 3 4),(81196,.vote 4 5),(1639,.vote 6 7),(3446,.late 23 9)],0x1000000085feeb1a1000000085feeb1a10000000741f701c1000000063e7b6d01000000050607a20100000008e6679d6100000007c86fed81000000070830ceb100000005ef071ba100000004d10f6bc1000000050607a20100000003cd93d70100000003cd93d7010000000295200c0100000004995e4001000000037306b001000000037306b001000000024caf20010000000024387601000000000000000,0x3b1b4da52800d8a68408200681003468d1100300000008080000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,127],⟨[0,1,2,3,5,7,9,23],[]⟩⟩,[(296,.height 7),(6360,.height 8),(46172,.vote 2 3),(38019,.vote 4 5),(2991,.vote 5 6),(3130,.vote 6 7),(3032,.slope 7 8)],0x100000004c210f38100000004c210f3810000000403a2f3810000000286c6f381000000050022d8010000000441b4d80100000002c4d8d80100000002c4d8d80100000002066ad80100000002066ad8010000000147fcd8010000000147fcd80100000000898ed80100000001dc130001000000011da50001000000011da5000100000000be6e000100000000be6e0001000000000000000,0xf68f64010200000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,159],⟨[0,1],[]⟩⟩,[(13672,.height 8),(28716,.vote 4 5),(10212,.vote 5 6),(25524,.vote 6 7),(6530,.wait 5 6 5),(10938,.nested 6 7),(4408,.successor 7)],0x10000000f672a14010000000dce7b2c410000000dab6eccc10000000c35cc448100000010d410bd210000000f67314cc10000000f17efaf810000000da24d274100000009046e75010000000a9d2495810000000838115b81000000076bbbc981000000069f663781000000069f66378100000005d310a58100000005d310a58100000005d3144f0100000005a3386b4100000002a1b6b40100000008933a67e100000004957bfcc100000004957c3e61000000021217200100000004ca1799810000000198b277010000000198b2ab81000000000000000,0x1a800000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,191],⟨[0,1],[]⟩⟩,[(15031,.height 8),(16571,.vote 4 5),(18602,.vote 5 6),(36912,.vote 6 7),(8589,.nested 6 7),(4295,.successor 7)],0x100000013703685c100000011c22c30c100000011c22c30c1000000101421dbc100000012a16338d1000000111db909f100000010bad8b1010000000f0cce5c010000000cb80d31c10000000d32f435010000000e661786c10000000cb80d31c10000000b0a02dcc10000000b0a02dcc1000000095bf887c1000000095bf887c100000008663ea58100000004ccb58f81000000039989160100000009994fa7c100000005ffd0a3e100000003997a7001000000026651a0010000000266554981000000000000000,0x1d30000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,31,223],⟨[0,1],[]⟩⟩,[(10578,.height 8),(32037,.vote 4 5),(13367,.vote 5 6),(38968,.vote 6 7),(5052,.wait 5 6 5)],0x10000000ccf65df010000000b933380810000000b7815ef810000000a570122010000000c0f6747c10000000af519de810000000ad9fc4d8100000009b8e7800100000007de9c6501000000074082c3010000000740848e0100000006a26aec010000000604514a010000000604514a01000000056637a801000000056637a80100000004c81e0601000000062ff75b81000000038beac20100000004e33b9701000000026ad6da01000000047fd6ce41000000025d472c01000000013c317901000000000000000,0x9000000000000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,2,31,31,255],⟨[0,1],[]⟩⟩,[(11315,.height 8),(25030,.vote 4 5),(20377,.vote 5 6),(43278,.vote 6 7)],0x10000000f2cb26c010000000de8f8e3010000000de8f8e3010000000ca53f5a010000000de8f8e3010000000ca53f5a010000000ca53f5a010000000b6185d1010000000a1dcc480100000008da12bf010000000b6185d1010000000a1dcc480100000008da12bf0100000008da12bf010000000796593601000000079659360100000006529fad01000000050ee6240100000003cb2c9b0100000006529fad0100000003cb2c9b0100000003cb2c9b010000000287731201000000000000000,0x32000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,2,31,34],⟨[0,1],[]⟩⟩,[(7436,.height 6),(17453,.height 7),(70102,.vote 4 5),(5009,.slope 6 7)],0x100000014d82e0301000000121019880100000012101988010000000f48050d0100000012147a23010000000f4c65a8010000000f4c65a8010000000c84512d0100000009b7dc17010000000853ce30010000000b1bf1510100000009b7e36a010000000853d583010000000853d5830100000006efc79c0100000006efc79c01000000058bb9b501000000042c13bc0100000002c80d28010000000858536a0100000006f44583010000000590379c010000000590379c01000000042c29b501000000042c29b50100000002c81bce01000000000000000,0xf4800000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,35],⟨[0,1],[]⟩⟩,[(7305,.height 6),(17448,.height 7),(70175,.vote 4 5),(5072,.slope 6 7)],0x100000014ae18160100000011e9e7b30100000011e9e7b3010000000f25b7500100000011fb2f87010000000f36ff24010000000f36ff24010000000c72cec101000000099d568a01000000083b3aaf010000000c618e4001000000099d5ddd01000000083b420201000000083b42020100000006d926270100000006d926270100000005770a4c0100000004263d980100000002c429100100000006ea8b470100000005886f6c0100000005886f6c010000000426539101000000042653910100000002c437b601000000000000000,0xf4800000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,39],⟨[0,1],[]⟩⟩,[(2915,.height 6),(20999,.height 7),(67044,.vote 4 5),(9042,.slope 6 7)],0x100000011aa1ab1010000000efdeb53010000000efdeb53010000000c51bbf50100000010540302010000000da7d3a4010000000da7d3a4010000000afba4460100000006f95d390100000005a3458a010000000afba44601000000084f74e80100000005a3458a0100000006f95d3901000000044d2ddb01000000044d2ddb0100000002f7162c010000000402470d0100000002ac2f5e0100000005585ebc010000000402470d010000000402470d0100000002ac2f5e01000000000000000,0xe0000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,43],⟨[0,1],[]⟩⟩,[(2864,.height 6),(20968,.height 7),(67116,.vote 4 5),(9052,.slope 6 7)],0x100000012e9a6e401000000103fd01c01000000103fd01c010000000d95f95401000000103fd01c010000000d95f954010000000d95f954010000000aec228c0100000008424bc401000000059874fc010000000aec228c0100000008424bc40100000006ed606001000000059874fc010000000443899801000000059874fc0100000002ee9e340100000003fec22c0100000002a9d6c8010000000553ad900100000003fec22c0100000002a9d6c801000000000000000,0x38000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,47],⟨[0,1],[]⟩⟩,[(784,.height 6),(22701,.height 7),(65556,.vote 4 5),(10959,.slope 6 7)],0x1000000117f8841010000000edf9efa010000000edf9efa010000000c3fb5b3010000000edf9efa010000000c3fb5b3010000000c3fb5b301000000099fcc6c0100000006ffe32501000000045ff9de010000000aefc4b901000000084fdb720100000005aff22b0100000005aff22b01000000031008e401000000045ff9de0100000001c010970100000003efd2ee01000000029fe1f40100000003efe8e701000000029ff09a01000000000000000,0x1c010000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,55],⟨[0,1],[]⟩⟩,[(1204,.height 6),(19760,.height 7),(69758,.vote 4 5),(9278,.slope 6 7)],0x10000000ebaf154010000000c632868010000000c632868010000000a0b5f7c010000000d8f0cde010000000b3743f2010000000b3743f20100000008df7b0601000000055bcda401000000042fe92e010000000a0b5f7c0100000007b3969001000000055bcda4010000000687b21a01000000042fe92e01000000030404b80100000001d82042010000000383ad62010000000257c8ec010000000383ad62010000000257c8ec01000000000000000,0x70020000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,63],⟨[0,1],[]⟩⟩,[(947,.height 6),(20370,.height 7),(68971,.vote 4 5),(9712,.slope 6 7)],0x10000001003ac9a010000000da1ca3b010000000da1ca3b010000000b3fe7dc010000000da1ca3b010000000b3fe7dc010000000b3fe7dc0100000008de057d01000000067c231e01000000041a40bf010000000b3fe7dc0100000008de057d01000000067c231e01000000067c231e01000000041a40bf01000000041a40bf0100000001b85e60010000000392c892010000000261db0c010000000261e9b201000000000000000,0x1c010000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,95],⟨[0,1],[]⟩⟩,[(6515,.height 7),(9434,.vote 3 4),(51407,.vote 4 5),(29532,.vote 5 6),(3112,.wait 5 6 5)],0x10000000793180b0100000006d058c70100000006aef0db01000000060d99830100000005f8b88f81000000054ada3f01000000053a26490100000004881afb010000000363f8c40100000003029c73010000000363eb800100000003028f2f0100000002a132de01000000023fd68d0100000001de7a3c0100000001de7a3c01000000017d1deb0100000002c57496010000000174ca920100000000c2c5e601000000000000000,0x3549018000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,127],⟨[0,1],[]⟩⟩,[(23349,.height 7),(76651,.vote 4 5)],0x1000000177c2ea70100000014e029780100000014e0297801000000124424490100000014e0297801000000124424490100000012442449010000000fa81f1a010000000d0c19eb010000000a7014bc0100000012442449010000000fa81f1a010000000d0c19eb010000000d0c19eb010000000a7014bc010000000a7014bc0100000007d40f8d0100000007d40f8d0100000005380a5e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,2,34],⟨[0,1],[]⟩⟩,[(4165,.height 3),(37487,.height 6),(8366,.vote 4 5),(16661,.gap 3 5),(16661,.nested 4 5),(16661,.successor 5)],0x100000026caa4df810000001fcf2080c1000000199a35cec1000000199a388de100000013c89f462100000014f28d1c41000000104add16c1000000104adeeb810000000f843e880100000006fb828a010000001fcf269b41000000199a3ef68100000014f28d1c410000000f84453ec10000000ba33379e10000000ba32ee60100000004a7ac5c01000000142bf36f810000000f84453ec10000000ba33379e100000006fb88084100000004a7b0058100000004a7ac5c01000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,1,7,2,35],⟨[0,1],[]⟩⟩,[(4166,.height 3),(37490,.height 6),(8359,.vote 4 5),(16662,.gap 3 5),(16662,.nested 4 5),(16662,.successor 5)],0x100000026cb7f61010000001fcfd48e81000000199ad17281000000199acbf44100000013c9138bc100000014f3007781000000104b3e2281000000104b3a79010000000f84a0300100000006fbae7c01000000209669f581000000199abf230100000014f30077810000000f8492c2810000000ba36efc410000000ba378240100000004a7c9a8010000000f8492c2810000000ba36efc4100000006fba37f8100000004a7c2550100000004a7c9a801000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,1,7,2,39],⟨[0,1],[]⟩⟩,[(1868,.height 3),(38748,.height 6),(4640,.vote 4 5),(1155,.successor 1),(19018,.gap 3 5),(16708,.nested 4 5),(17863,.successor 5)],0x1000000264ca63c010000001f6d177501000000198bc89201000000195a3b060100000013a5646a01000000149e965c010000001035a0b00100000010149537010000000f8f955d01000000070092ed01000000226d9e02c10000001b6d03c2c10000001501cec0010000001056ac29010000000bab9f8b010000000babb1da8100000004ab0c9e010000000babb1da8100000004ab0c9e0100000004ab1b4401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,43],⟨[0,1],[]⟩⟩,[(45707,.height 6),(15116,.vote 4 5),(26118,.nested 4 5),(13059,.successor 5)],0x10000002bc8be7a01000000247c9ff381000000201bc308810000001d30816d0100000022a9993c4100000020d68edb810000001c75b1f081000000198a7055010000000e984460010000000af233480100000026eb4d78010000001f9f2ef181000000185311a38100000018530f3281000000123e4c50410000000af2334801000000074c2230010000000af2284b81000000074c1add01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,47],⟨[0,1],[]⟩⟩,[(45730,.height 6),(15073,.vote 4 5),(26132,.nested 4 5),(13066,.successor 5)],0x10000002bce68ac01000000248154c901000000201fde0f010000001d3440e60100000022ae0dfb8100000020dace81010000001c7957c701000000198dba9e010000000e9a1920010000000af392d801000000276d038601000000201fefa30100000018563fd901000000198dc59a810000001240b1b7810000000af392d801000000074d0c9001000000074d1b3601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,55],⟨[0,1],[]⟩⟩,[(27295,.height 6),(6644,.wait 3 4 3),(46532,.nested 4 5),(19530,.successor 5)],0x10000001ce52b8101000000166e80d4810000000f775792810000000fd42d25010000000f639d4281000000124e27c3010000000b56fe81010000000c83beb101000000029f85c60100000000eeec8d0100000020eaa86281000000199e372601000000122e1ce68100000014beb775010000000e1e87d30100000004332fef4100000001bc511e01000000019fd53b01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,63],⟨[0,1],[]⟩⟩,[(28471,.height 6),(8024,.wait 3 4 3),(45846,.nested 4 5),(17660,.successor 5)],0x10000001d3621670100000016dbedea8100000010599571810000001056a944010000000f4b587dc100000011e41c8b810000000b61c412810000000c59f20201000000034c1ff70100000001459cef010000002434baf5010000001cad60be8100000014faf55e01000000155b41eb810000000ea3f0a80100000005961e9d01000000026a9c4201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,2],⟨[0,1],[]⟩⟩,[(5566,.height 6),(44621,.vote 0 1),(1185,.vote 2 3),(18740,.vote 4 5),(29650,.vote 5 6),(2,.successor 2),(49,.both 3 4),(80,.nested 4 5),(107,.nested 5 6)],0x100000004fe54c8d1000000045f0dc561000000045c265ce100000003be4cd12100000004ed587db10000000451826311000000044e9afa9100000003b242b2a1000000027cd695610000000273cefe81000000014a78ac810000000145e93451000000013fefd1d1000000013e62e141000000013e62e14100000001385dd20100000000185dea11000000001545cfa1000000000f36b551000000000c3a04110000000009293ca100000000079b5aa10000000003135a81000000000c0ff4e10000000007865311000000000489a1d100000000030287a100000000030287a1000000000000000,0x1c77bfaf5c30038003b83cff1defe7ae21d83dffffe3f7d6061819800,26⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,3,3,2],⟨[0,1],[]⟩⟩,[(16947,.height 7),(21359,.vote 4 5),(15808,.vote 5 6),(11741,.vote 6 7),(4530,.wait 3 4 3),(7588,.nested 4 5),(10035,.nested 5 6),(11992,.nested 6 7)],0x100000012abf739c100000010fb8a85c10000000f0d4997810000000e65f4fe210000000d6ff45b610000000d4a6f8f410000000ba2ca30c10000000b135c0d01000000096a07b98100000006a535088100000009c87c53e1000000084e72ab410000000703ac62010000000589a30a010000000589a176e100000003529506010000000a27247c61000000084e93a0c10000000703cd57810000000589be814100000004fbee200100000002c4df40a1000000061764f7e100000004fbdda54100000003b1175c0100000002c4d1850100000002c4cff1e1000000011b8702010000000c9490aec10000000b71e77bc1000000096a157521000000084e90064100000006a54005010000000589af32810000000352a00281000000061764f7e100000004fbdda54100000003b1175c0100000002c4d1850100000002c4cff1e1000000011b8702010000000703cb73c10000000589bcee21000000046e377f410000000352aaff0100000002c4ddad81000000011b91fe8100000003b115784100000002c4cff1e100000001a94a8301000000011b870201000000011b85bf81000000000000000,0x403c128d440000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,3,3],⟨[0,1],[]⟩⟩,[(16342,.height 7),(22632,.vote 4 5),(17463,.vote 5 6),(10637,.vote 6 7),(4369,.wait 3 4 3),(7317,.nested 4 5),(9677,.nested 5 6),(11564,.nested 6 7)],0x1000000115be3cc810000001060543ae10000000e83b74a610000000de25ff6510000000cf51017410000000cd0e81c010000000b386197010000000aae17fa8100000009140ac091000000066877b781000000096ef152310000000802801fe100000006c3685b410000000556f1706100000005570e0b31000000033432b40100000009ca6640910000000802b70e6100000006c3aa464100000005571f372100000004ce795de100000002ab96796100000005dfa033b100000004ce4d6be1000000038f40a3c100000002ab71da6100000002ab8e75310000000111663c010000000b09550ee1000000091413e85100000008029c0e0100000006687f0a81000000055724ee91000000033445038100000005dfa033b100000004ce4d6be1000000038f40a3c100000002ab71da6100000002ab8e75310000000111663c0100000006c3bc1ee100000005572e16510000000445b63c0100000003344c568100000002aba558910000000111788b81000000038f527c6100000002ab80b991000000019a08df4100000001115b3f8100000001117221c1000000000000000,0x100c094b08800000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,3,5],⟨[0,1],[]⟩⟩,[(11995,.height 7),(27670,.vote 4 5),(23770,.vote 5 6),(12453,.vote 6 7),(3119,.both 3 4),(4990,.nested 4 5),(6670,.nested 5 6),(9333,.both 6 7)],0x10000000c2617ce610000000b3c7f2fa10000000a79e64aa100000009ba948db10000000933d5f48100000008c69d9211000000081fd16011000000077bd4c241000000065c7f0f71000000047d85fda10000000639476dc1000000059ce278310000000474813e4100000003bdeb2ab100000003bdf45271000000023ec67a6100000006c8fbb931000000059cb799d100000004a8bfa02100000003bdc77161000000035e0f404100000001dee5d161000000042a92f7b1000000035e14aad1000000026a1cb12100000001deea54e100000001def37ca100000000bf929c2100000006bc093e01000000065c80cf2100000004c1bda181000000047d8a51c100000003bdfded01000000023ece2941000000035e2aa3d100000001defca46100000001df05cc2100000000bfa1422100000003bdcc67b1000000023ea68b6100000001deeac7b100000000bf8ba50100000001deef4b3100000000bf8f416100000000bf969461000000000000000,0x60000043331a99308000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,3,3,7],⟨[0,1],[]⟩⟩,[(11871,.height 7),(27263,.vote 4 5),(24745,.vote 5 6),(12257,.vote 6 7),(3087,.both 3 4),(4939,.nested 4 5),(6602,.nested 5 6),(9237,.both 6 7)],0x10000000c05e0c6610000000b1eb58e610000000a30c674d100000009a0c5e1910000000911aba19100000008af50d45100000007e35f50b10000000767f283c1000000064b92677100000004718c5da10000000628cca0a1000000058dfb88710000000468b1726100000003b3f50e9100000003b3f9a2710000000238c1ee6100000006b72d9041000000058dff1211000000049c8672c100000003b3f8014100000003552f1a4100000001d9f55d61000000041f93f8c100000003553247110000000263b9a7c100000001d9f802c100000001d9fc96a100000000bd911821000000064bb8f5010000000471ae234100000003b41693010000000238d91541000000035548401100000001da0a524100000001da0ee62100000000bd9fbe2100000003b409db910000000238cee8e100000001da0737b100000000bd99990100000001da09dd1100000000bd9bb6e100000000bd9f6061000000000000000,0x2004666353261000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,3,9],⟨[0,1],[]⟩⟩,[(10995,.height 7),(7233,.vote 3 4),(27404,.vote 4 5),(26074,.vote 5 6),(13133,.vote 6 7),(2688,.nested 4 5),(4838,.nested 5 6),(7636,.both 6 7)],0x10000000c971574010000000ba266dfc10000000aff54ba010000000a5f2a15c10000000a74f5f9a100000009932a4f81000000090763e6010000000802a6a18100000004f16fe14100000004e19f458100000005b1d3a5c10000000541b889e10000000511c086c1000000041164c3e100000002b0c8a5c10000000280daa98100000006640cafc100000005a5ceea0100000004f1a6dec100000003e94dd9a100000002962193810000000208b021610000000371251741000000031103b74100000002b0f497c10000000208b9492100000001305cd74100000000e0517a8100000006135e952100000005a1bba8410000000515f53ec1000000048160b7810000000240aad6010000000280cdeec100000001e09911a100000000c037b4810000000300f8b0810000000240b99a0100000000c03b6d01000000012064200100000000c042c001000000000000000,0x1800051666699934c3000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,3,11],⟨[0,1],[]⟩⟩,[(10875,.height 7),(6654,.vote 3 4),(26711,.vote 4 5),(28305,.vote 5 6),(11484,.vote 6 7),(10,.successor 2),(265,.both 3 4),(2895,.nested 4 5),(5006,.nested 5 6),(7796,.both 6 7)],0x10000000c4ba2be610000000b5e3fbfb10000000aad55b6f10000000a27fe066100000009f9306f31000000094f95ae91000000089bd71a1100000007c66dd8a100000004eb22192100000004b42d7b8100000005abb92751000000052bcb70b100000004ec2ee64100000003eb8577c100000002a9d6410100000002625f258100000006505bcfb1000000058c19eec100000004db845dc100000003d6c73081000000028c747b9100000001f5b770e1000000036a5affb1000000030a0ed9b1000000029a4e40c100000001f5c4c3010000000128f1c7e100000000d0f82e8100000005a338dd5100000004828d1ea1000000024144f00100000002818027c100000001e119038100000000c06ec8810000000301b51f91000000024140c52100000000c0675f010000000120b2b21100000000c0720721000000000000000,0x3048b999a664d31000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,3,3,13],⟨[0,1],[]⟩⟩,[(10251,.height 7),(6837,.vote 3 4),(27398,.vote 4 5),(28980,.vote 5 6),(12400,.vote 6 7),(2506,.nested 4 5),(4510,.nested 5 6),(7119,.both 6 7)],0x10000000bbab272110000000ad690ee410000000a438899e100000009b38f7251000000099a6cf77100000008cf62caa1000000086b056ea10000000777eb8ba1000000049bdd28f1000000048d1b90e100000005837a65f100000004e6b4634100000004a371336100000003cafa0f2100000002823c2791000000025589d121000000061213d61100000005468ceec100000004a3504b0100000003a5764e3100000002694c87c100000001e56d0a31000000038f20e03100000002dbe64eb10000000289c18c0100000001e57f59b1000000011bcabb3100000000d127a66100000004bdd301f100000004334cf2210000000219a49dc100000001c016ef3100000000b33a846100000002199d650100000000b32f950100000000b33e3b01000000000000000,0x60a1666b4cc19188000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,3,15],⟨[0,1],[]⟩⟩,[(10283,.height 7),(6802,.vote 3 4),(27412,.vote 4 5),(29190,.vote 5 6),(12135,.vote 6 7),(2513,.nested 4 5),(4524,.nested 5 6),(7141,.both 6 7)],0x10000000bc28176310000000adda7de010000000a452cb97100000009b687d6f1000000099aa3a2e100000008d676b7210000000853c40581000000077deea461000000049f9d41510000000490cda2a10000000587b8e51100000004ea7b51f100000004a703265100000003cdf3cbd1000000028443153100000002576b086100000006160304710000000549369e0100000004a71022b100000003a86bc201000000026b4f96c100000001e70203a10000000391d2359100000002de0e4fd1000000028bb3f6b100000001e6f44801000000011cb24d1100000000d1d1d2210000000436a75be1000000021b582c4100000001c1673e8100000000b3c76421000000021b512f8100000000b3c9640100000000b3be6781000000000000000,0x18a1666699832620000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,3,23],⟨[0,1],[]⟩⟩,[(9081,.height 7),(32474,.vote 4 5),(30927,.vote 5 6),(16687,.vote 6 7),(90,.successor 2),(2457,.both 3 4),(688,.nested 4 5),(2660,.nested 5 6),(4936,.both 6 7)],0x10000000a2255be61000000094897f03100000008ec7b70b1000000084961ed5100000007fbfa9e910000000771f458d10000000723007dd1000000068f8e4aa1000000067988cd4100000004cab0e90100000003bf39a3d10000000373d19f1100000002915915d10000000245ecbfc100000003fe3dec81000000029ade930100000004c19fc1910000000403292a010000000328140ed100000002912d1f210000000347a0fe7100000001ff091f410000000291476971000000023e7d600100000001636844d10000000117f34c2100000001ff13ea810000000101f02b0100000002f2c036c100000001c4e0680100000001796581010000000096fe3d010000000179449e410000000096e3ee010000000096ec90a1000000000000000,0x3a4005323261080000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,3,31],⟨[0,1],[]⟩⟩,[(2222,.height 6),(6668,.height 7),(5237,.vote 3 4),(34057,.vote 4 5),(32410,.vote 5 6),(13392,.vote 6 7),(2611,.nested 5 6),(3404,.both 6 7)],0x10000000a66bbb501000000098238c3010000000945f1970100000008b4f5908100000008abce6e0100000007d4362a0100000007a08b720100000006bc08800100000004c5450b41000000048bad2c01000000037e63b6a100000003210176a100000002f24bf7410000000294e9b7410000000294e9b741000000024d00e48100000004fd8b97810000000467b6a88100000003acf3fd4100000002f2315201000000027814cec100000001e4cbdc81000000023775f9c100000001da13b9c1000000017cb179c1000000011f4f39c1000000011f4f39c100000000c915738100000002306cd18100000000bad5fd8100000000bac0d681000000000000000,0x3105999a660ecc4000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,3,3,35],⟨[0,1],[]⟩⟩,[(5059,.height 6),(22821,.height 7),(34725,.vote 4 5),(9216,.wait 3 4 3),(15438,.nested 4 5),(7719,.successor 5),(5022,.slope 6 7)],0x100000017818d0e8100000015c7e4ce010000001356b903110000001206830e810000000fd2417a810000000f6596a1810000000d2f32e7410000000c647b26c10000000b76c330010000000634de7d01000000109f7b6f810000000e17cdc5810000000afd6e09810000000875c234410000000875af2d0100000003f40eea010000000f658ac8810000000c647147410000000a23a6158100000007e2d2d9010000000782a5a00100000003612c60010000000c6497bb010000000a23b035810000000782c3c88100000005a210174100000005a1fd10010000000240c840010000000c64aa0a810000000a23c62e810000000782d9c18100000005a22266c100000005a20f5f810000000240d6e6010000000782cde88100000005a218874100000003614d55810000000240de39010000000240cf0001000000000000000,0x1c006b400000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,3,39],⟨[0,1],[]⟩⟩,[(4707,.height 6),(22525,.height 7),(36138,.vote 4 5),(9240,.both 3 4),(14785,.nested 4 5),(7392,.successor 5),(5213,.slope 6 7)],0x100000016f5744bc1000000153b021c0100000012ef92cb1100000011bccdba410000000f685ee1c10000000ef950e1c10000000ce3ebace10000000c31d545210000000b211ac08100000005f4b9970100000011b404c7c10000000db76fa9410000000b59072561000000082c6fe121000000082c58fdc100000003bd27bd010000000ef93dfc410000000c31c585e100000009d359dbc100000007c29a2a810000000763f303810000000353621a010000000cdb0ccac100000009fa47ec41000000079bdf6861000000058b186421000000058b0180c10000000237a0800100000009fa47ec41000000058b186421000000058b0180c10000000237a08001000000058b08a4e10000000237a63681000000023793e701000000000000000,0x780035a0000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,3,43],⟨[0,1],[]⟩⟩,[(2130,.height 6),(24505,.height 7),(43594,.vote 4 5),(4083,.wait 3 4 3),(11600,.nested 4 5),(5800,.successor 5),(8288,.slope 6 7)],0x100000015b972414100000013c34775e1000000117e7dd1e10000000fd397fc1100000010390845010000000f292d8b010000000d375c23010000000bab0d0f01000000084252d29100000004aecc17010000000e9b4a16410000000b47c836210000000a1d9de5010000000702dcdd0100000005ae57cc41000000025ab3fe010000000dea55afe10000000b24b5ec110000000a7a4b7b0100000008263ab50100000005e7902e91000000037e1929010000000b6bada10100000008ed05922100000007c2e2940100000005d229ef01000000047da4de41000000025410c60100000007c2f88d0100000005d23c3e8100000002541f6c01000000037e192901000000025410c601000000000000000,0x1da70004da643000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,3,47],⟨[0,1],[]⟩⟩,[(2019,.height 6),(24062,.height 7),(45074,.vote 4 5),(3925,.both 3 4),(11118,.nested 4 5),(5559,.successor 5),(8242,.slope 6 7)],0x1000000153c41d2e10000001348e4d171000000111c3d27f10000000f7e3dd1910000000fe72f6b510000000ed32586910000000cf60387910000000b72f21521000000080a0a4aa10000000491876a010000000ec11914310000000b04ccc1810000000a3cde3ed100000006dcaacd610000000582a06c21000000024663cc010000000d91cb98710000000aecb667910000000a419e1c910000000806fc7a2100000005c3a67ea10000000370b56d010000000b5523793100000008be68f58100000007f67a72d100000005bbd8d0610000000461ce6f21000000024b239e0100000005bbd8d061000000024b239e01000000024b236f21000000000000000,0x6d380026d3218000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,3,3,55],⟨[0,1],[]⟩⟩,[(1327,.height 6),(20339,.height 7),(52081,.vote 4 5),(8373,.wait 3 4 3),(6699,.nested 4 5),(3349,.successor 5),(7831,.slope 6 7)],0x1000000101a073dd10000000e545c1c710000000dc2c5cd210000000c831516910000000a98c106e100000009f408c0c100000008d492aa4100000007e7fcde810000000896a9a22100000003cfe51a010000000b3bb4e3f10000000896c78a6100000005dc11f1c100000003cffebc8100000005dbfd927100000001c3e609010000000a3c43ee6100000008b3374f9100000006242af9c1000000051e22498100000006d2d23f21000000031210e901000000083066a60100000006d2f0276100000004183a8ec100000003122a8b81000000051e296171000000020c150a01000000051e1711f1000000020c066401000000020c0c10c1000000000000000,0x3d000000e6800000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,3,63],⟨[0,1],[]⟩⟩,[(826,.height 6),(18764,.height 7),(10534,.vote 3 4),(60451,.vote 4 5),(456,.vote 5 6),(8969,.slope 6 7)],0x10000000eee5749810000000cbdddd7810000000dae264b010000000ba5a11e810000000c80c4f9010000000a504b87010000000a504b8701000000081fd2150100000005ef58a30100000003bedf3101000000094d33670100000007b36a9e0100000005ef58a30100000003bedf310100000003bedf3101000000018e65bf0100000008c1e5c80100000007a9a90f0100000006916c560100000005792f9d010000000460f2e4010000000348b62b0100000006916c560100000005792f9d010000000460f2e4010000000348b62b010000000348b62b0100000002307972010000000230797201000000000000000,0x3ddae00000019b4c86000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,3,67],⟨[0,1],[]⟩⟩,[(23047,.height 7),(6307,.gap 3 6),(28171,.nested 4 5),(29335,.nested 5 6),(13141,.successor 6)],0x10000001600855aa100000016806c46210000001059dbe52100000010d9c2d0a10000000f58ce89410000001216cb66010000000bf03b05010000000d2493c981000000058c6fe5a1000000034024908100000010dd67bcc10000000c29dda8810000000d37f073c10000000938d8388100000002c2c98001000000013aa7c2010000001c604d414100000015add91bc1000000171e5d9fa100000011205b53210000000848f0d0c1000000052456ba2100000015c5a3324100000010064e6e0100000011577c2dc10000000c4c9942810000000487a4e5810000000236d36c0100000014e80a60210000000f50fff0a1000000108e0886010000000bab6fef810000000422eb11a100000001e63ec2810000000f54a4dcc10000000ab0b9ce810000000bce6b9fc100000007def26a810000000168e3b201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,71],⟨[0,1],[]⟩⟩,[(22356,.height 7),(6138,.gap 3 6),(28416,.nested 4 5),(29389,.nested 5 6),(13701,.successor 6)],0x10000001596e62b61000000163cbb2c210000000ff1d8b2a10000001097adb3610000000f0887b1a100000011f0b15ec10000000ba5cee5410000000cfb3ff401000000054d92c1e100000003105d1e8100000010b884fd010000000c0182d9010000000d2c250b010000000924bef50100000002937e91010000000115f2c9010000001b685bbe8100000014dad8fec10000001657de31a10000001079f77fe100000007bfd37f4100000004be2a1c6100000015007a2c810000000f6102c18100000010bed051010000000bcef4f401000000042213eb8100000001ef3e3a010000000f35e9bc610000000ba8a5d301000000040a2276e100000001dc16a9810000000aaee8b80100000007f0788001000000015f381c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,75],⟨[0,1],[]⟩⟩,[(22365,.height 7),(7744,.gap 3 6),(27220,.nested 4 5),(28391,.nested 5 6),(14281,.successor 6)],0x100000015f5dd1521000000169c56e1610000001007ea6ac100000010f620c7210000000e3da97d610000001154de03410000000b082e1cc10000000c8c36a90100000005a9b492a100000002fae7f4810000001109cd18010000000c502920010000000c98c5fe0100000008bcb0c60100000002dce1300100000001048656010000001b975afe8100000015187a9541000000157598c7610000000fd4471e21000000081ab9c2c10000000491a3cba10000001527e349010000000f959502010000000fecd08d010000000b381106010000000470f8740100000001ce91f80100000010073e4c410000000b4d359f0100000001d92444810000000b6863a101000000079aed1601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,79],⟨[0,1],[]⟩⟩,[(22016,.height 7),(7597,.gap 3 6),(27386,.nested 4 5),(28458,.nested 5 6),(14543,.successor 6)],0x100000015bd5e7f410000001676fe07410000000fd4c8350100000010d19a7f410000000e1d4ce20100000011480745010000000ae90435010000000c7bfdd4010000000586d36f4100000002e3eaf20100000010f3b322810000000c388752010000000c9819df8100000008b648260100000002c22fb10100000000f2a4b3010000001b1013a58100000014a34da281000000151a51c6410000000f86e5da4100000007c9c19c8100000004600e024100000014bbc8b9810000000f393a6e010000000fa73863810000000afe042f0100000004341dd70100000001ab9bc6010000000b4fab810100000001d46f6f0100000007a6cca301000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,3,3,87],⟨[0,1],[]⟩⟩,[(18929,.height 7),(5770,.gap 3 6),(29620,.nested 4 5),(29185,.nested 5 6),(16496,.successor 6)],0x1000000137fac58e100000014deabb1a10000000de58cba210000000f448c12e10000000cdaf8674100000010e32094c100000009ea019d410000000bee15b40100000004104cd5610000000203fff281000000104705d0010000000b71337d010000000cf2b9560100000008c1fbc10100000001c58ed7010000000060809701000000165a5b66a100000010881256e1000000121a20ab810000000cecec59c100000004e38037610000000298c6cce1000000115ecd59010000000c50d195010000000d8050e501000000091769df01000000024ab96a81000000008b37a601000000038775186100000001889a9781000000014a297c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,95],⟨[0,1],[]⟩⟩,[(19598,.height 7),(6093,.gap 3 6),(28749,.nested 4 5),(29298,.nested 5 6),(16261,.successor 6)],0x1000000142d06b441000000156cbd04810000000e8be850010000000fcb9ea0410000000d53e08d41000000112ff21bc10000000a4f1d67410000000c3d262e81000000048961d7c100000002578e540100000010313e40410000000b716318810000000caeda7541000000089d51c48100000001f1acc901000000007a4063010000001772358d41000000117f01fa0100000012d1e5f5410000000d60db4e4100000005989ad3810000000321d662c100000011b0e0b3410000000c9ef05c810000000d8a528a410000000926b4aa81000000027b0faf0100000000bef1d60100000001c2867901000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,99],⟨[0,1],[]⟩⟩,[(24219,.height 7),(7334,.gap 3 6),(32628,.nested 4 5),(26102,.nested 5 6),(9718,.successor 6)],0x100000013e0544e0100000013e585a6810000000e715073810000000e7681cc010000000d7bac8a410000000fafbf01810000000a3b89ce810000000b128ef90100000003987a170100000001d82ee80100000013c8f46b010000000e59ece7010000000f932673010000000af5f2c101000000037bdddf0100000001bb8b5d010000001d6556d1010000001665c7e6810000001765cb73810000001138105b010000000866aa118100000004dc9a2a010000001a7e1cb401000000138b7fff01000000159325c8010000000f725ce5010000000619c2ca81000000033dc0fe0100000011c5bde3010000000c650bce010000000dac9ac901000000091dbc860100000001a3a7a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,3,3,103],⟨[0,1],[]⟩⟩,[(19885,.height 7),(6236,.gap 3 6),(28432,.nested 4 5),(29302,.nested 5 6),(16145,.successor 6)],0x10000001472fa6b4100000015a4ebf3c10000000ecf34b4c10000001001263d410000000d839ed781000000114c5590810000000a769e51810000000c5af9ae0100000004b99ad041000000027841e90100000010340688010000000b7aba74010000000c9bce5c010000000894ec1c010000000208224c010000000087279c0100000017c4c9140100000011c4164d810000001300cfd8810000000db286e60100000005c2b0c0810000000315f50101000000120c3570010000000cf5fc4c010000000e016f1801000000099d9fc80100000002c98a040100000000d60128010000000abb44c80100000007f19d78010000000164d3a801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,107],⟨[0,1],[]⟩⟩,[(46320,.height 7),(17789,.nested 4 5),(9696,.nested 4 6),(14231,.nested 5 6),(11964,.successor 6)],0x10000002ce8f87cc10000002a3c69e7c1000000253b1371c1000000228e84dcc100000027d1b144210000002665784ca1000000216421d6a10000001eb79341a10000001332bac6c10000000f5bc92ba10000002665825ec10000001eb79b7f010000002146dc3f410000001998f9a5410000000f5bcdbf810000000b84db3a0100000026655004210000001eb7724c210000002146c3d5410000001998e448810000000f5bb6dc210000000b84c8ea810000002146c8b7410000001998e88e410000001998e9c6c10000001332aedfe10000000b84cc940100000007adddb8010000000b84d2124100000007ade16181000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,111],⟨[0,1],[]⟩⟩,[(23562,.height 7),(6672,.gap 3 6),(27207,.nested 4 5),(29484,.nested 5 6),(13075,.successor 6)],0x1000000169fb9e28100000017092d1fc100000010f20c2941000000115b7f66810000000fa965f1e10000001257849cc10000000c4063a6410000000d68ba1381000000060023f401000000038b25010100000010adcc3cc10000000c142693810000000cd7d666c100000008fd13ed8100000002e0db410100000001478efb010000001da34c05c100000016d7582a8100000017d35d60c100000011c64cb581000000093f70740100000005ac2b5f010000001629a500c10000001071b9358100000011432bfbc10000000c4a2360810000000501e19f010000000258122a010000000799ff0c81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,3,119],⟨[0,1],[]⟩⟩,[(19843,.height 7),(5704,.gap 3 6),(28236,.nested 4 5),(29948,.nested 5 6),(16269,.successor 6)],0x100000014941a088100000015ce035c810000000eeac3c2810000001024ad16810000000e017dbe0100000011bbb316010000000ad8737c010000000cb58e280100000004d2008a8100000002a9444c010000000fc7bc5d010000000b259594010000000c7d735d01000000087e7dec0100000001e14802010000000080930a0100000017cde49f0100000011cb76bb01000000135ed6e4010000000dff9a580100000005c69af301000000034121400100000011418fff010000000c465198010000000d6e67ef0100000009165ae00100000002979d410100000000cc818401000000014662b001000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,3,3,127],⟨[0,1],[]⟩⟩,[(20332,.height 7),(6546,.gap 3 6),(27424,.nested 4 5),(29514,.nested 5 6),(16184,.successor 6)],0x10000001514b9e3c100000016354d9f410000000f5999c881000000108951dbc10000000de3091c81000000119ac13f810000000ace31c0810000000caa0dd20100000005315a54c100000002c8a6f7010000000ff8b01a010000000b5b99b4010000000c362ebc01000000085460ac0100000002216ce8010000000090c48c010000001894fc0741000000127f5f3fc1000000138a2ddc810000000e13d665c1000000065425b0c10000000381d14f0100000011eebd7e010000000ce80614010000000d58fa1801000000090d8b040100000002da97400100000000ed59b801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,5,2],⟨[0,1],[]⟩⟩,[(10367,.height 7),(927,.vote 3 4),(29355,.vote 4 5),(21358,.vote 5 6),(17585,.vote 6 7),(2477,.both 3 4),(3963,.nested 4 5),(6168,.both 5 6),(7800,.both 6 7)],0x10000000a7ac273e1000000097047a2b1000000092e23df71000000085d7adc7100000007f238dcf1000000075860e051000000071fafefd1000000065f81c3a1000000056d90f22100000003e370300100000005c2c299a100000004ef7b0ea100000003ea5f90b1000000033d8ec681000000033d935a6100000001ff820401000000055b4df44100000004c616b321000000038f2e2171000000031b107a4100000002d5ee4cb1000000019ec06a8100000002fdc0c421000000019ec8ddc1000000019ecd71a100000000b3b07d01000000069e77c46100000005edd531b10000000534e0a9f1000000042fc6add10000000390bfcfa100000002f8a73ca100000001c85eb901000000034dd8e42100000002d46997a100000001cf4e19b1000000017c558e01000000017c5a21e10000000098210a0100000003206d06f100000001c85cb1a1000000017c54a3a100000000981ca50100000001a4256a7100000000982367a10000000098271121000000000000000,0x1c001a5938486a060c000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,5,3],⟨[0,1],[]⟩⟩,[(10017,.height 7),(1124,.vote 3 4),(29441,.vote 4 5),(21771,.vote 5 6),(18393,.vote 6 7),(2337,.both 3 4),(3739,.nested 4 5),(5819,.both 5 6),(7359,.both 6 7)],0x10000000a1596342100000009325e025100000008f3f74711000000082bea807100000007c2c56f11000000072adf049100000006f5626411000000063950c821000000054e4eb35100000003d3b38b8100000005a6bce4b100000004db50192100000003da43ee610000000330749ce100000003307930c100000001fda0330100000005319b6d81000000049fe956d1000000037340832100000002fef4505100000002c1211dd100000001982aa7d100000002f16fd531000000019839b9a100000001983e4d8100000000b70ab061000000059f28907100000004f43a66c100000003f32eeae1000000035d2606a100000002cda94a0100000001ae937a61000000032285bf6100000002b630080100000001b523dd410000000166d9e3f10000000166de77d1000000008f8ad24100000002fdd486e100000001ae858fe10000000166ce3c61000000008f7dd5e1000000019719f031000000008f89e421000000008f8d8da1000000000000000,0x70001a5938486a460600000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,3,5,5],⟨[0,1],[]⟩⟩,[(10890,.height 7),(14527,.vote 1 2),(22761,.vote 4 5),(17769,.vote 5 6),(11586,.vote 6 7),(2882,.both 3 4),(4611,.nested 4 5),(7178,.both 5 6),(7795,.nested 6 7)],0x10000000ae8c3f08100000009e755ca810000000a1c794e8100000008fdaf9c81000000097d0e4ee100000007b2d59ee100000007e061c6e100000006ea8ed28100000005e0f99bc100000004265e89c100000005cec2a1b1000000052fdd2fa100000003e50162e1000000037543fda1000000037548918100000002133252c100000005835344d1000000052fef7d4100000003e31487a10000000375533e51000000031ccd2d4100000001bab6a651000000031cb7128100000001baa43ab100000001baa8ce9100000000b118ea0100000006a6fcbc8100000005e0bf7f8100000004c371a9e100000004262b2a8100000003752268c1000000021313cbc1000000031c9271a100000001ba85b4a100000001ba8a488100000000b1007ec100000003e2fac18100000003753dc3e10000000257efee41000000021329ae4100000001baa12be100000000b112ce4100000001ba8ec04100000000b10411c100000000b107bb41000000000000000,0x40cd86a6a80000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,5,7],⟨[0,1],[]⟩⟩,[(8993,.height 7),(1876,.vote 3 4),(31299,.vote 4 5),(24373,.vote 5 6),(18941,.vote 6 7),(1762,.both 3 4),(2819,.nested 4 5),(4388,.both 5 6),(5549,.both 6 7)],0x1000000096d9d0641000000088d6acc61000000087998d97100000007c84424410000000770393bc100000006c2fb04a100000006b1fdeb4100000005fafac62100000005208fe5b100000003d9e5d1210000000540285d0100000004964957f100000003c77353c1000000033590f9810000000335958d61000000022508d1e100000004b5ac32b10000000424292d11000000032a4341a100000002a95cea51000000028f4e8451000000019acc3c8100000002a957ef51000000019ac77511000000019acc08f100000000dc679b2100000003e871ea3100000002895c59a1000000021d2546c10000000144aeffc1000000021d1e6ff1000000010e8df5b1000000010e928991000000006c399ba1000000026da849810000000144af86c1000000010e9541b1000000006c3bc8810000000144ab8ac1000000006c37f5c1000000006c3b9f41000000000000000,0x800600015199c130d4b2a180000000001000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,5,9],⟨[0,1],[]⟩⟩,[(7471,.height 7),(7297,.vote 3 4),(31859,.vote 4 5),(27889,.vote 5 6),(16822,.vote 6 7),(1427,.nested 4 5),(2991,.both 5 6),(4243,.both 6 7)],0x100000008d21d77e1000000080cdd4a510000000809de22c10000000779861ca1000000073c1907d1000000066e911bc1000000066bff8c21000000058e9cf48100000003c1996f510000000391db87810000000445fc401100000003a1fd747100000003a6766f7100000002f98b8161000000023cc16db100000001fb2b41010000000395fdce410000000382674f0100000002ecfc9fb1000000027bf4562100000001f7a2a2d1000000017cc7d711000000021d26beb1000000017cc63831000000011dfbde7100000000ca8d6ce1000000034755e77100000002df14b1d100000002dc832231000000026467410100000001323340e10000000146ce28d100000000ff29f1310000000066106741000000017749b8d10000000132360b4100000000661272610000000066112681000000000000000,0x3880800009b5cebb69999366424684101c020300200001e00000000000004008000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,3,5,11],⟨[0,1],[]⟩⟩,[(7953,.height 7),(7057,.vote 3 4),(32716,.vote 4 5),(26531,.vote 5 6),(17470,.vote 6 7),(1363,.nested 4 5),(2857,.both 5 6),(4053,.both 6 7)],0x1000000097076f921000000089caf32b10000000896fb8991000000080d75426100000007bd7a570100000006f71847c100000006e398d3410000000609cf0a81000000043a14503100000003f51d1e8100000004a124d47100000003ed21d5910000000408c80851000000034c3f2f610000000297eb5ed10000000241e879010000000449ee48a100000003a03f24810000000342ea79310000000299e050d10000000236bea3b100000001a622bdf1000000024afc665100000001a61e5b41000000015743361100000000f0349c2100000002be2b89310000000248fc9a0100000001247f4a2100000001382a33f100000000f3bba91100000000617f40c100000001247ed7c1000000006180c8a100000000617d4681000000000000000,0x1e000032b33b4ac934c00d00102040100200600001000004000000000080000000000100000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,5,13],⟨[0,1],[]⟩⟩,[(6288,.height 7),(28680,.vote 1 2),(6514,.vote 3 4),(24970,.vote 4 5),(16109,.vote 5 6),(8835,.vote 6 7),(1418,.nested 4 5),(2971,.both 5 6),(4215,.both 6 7)],0x100000007466f68d100000006a2ec894100000006a2e50441000000062889be210000000695da3c21000000052e0cdc21000000053d383be10000000481bbdc0100000002d831a71100000002c933da81000000037c4b8a5100000002f675a95100000002cc08cef1000000025265b2c10000000196d01ff10000000176183401000000032e8b7f01000000031b1a7fc100000002904aed8100000002269b5021000000017d527911000000012921249100000001b8594431000000012935dc7100000000baca60b1000000008858556100000002d7aabbb100000002605a868100000001302ada6100000000fd88dd5100000000656789410000000174c05b51000000013023eac100000000655bc7e100000000656c5b01000000000000000,0x3041676d699a9a686010068000200000006004268492200000000000000c0032b33a49966403410404040000020080000000,9⟩,
  ⟨⟨[0,0,1,1,7,3,5,15],⟨[0,1],[]⟩⟩,[(7280,.height 7),(6771,.vote 3 4),(32519,.vote 4 5),(29124,.vote 5 6),(16909,.vote 6 7),(1219,.nested 4 5),(2555,.both 5 6),(3624,.both 6 7)],0x100000008b06f258100000007ee3e52b100000007ebae4ff1000000076388ce21000000071833521100000006568f122100000006545cc6a1000000058ccc84e100000003e951382100000003a6d26aa10000000440b84ef1000000039aef702100000003a931bf01000000030b07c8b10000000269c57d61000000021808dee100000003e91ff281000000034c90755100000002fb809961000000025f844611000000020c7a92d100000001858a1a91000000021b6454c1000000018589536100000001416af08100000000e0708101000000020b0a80e1000000010580e7a100000000d9ee8631000000005727dce1000000010592ea410000000057312de10000000057308e81000000000000000,0xf0009dae70edaaccad321236081830304060e00000001000001020000000040000000000800000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,3,5,23],⟨[0,1],[]⟩⟩,[(5102,.height 7),(24783,.vote 1 2),(1470,.vote 3 4),(25929,.vote 4 5),(23581,.vote 5 6),(14527,.vote 6 7),(1176,.wait 3 4 3),(1198,.both 5 6),(2233,.both 6 7)],0x100000005ee7f83c10000000562343221000000056d2913310000000501ffaab10000000525f4ce3100000004454f0a31000000044eb338d100000003d9ae3f8100000003cf92289100000002e5909f61000000025e006691000000020108bf0100000001a9037f0100000001622e09b10000000269f6554100000001a4c440a100000002aed830d10000000263b0a1f100000001bfd124d1000000016f9fbf3100000001e11f72110000000134ee85310000000162214c5100000000b7a714510000000134f3344100000000ad8e8ca100000001701f3c6100000000dce4f98100000000b811f5b10000000049a7276100000000b7fd59f1000000004996aac100000000499a6a01000000000000000,0xdc2800002ce4c0d4e0d4400100c000000000000000004040026460000000000000000003010000b326064c18400000000000000002000000000,9⟩,
  ⟨⟨[0,0,1,1,7,3,5,31],⟨[0,1],[]⟩⟩,[(5153,.height 7),(7865,.vote 3 4),(28590,.vote 4 5),(33905,.vote 5 6),(23748,.vote 6 7),(37,.both 5 6),(702,.both 6 7)],0x100000006cff347d1000000063c997fe1000000064281216100000005adc15c2100000005a9acffe100000005159643c100000005188a14810000000483a2792100000003d17a2541000000035983962100000003c4b7e9a10000000330fd927100000003382c22d100000002a75b424100000002a75b4241000000022c70e26100000003065222a1000000028626cbd1000000020583f2a1000000018530c5b1000000018530c5b100000001062fab01000000027e326561000000017f823361000000017f8233610000000101a402c10000000054978de1000000002928dce1000000000245d421000000000000000,0x3e301d9cb49841701c403800e300000000020000040000000000100000000000000080000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,5,35],⟨[0,1],[]⟩⟩,[(2560,.height 6),(23522,.height 7),(41061,.vote 4 5),(8288,.both 3 4),(13260,.nested 4 5),(4973,.successor 5),(6337,.slope 6 7)],0x100000015211d1b01000000133573a3010000000f49185a810000000fb8c849810000000d4bfe21010000000d98cfa8010000000b4ee6fb010000000ac0071001000000098c433b0100000004c8bf28010000000ef11eff010000000c7c22820100000009da69ee010000000753fc198100000007540e6901000000032a7125010000000b4ee971010000000b4eef90810000000754b8af010000000754b9ea01000000071f81a801000000035a8928010000000a0f60ef0100000005e5c6198100000005e5d8690100000002bac6b8010000000b879c634100000008f2d9940100000006d2e0550100000004f8aaa30100000004f8bcf28100000001fd17260100000004f8adb68100000001fd0af60100000001fd199c01000000000000000,0xf40000d680000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,5,39],⟨[0,1],[]⟩⟩,[(561,.height 6),(23947,.height 7),(38508,.vote 4 5),(1270,.successor 1),(8191,.both 3 4),(13106,.nested 4 5),(6185,.successor 5),(8233,.slope 6 7)],0x1000000128d6339a100000011147696510000000eae5ba8a10000000dcc932db10000000c6ef418f10000000ba0d2eeb10000000a14c5c5b100000008f4dac76100000007f50fa991000000035804a0010000000e0390e3f10000000a6332dda1000000085424ab81000000056ec82231000000056ebefa710000000175e837010000000ac001c9110000000a898734b100000006d1b9ccb100000006ad67fc6100000006a9360c910000000307c4310100000009175940a1000000051e87b331000000051e7e8b71000000022140f60100000008d84359a100000004e9f572b100000004e9ec4af100000001f7325c0100000004e9e3d7b100000001f72b996100000001f7244661000000000000000,0x7c00031a000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,5,43],⟨[0,1],[]⟩⟩,[(947,.height 6),(21241,.height 7),(12269,.vote 3 4),(44793,.vote 4 5),(1358,.vote 5 6),(7396,.nested 4 5),(3698,.successor 5),(8298,.slope 6 7)],0x100000012e9f29301000000110dd840010000000f6fd4b3810000000e77c410010000000e7a3d9b810000000ced7d01010000000bb0161f0100000009d3fbcc0100000005b1fa300100000003a0f962010000000be4fc9a0100000009d2556f01000000087350980100000005b1fa300100000003a0f96201000000018ff894010000000af2111a010000000ad6caae01000000080f1cbd01000000073b82d1010000000422019c01000000031981350100000008425cdb01000000052a8203010000000319813501000000021100ce01000000073b82d101000000052a820301000000021100ce01000000021100ce01000000000000000,0xf74e0000cda90c00000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,3,5,47],⟨[0,1],[]⟩⟩,[(1165,.height 6),(20877,.height 7),(12266,.vote 3 4),(45158,.vote 4 5),(1495,.vote 5 6),(7347,.nested 4 5),(3674,.successor 5),(8019,.slope 6 7)],0x100000012ec74aa0100000011137e2c410000000f626b79410000000e82e09b210000000e81fbb9610000000cf7da33c10000000bbc86534100000009e38fd58100000005c882028100000003bafb19010000000c8ef3f44100000009e36c20e100000008dcae2a6100000005c86b1f2100000003baec730100000001ad6933010000000ae1577c410000000ac7f42821000000080199e041000000072f650281000000041b18cf810000000314538601000000083603d8410000000521c38c21000000031444e001000000020d8340010000000521c38c21000000020d834001000000020d7f9681000000000000000,0x3dd3800019b4c86000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,5,55],⟨[0,1],[]⟩⟩,[(939,.height 6),(19910,.height 7),(58596,.vote 4 5),(1300,.both 1 2),(6979,.wait 3 4 3),(5583,.nested 4 5),(6694,.slope 6 7)],0x10000000eb8ee25410000000cc70641610000000c910d01910000000af5798ab10000000a32109321000000088e8d5f4100000008d375c0c1000000071eb6fd8100000007e59d60e100000003b5339b010000000bedf71321000000095a4db421000000070437aa4100000004f4a62b8100000006599b569100000002a02b3201000000092786f28100000007e0010cb100000005bdfd42c100000004e3a042810000000684e868e1000000032ee0660100000007f998bc21000000046e52f68100000005d348219100000002f439c0010000000443f4591100000001b4c3860100000001b4ccc141000000000000000,0x1e8000006340000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,5,63],⟨[0,1],[]⟩⟩,[(2112,.height 6),(15128,.height 7),(10064,.vote 3 4),(59809,.vote 4 5),(6378,.vote 5 6),(6508,.slope 6 7)],0x10000000ed41ea4010000000ce6e11c010000000ce6e11c010000000b899b0c010000000bc6f22c0100000009d9b4a40100000009d9b4a40100000007ec771c0100000005ff3994010000000411fc0c01000000090c660c0100000007af1ffc0100000005ff3994010000000411fc0c010000000411fc0c010000000224be840100000007b4f6200100000006be575c0100000005c7b8980100000004d119d40100000003da7b100100000002e3dc4c0100000004d119d40100000002e3dc4c0100000002e3dc4c0100000001ed3d880100000001ed3d8801000000000000000,0x7ba7000003364860000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,5,69],⟨[0,1],[]⟩⟩,[(1820,.height 3),(30568,.height 7),(4620,.successor 2),(12006,.gap 3 6),(11061,.nested 4 5),(23183,.both 5 6),(16742,.successor 6)],0x100000018bfe37f8100000016254dfe710000001b43499a71000000172c56fcf1000000120e71b6310000000ff711132100000012d364ad010000000fb4a1a4c100000010ff0fcae10000000a4d06a2010000000ff711ccc10000000fb4a28cd100000009c8da31410000000944b16eb10000000a4d07b87100000004a2a292610000001950e234e100000015a1ee37c100000011083785a10000000de81a3dd10000000de814bf9100000007b9d255f10000000de81b544100000007b9d7d1e100000007b9d33e010000000317214c0100000011083785a10000000de81a3dd100000009d13edfe100000007b9d6e9d100000007b9d255f1000000031720926100000007b9d7d1e1000000031724f5810000000317214c01000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,1,7,3,5,71],⟨[0,1],[]⟩⟩,[(1863,.height 3),(30566,.height 7),(4602,.successor 2),(11971,.gap 3 6),(11068,.nested 4 5),(23197,.both 5 6),(16732,.successor 6)],0x100000018c5bde71100000016298c9fa10000001b4a406af10000001731f647110000001212128d510000000ffa5867e100000012d8aad7310000000fb8c855310000001101df28b10000000a4eb092010000000ffa58b4c10000000fb8c8b55100000009cb1d16c1000000094772e2510000000a4eb1055100000004a37013210000001a6bc872c100000015a5367ff1000000118dc017210000000dea3ab3b10000000dea24bab100000007baf7d5e10000000dea3b270100000007bb0a858100000007baf836010000000317967c010000000dea3ab3b100000007bb0a256100000007baf7d5e10000000317962f2100000007bb0a85810000000317a522010000000317967c01000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,1,7,3,5,77],⟨[0,1],[]⟩⟩,[(32365,.height 7),(7912,.vote 4 5),(457,.vote 4 6),(14573,.nested 4 5),(30544,.both 5 6),(14149,.successor 6)],0x10000001e4f644e810000001b59e2ae410000001e8be98fa100000019c15ecf610000001c3e3b0ec10000001948b96e810000001c82c3502100000017b8388fe100000010492e07810000000d925b690100000010b16e00c1000000104931ed010000000e14c3ab010000000dac8797410000000824954581000000061b6f06010000001c82eff62100000017b85dc4e100000017c434eca100000013a60ab0410000000d926cc6010000000a2dd18d010000000d92729e410000000a2dd66be1000000061b7de801000000041253f0010000000e42ca2e210000000b8161f4e1000000041253b4010000000412579981000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,3,5,79],⟨[0,1],[]⟩⟩,[(32380,.height 7),(7934,.vote 4 5),(394,.vote 4 6),(14579,.nested 4 5),(30557,.both 5 6),(14156,.successor 6)],0x10000001e54248ef10000001b5e470dc10000001e907555d100000019c55470110000001c3f878c910000001949aa0b610000001c870d551100000017bbec6f51000000104b4294210000000d94027a0100000010b3873131000000104b3fcd810000000e12d12fc10000000daa89cc110000000825a373e1000000061c3b73210000001c86e40bb100000017bbca0781000000187419c8a100000013a8ffc4710000000d93f26bb10000000a2ef5b4610000000d93ee41c10000000a2ef23c21000000061c2db0010000000412c920010000000b836ea7810000000412c83d210000000412c57681000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,5,87],⟨[0,1],[]⟩⟩,[(30295,.height 7),(1604,.vote 4 6),(5936,.successor 2),(13447,.gap 3 6),(10015,.nested 4 5),(21855,.both 5 6),(16848,.successor 6)],0x10000001781093961000000153db5cbd1000000197b912c6100000015be631c710000001151136a910000000f3acfa201000000116f8f18c10000000e9cf8cc010000001087f0f7e10000000a04c734010000000f3ad943a10000000e9d04d6110000000937eb332100000008737f74110000000a04d5a67100000004822f5361000000195857c94100000014c338092100000010c4e12f610000000d4878d4d10000000d86707a9100000007838fcef10000000d48874741000000074e7e6f8100000007839bd9010000000301718a0100000007838fcef1000000030167e8610000000301718a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,5,95],⟨[0,1],[]⟩⟩,[(28801,.height 7),(5875,.vote 4 5),(16097,.vote 4 6),(11168,.nested 4 5),(26009,.both 5 6),(12049,.successor 6)],0x10000001aae55089100000017fce6dae10000001aecc541f100000016abec23f100000018f1f6fa41000000161d9d1ec1000000190d7b85d100000014cca267d10000000efa59fe010000000c7b4a97010000000eaa6a3d110000000e5a8ddd610000000ccb2080f10000000c7b442141000000077d295cc1000000059ddfa0a1000000190d5e73f100000014ab7b50310000001508178fa100000010c74349f10000000c7b3f48f1000000095c70acc10000000b639c7c0100000008bca22001000000059dd5f00100000003be8ea00100000003be9850a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,5,103],⟨[0,1],[]⟩⟩,[(36964,.height 7),(2543,.successor 1),(19754,.gap 3 6),(15803,.nested 4 5),(3755,.successor 5),(7726,.both 5 6),(13456,.successor 6)],0x10000001e8decea410000001ba1d7b7e10000001e816b8d8100000019c800ec41000000148bca71610000001216d660a10000001482e482210000001117ba266100000011a940c9e100000008d49a64610000001a1bf32c0100000018489f2d010000000fff7b77810000000eb7a40ea10000000eb7a98ce1000000069f67d7c10000001c4c4bb9610000001792e0138100000011915d8c010000000e26322ba10000000eb7baa3e1000000069f767dc100000013de6416c10000000b09be32a10000000b09c2c681000000046a4696010000000b09d08221000000046a519281000000046a553c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,5,111],⟨[0,1],[]⟩⟩,[(37726,.height 7),(10729,.vote 4 5),(22373,.nested 4 5),(767,.successor 5),(19412,.both 5 6),(8993,.successor 6)],0x10000002365b46bc1000000200d24dec100000020a3ca8b410000001c211e3b01000000206b3eac210000001ced05b4010000001d83ab60810000001900ff10410000000fa09de6810000000c807ebbc10000001ced0e7c210000001901063fa100000018c232700100000014d62a33810000000c8082b9a1000000096062c2810000001d838be0210000001900e54a210000001a636f928100000015e0c8fc810000000c80706a210000000960541c8100000014d61cd6410000000fa09615e10000000960574e0100000006403a340100000006403ddd81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,5,119],⟨[0,1],[]⟩⟩,[(32771,.height 7),(13984,.vote 4 5),(6244,.successor 2),(19508,.gap 3 6),(7943,.nested 4 5),(597,.successor 5),(6287,.both 5 6),(12666,.successor 6)],0x10000001bf2e7dc510000001953136ac100000018ade40cd100000015bda54831000000120efead61000000105a68b4f10000000fd0cee0710000000de78241b10000001170ec253100000008b874967100000015f2e63ba1000000138f83ee910000000c8c389d210000000a1952db110000000e88cb9671000000068a55506100000019139a10b1000000154e439b910000000fbabf69d10000000d1ec7bd410000000e88dcad71000000068a63f661000000111fabd94100000008c28340810000000ae6a44c01000000045c41b801000000045c41b801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,5,127],⟨[0,1],[]⟩⟩,[(16905,.height 7),(15086,.vote 5 6),(4683,.wait 3 4 3),(28618,.nested 4 5),(26658,.both 5 6),(8050,.successor 6)],0x10000000d1e0145a10000000c4baa8e610000000c7ee83b610000000a7510334100000009c605b3e10000000960499bc100000009938748c1000000081c3bd841000000024e606e81000000011aa542c10000000c3d1fe5c10000000a6680e0410000000951b59e61000000080da33081000000023fc7c6c1000000010c03464100000012764257210000000f766802a10000000e52e775610000000be599b8810000000563b3a52100000002f7fe8a410000000e13710e5100000009eafc7801000000041d210e4100000001faafea01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,3,7,2],⟨[0,1],[]⟩⟩,[(13739,.height 7),(24425,.vote 4 5),(18041,.vote 5 6),(15451,.vote 6 7),(3636,.both 3 4),(5818,.nested 4 5),(9056,.both 5 6),(9835,.nested 6 7)],0x10000000eadd56cc10000000d22b71f410000000bf10b04810000000b57cc79c10000000a9fa089e10000000a4314e181000000093d13a60100000008b9b82b01000000076aa1b1e1000000053c3ccd0100000007f2099031000000068b462bc100000005768f0401000000045ce13d81000000045cd815c1000000029e213681000000068b433a01000000045cdec96100000003ed26bec1000000022e71b80100000003ed299a01000000022e741961000000022e6af1a100000000df63800100000009e1322cc100000008c5c59f41000000076a8cb9c10000000655d52181000000053c2a2b01000000045cc571e1000000029e124d0100000004e42d503100000003ed1babc100000002d8648401000000022e687d81000000022e5f55c100000000df5a3681000000045cd0fb01000000029e1b8781000000022e63e9a100000000df5de001000000022e664b0100000000df5fc78100000000df587481000000000000000,0x6028b320800000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,7,3],⟨[0,1],[]⟩⟩,[(12656,.height 7),(27257,.vote 4 5),(17552,.vote 5 6),(16423,.vote 6 7),(3350,.both 3 4),(5360,.nested 4 5),(8342,.both 5 6),(9060,.nested 6 7)],0x10000000d03fb63410000000c199e0a010000000b0006bca10000000a72e0d0e100000009c926c5510000000973ed6da10000000882904fe1000000080995d88100000006d4f979c100000004d28e0f410000000751ca4df100000006074941e10000000508558c210000000404d988e10000000404d988e100000002694d59c100000006072052810000000404b76c11000000039de2ff41000000020259a6b1000000039dfae74100000002026d92b100000002026d92b100000000cdc3c8010000000814cb220100000006d4efcce100000005d5fc69a100000004d286b8810000000404cc3dc1000000026942b74100000004819d11f1000000039dfde9e1000000029f0a342100000002027014e100000002027014e100000000cdc5c9c10000000404bb8ac10000000269355b4100000002025dc56100000000cdb723c1000000020271b16100000000cdc713c100000000cdc713c1000000000000000,0xfa0354ce4a90000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,7,5],⟨[0,1],[]⟩⟩,[(9868,.height 7),(762,.vote 3 4),(31685,.vote 4 5),(21700,.vote 5 6),(16611,.vote 6 7),(2485,.both 3 4),(3977,.nested 4 5),(6190,.both 5 6),(6722,.nested 6 7)],0x10000000a143b3261000000092897ec910000000938088c71000000085c580bb100000007cb72c721000000071e5f7291000000072b9b6951000000066400bc6100000005714569f100000003e5f9dc41000000057a442a1100000004ebbce54100000003adc3a101000000033fb9ad31000000033fa2c9d10000000200aa29c100000004c2c02ee1000000031d91bfe100000002d7fb8e51000000019fd8e0f100000002f8c3a0a1000000019fe9f401000000019fd310a100000000b403fc0100000005b3f4a0710000000532461db10000000401897b510000000393f0cc6100000002fb3777f100000001c9ede84100000002cfb0f141000000017dafb731000000017d98d3d10000000098a231c1000000031c0e6f9100000001ca0a3721000000017da1fb910000000098a984c1000000019e66a3b10000000098b72da10000000098a4de21000000000000000,0x301464e121a818300000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,3,7,7],⟨[0,1],[]⟩⟩,[(9369,.height 7),(1415,.vote 3 4),(31530,.vote 4 5),(22676,.vote 5 6),(18216,.vote 6 7),(2154,.both 3 4),(3447,.nested 4 5),(5366,.both 5 6),(5827,.nested 6 7)],0x100000009d2bddb8100000008ef2923c1000000089b4db721000000083196a8010000000796180b3100000006fd944ae100000006b5b3a4a10000000644b58701000000055af9a42100000003ed00ce410000000573b8e6b100000004e419823100000003bc3121c100000003458238c10000000345747d210000000219a6ee410000000486dbfe4100000002edb8ca5100000002bd0a810100000001a2cf983100000002ed9ee63100000001a2c983f100000001a2bbc85100000000caacc40100000004a18d3601000000031a02770100000002959cf621000000018cfa824100000002902dd061000000014ad24ec1000000014ac4932100000000844d664100000002d27e5021000000018d1a4441000000014adb768100000000845fb5c100000001878f09c100000000845ad8c100000000844fdc41000000000000000,0x180a358486a5030000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,7,9],⟨[0,1],[]⟩⟩,[(7227,.height 7),(7848,.vote 3 4),(32388,.vote 4 5),(25275,.vote 5 6),(20529,.vote 6 7),(1109,.nested 4 5),(2325,.both 5 6),(3299,.both 6 7)],0x100000008d84b70e100000008165991b100000007f1546161000000076591c6e1000000072fe954b1000000066d70a3010000000653cc1f610000000596bdde410000000407bbd59100000003ba0a0ec10000000445efa8f1000000039ddab5b100000003c9a4bbf1000000031a9fd54100000002883a5271000000022ca8a4c10000000334239ba10000000253d809c1000000021c59d171000000018d5a6f21000000021e628931000000018d47c1e10000000158148b7100000000eea2f6e10000000286ba8251000000023b934c110000000221eec87100000001dc3202c100000000ee212a2100000000fe15cee100000000c66263a1000000004f62b70100000000ee09ddc1000000004f5bbc21000000004f526581000000000000000,0x1e90860020354ccee92a640681040180100400c000007000000000000001000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,7,11],⟨[0,1],[]⟩⟩,[(7377,.height 7),(7224,.vote 3 4),(33341,.vote 4 5),(26393,.vote 5 6),(19240,.vote 6 7),(1058,.nested 4 5),(2218,.both 5 6),(3147,.both 6 7)],0x1000000090073b6e10000000839a03981000000081ae1371100000007987ff2c10000000754c44881000000069dfb9de1000000067848d2c100000005c35b99610000000438e9d27100000003e0fb0021000000046675c50100000003b84dfc9100000003e2128b41000000032d4ca2e100000002af720811000000024a46f5e10000000337d4a051000000025af32c31000000022ef102910000000196af9461000000022edddb710000000196a041e10000000171ae75f100000000ff4723e100000002213b7c7100000001c63f09e100000000e325948100000000f260e2d100000000bd3e8c61000000004bb8ae2100000000e314ff81000000004bb43841000000004bac8f01000000000000000,0x1f4c20396ccee4ac952006c08180c0c00801801c0000000800000600000000002000000000000040000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,3,7,13],⟨[0,1],[]⟩⟩,[(7157,.height 7),(6977,.vote 3 4),(33564,.vote 4 5),(26689,.vote 5 6),(20190,.vote 6 7),(893,.nested 4 5),(1873,.both 5 6),(2657,.both 6 7)],0x100000008d5248eb10000000812b48c4100000007fc7956e1000000077369f761000000073a3a5431000000067a28dc210000000670aeb2a100000005b22efb01000000044a9693f100000003e5c74f0100000004565eb87100000003a8c8865100000003c0dcc3510000000318dce90100000002c93ae91100000002593ef481000000030757c741000000023f8e99710000000227b56de1000000018c92c2e10000000227819791000000018c694aa10000000187d34bd1000000010caaa7a100000001b7aec051000000017f845c8100000000bfc75821000000009fbb3471000000003fe9a54100000000bfc76cc1000000003ff40da1000000003fdf5181000000000000000,0x7ee78407d6d67725a4a9003702070030070101c00c00000000300000070004000000000030000000000006000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,3,7,15],⟨[0,1],[]⟩⟩,[(6965,.height 7),(6856,.vote 3 4),(33726,.vote 4 5),(27027,.vote 5 6),(20074,.vote 6 7),(882,.nested 4 5),(1848,.both 5 6),(2622,.both 6 7)],0x10000000897bed3a100000007daab77a100000007c2e1e0a1000000073e510f0100000007031dfd81000000064b238b010000000636bfe5010000000588965f4100000004288441e100000003c7d4aec1000000043736c641000000038eac21a100000003a671be8100000003036a9a4100000002b1df7921000000024628e54100000002f4a7b5610000000230e4fbb10000000217e4e4e10000000181a148c10000000217fd80e10000000181b4f8c1000000017a46bf610000000103892ac1000000017a71b44100000000bd392e81000000009db79471000000003f168fc100000000bd2e0501000000003f0c0f01000000003f15e701000000000000000,0x7d901e5b58772564a900370207018070101c0600000000c00000180000000000180000000000018000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,7,23],⟨[0,1],[]⟩⟩,[(5610,.height 7),(11682,.vote 3 4),(32009,.vote 4 5),(27703,.vote 5 6),(21032,.vote 6 7),(501,.wait 3 4 3),(511,.both 5 6),(951,.both 6 7)],0x1000000072a8bb501000000068c761e91000000068829c5d1000000060270b70100000005d72ca12100000005469dd371000000054477a71100000004b672582100000004073c3d010000000389cf3a0100000003b25ac4510000000328744c510000000302f100910000000282774871000000029a9318c1000000023c81568100000002f05b7bc100000001c3b080a1000000019bc43961000000014d5e062100000002827f2571000000017537b0b1000000014d4d7ae1000000010e96f961000000009cbef241000000005e0a4de1000000004e5a4da1000000001f5363c1000000004e6e78e1000000001f638661000000001f5b40c1000000000000000,0x3fe0907e5eccc01fe1b00ff47e5e937c03f000bfd1f84b07fa4fe5f49bf001f8003f0007e000000058000003800000000003000000000000060000020000000000,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1],[2]⟩⟩,[(3395,.vote 3 4),(34576,.vote 4 5),(26070,.vote 5 6),(10949,.vote 6 7),(4364,.both 5 6),(7980,.wait 6 7 6),(12666,.late 2 8)],0x10000000dcc92e9410000000c6b5fa1010000000b9653a1c10000000b16696d810000000b2b2800b10000000ac1e92c0100000009ecdd2cc1000000096cf2f88100000006ceb95a810000000648a81081000000054e989101000000047385bca100000004795c7c4100000003aa6e728100000003aa6e728100000003245d288100000005ce28b80100000004305caec1000000037dad3741000000029e3fa161000000029e567201000000019233de01000000019233de01000000010c2294010000000324405481000000010c180081000000010c105381000000000000000,0x2040400002000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2],[3]⟩⟩,[(4782,.vote 3 4),(34733,.vote 4 5),(25986,.vote 5 6),(11126,.vote 6 7),(4079,.both 5 6),(7458,.wait 6 7 6),(11836,.late 3 8)],0x10000000c0474a4710000000b1c2f15610000000ae67428610000000a6fb7b1b10000000a0d5f34a100000009464827c100000008cec17c61000000065c69262100000005df27b82100000004f56214410000000428b2ded1000000042e25c3f1000000036ccf61e1000000036ccf61e100000002ef8df3e100000005b1ea5c2100000003ea28f8f100000003431b4091000000027255ea7100000002724726010000000177c44a010000000177c44a0100000000fa82dc0100000002ef9f242100000000fa883be100000000fa8eac61000000000000000,0x2020100002020000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3],[5]⟩⟩,[(545,.height 6),(1407,.vote 2 3),(3609,.vote 3 4),(36606,.vote 4 5),(29542,.vote 5 6),(12059,.vote 6 7),(2974,.both 5 6),(5033,.both 6 7),(8225,.late 5 8)],0x100000008eb79cfe10000000807a7d0f100000007ef4f3d61000000071d62cbd1000000078f4eaa7100000006ab7cab8100000004ade2e5d100000004877b11610000000346399ef10000000312df8a0100000002a07033a10000000289e14bb10000000289e14bb1000000024e4ea2a10000000436ce051100000002e5423c31000000026efcdee100000001e31edab100000001d333f251000000011c8e2251000000011c8e225100000000cbd0a4a1000000022409238100000000b6ad596100000000b6ae70c1000000000000000,0x2000004c9890d306000418004099000041800484900000200000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3,5],[7]⟩⟩,[(14098,.vote 2 3),(10394,.vote 3 4),(30088,.vote 4 5),(23369,.vote 5 6),(9669,.vote 6 7),(2083,.both 5 6),(3880,.both 6 7),(6420,.late 7 8)],0x100000006871f152100000005c286ed710000000542c2fe61000000053a004f8100000004f5ed4e6100000003849b71210000000364bb87a100000002919cb1f1000000025c0f05d1000000020045a9f100000001f369aa6100000001f369aa6100000001c3384fe10000000333561f9100000002220bb6b100000001d542eb51000000016a02d0510000000173824c8100000000e22b448100000000e22b448100000000a1a87901000000017fc21ca1000000007fe75de1000000007ff360e1000000000000000,0xc0000a61a9309003008c0210030a61804404008700000800000,9⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3,5,7],[9]⟩⟩,[(2683,.height 7),(14869,.vote 3 4),(29157,.vote 4 5),(28752,.vote 5 6),(21246,.vote 6 7),(191,.both 5 6),(665,.both 6 7),(2438,.late 9 8)],0x1000000059af20b01000000050908f35100000005083b4ef10000000477eb9da100000003568f74f1000000034e7db4410000000379b86af100000002f5e16fc10000000328ce26d1000000029d8e905100000002529b37d1000000022243d04100000002826c2361000000019d30e1410000000177b7350100000001193c676100000002595be911000000017fdc2551000000015a6279110000000101c56aa100000000492d7461000000001eb8fb01000000000bbb7e61000000000000000,0x3fc4200007ebd937d531b50037f0d807f87e9960ff0fc4b07fc1fd7d937e03f001f800fc0000002,13⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3,5,7,9],[11]⟩⟩,[(2616,.height 7),(14125,.vote 3 4),(29354,.vote 4 5),(29249,.vote 5 6),(21400,.vote 6 7),(97,.both 5 6),(642,.both 6 7),(2516,.late 11 8)],0x100000005100db00100000004e8f8a4e1000000047e9367a1000000035b176a8100000003556789210000000385cd8ea100000002fea21d51000000033470fc1100000002a5f15e81000000025898278100000002298873610000000271d461d10000000191a02bb1000000016af39031000000010f895e81000000025cf9b6210000000182bad5a1000000015c0e3a2100000001039eb341000000004a8b6f6100000000224b0ce10000000005f555a1000000000000000,0x7f8890001faf64df54c6d400dfc2c03fe47f5f64df80fe080bfc6e20,13⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3,5,7,9,11],[13]⟩⟩,[(104313,.height 7),(775531,.vote 3 4),(1438048,.vote 4 5),(1442047,.vote 5 6),(1063876,.vote 6 7),(2090,.both 5 6),(27416,.both 6 7),(146679,.late 13 8)],0x1000000f8796e5381000000dcaeef1741000000a180862d61000000a4102c4fc1000000ab275bb3a100000092d146cc810000009612290b81000000834db6c6c100000071b069db810000006afe1bd141000000761b2324c10000004c7049162100000043a1a2a081000000336d2faf810000007459ce0de10000004b2f5573810000004260aefde1000000326c6cc7010000000ccae5fac100000006254243410000000080617441000000000000000,0x1ff1249008007f5ec9be94c6ca006ffcfd240ffc8febe937e03f002,13⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3,5,7,9,11,13],[15]⟩⟩,[(760,.height 7),(18096,.vote 3 4),(27907,.vote 4 5),(27771,.vote 5 6),(20630,.vote 6 7),(109,.both 5 6),(577,.both 6 7),(4148,.late 15 8)],0x1000000044cf3796100000002e7553cf10000000330c4ff81000000032d57562100000002be0f0ee100000002d287a3b1000000028a6ea191000000020ae962910000000212294a0100000002447113410000000185af47a10000000145eca8210000000107a3afe1000000022d01f3510000000174f230d100000001352f915100000000fa3f9da100000000420626a1000000001daa0ec10000000006b20921000000000000000,0x7fc22484206a61800fd7b26fb298d941037fe47f5f49bf02,13⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3,5,7,9,11,13,15],[23]⟩⟩,[(4702,.vote 3 4),(36333,.vote 4 5),(30730,.vote 5 6),(19473,.vote 6 7),(924,.both 5 6),(1722,.both 6 7),(6114,.late 23 8)],0x1000000041d8d5e2100000003b2006bc100000002b467d56100000002519850f10000000254aa0c2100000001f4bb3f6100000002b0b124e1000000023de63041000000028297eae100000001ac80f021000000020a7be2e1000000017411ed4100000001bbf0f3a1000000011e9bf661000000017c96e92100000001028df24100000000aa5695010000000038ca4bc10000000038c1fd81000000000000000,0xfc1c3018353326d0c9148e64d698352649901bd6ccde9692d2006,9⟩,
  ⟨⟨[0,0,1,1,7,3,7,31],⟨[0,1,2,3,5,7,9,11,13,15,23],[]⟩⟩,[(5913,.height 7),(35559,.vote 4 5),(33258,.vote 5 6),(23971,.vote 6 7),(385,.both 5 6),(914,.both 6 7)],0x100000003c4c83121000000041b373f11000000037fca4181000000038c317a1100000002f0c47c8100000002f0c47c81000000026782d1610000000284f5998100000001ea1cbfb100000001ea1cbfb100000001512fee81000000023e031ca100000001aefd57a100000001aefd57a10000000121e39b41000000005f1d5f610000000023bb9ae10000000017a629a1000000000000000,0x7f819faf666,11⟩,
  ⟨⟨[0,0,1,1,7,3,7,35],⟨[0,1],[]⟩⟩,[(4310,.height 6),(22610,.height 7),(36527,.vote 4 5),(9134,.both 3 4),(14615,.nested 4 5),(7308,.successor 5),(5496,.slope 6 7)],0x1000000172f3125c10000001579d48a6100000012b83077910000001188f471010000000f57ed7d110000000f317e50f10000000cbe41ce710000000c0e389d110000000acf75952100000005b2436e010000001047a8ee210000000d5e05ad010000000aa2a434c100000007e3512c1100000007e343707100000003811a34010000000c0e2cb18100000007abfbc541000000074e5b61210000000349b6840100000009dceb7901000000057ac44211000000057ab6867100000002311a94010000000cb536f56100000009dceb790100000007857558f1000000057ac44211000000057ab6867100000002311a9401000000057ab8568100000002311c07410000000231110ac1000000000000000,0x3c0d68000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,7,39],⟨[0,1],[]⟩⟩,[(4144,.height 6),(22424,.height 7),(37245,.vote 4 5),(9015,.both 3 4),(14425,.nested 4 5),(7212,.successor 5),(5534,.slope 6 7)],0x100000016e16d58b10000001531c7c721000000126dfa5351000000114e1aad610000000f246208010000000efe74dd210000000c936e67a10000000be5b4ab110000000a9b865f11000000058f6a880100000011057220210000000d21bdb3610000000ad217e32100000007b9505e1100000007b9397ab10000000365b19a010000000be5ad63d1000000079229b6e10000000735d4c511000000033e9cb80100000009bc0c19610000000568828e1100000005686baab10000000229c7940100000009bc0c19610000000568828e1100000005686baab10000000229c7940100000005687b46d10000000229d410e10000000229c1c161000000000000000,0x7c0d68000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,3,7,43],⟨[0,1],[]⟩⟩,[(1765,.height 6),(22207,.height 7),(11307,.vote 3 4),(44511,.vote 4 5),(7991,.nested 4 5),(3995,.successor 5),(8224,.slope 6 7)],0x100000014a1865001000000129f225a41000000110f1331010000000fb7f42421000000100e437a610000000e61999fc10000000d0ab133410000000b084d3d8100000006913cba810000000455b479010000000d440430210000000acee495c1000000098b694e4100000006915572a10000000455c31f01000000021a3734010000000b621b0c2100000007d03dc4810000000476f6e0810000000359383e0100000008b49ebbc10000000594d937a1000000035946e401000000023b84980100000007d07cf0610000000594eb8721000000023b933e01000000023b8f9481000000000000000,0x3b4e04d24300000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,7,47],⟨[0,1],[]⟩⟩,[(2023,.height 6),(21788,.height 7),(11706,.vote 3 4),(44679,.vote 4 5),(7937,.nested 4 5),(3969,.successor 5),(7898,.slope 6 7)],0x100000014b26eed0100000012b384dbc1000000112618bf010000000fd81abb6100000010196a17a10000000e6fa97a410000000d1b03aac10000000b1c19998100000006acaca7810000000474f9d8010000000de3dd25c10000000af072ac410000000a002779a100000006ac9eebe10000000474eb3201000000023d3c0c010000000b632f896100000007c305fa81000000046f709b810000000353955f0100000008b336a041000000058b3a72e1000000035386b9010000000237af2601000000058b3a72e10000000237af26010000000237b2cf81000000000000000,0xed3819a486000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,7,55],⟨[0,1],[]⟩⟩,[(934,.height 6),(19800,.height 7),(53966,.vote 4 5),(8236,.both 3 4),(6104,.nested 4 5),(3052,.successor 5),(7907,.slope 6 7)],0x10000000fef451d810000000e325cb9410000000d00bf6b410000000be26ec4c100000009e881cbc10000000947671ec100000008417292c100000007702c72810000000818de9341000000037c705b010000000a7f46f2110000000818d366010000000553a172c1000000037c66c68100000005765986e100000001828d85010000000865fe69c100000004f0ad82810000000696510e4100000002f6d44101000000069645e10100000002f6caac8100000004f0bd6ce100000001f9e2d60100000004f0bd6ce100000001f9e2d60100000001f9e7e781000000000000000,0x7a00e6000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,7,63],⟨[0,1],[]⟩⟩,[(774,.height 6),(18452,.height 7),(10783,.vote 3 4),(61152,.vote 4 5),(8839,.slope 6 7)],0x10000000f9a9e12010000000d748ea4010000000d748ea4010000000b47d101810000000c400d97010000000a19fe29010000000a19fe290100000007f3eebb0100000005cddf4d0100000003a7cfdf0100000009286fc801000000079ca0e08100000005cddf4d0100000003a7cfdf0100000003a7cfdf010000000181c071010000000785360101000000055f269301000000044c1edc010000000339172501000000055f2693010000000339172501000000033917250100000002260f6e0100000002260f6e01000000000000000,0x1eece00cd24400000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,7,71],⟨[0,1],[]⟩⟩,[(28731,.height 7),(5413,.vote 4 5),(3982,.successor 2),(12375,.gap 3 6),(11191,.nested 4 5),(21952,.both 5 6),(16357,.successor 6)],0x100000018498228810000001603a3d2c100000013df29a161000000163db16f4100000011fccbd4c1000000107b72c2810000000e570373610000000f7555fda10000000f366cf301000000093839a8010000000eaae081810000000e8d12aa210000000922af570100000008deed8dc10000000938454201000000042618900100000014e676d3610000000de524a8410000000c72554a0100000006ea260e810000000cfce343c1000000075d9c5ea100000006ea2fb98100000002c40bc4010000000de53aa1410000000845f201a100000006ea385e0100000002c412ae01000000075daeae21000000032071548100000002c41a6a01000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,3,7,79],⟨[0,1],[]⟩⟩,[(28972,.height 7),(15421,.vote 4 5),(2555,.vote 4 6),(13045,.nested 4 5),(27341,.both 5 6),(12666,.successor 6)],0x10000001cff282f710000001a590f82c10000001976519e71000000187417fb510000001b0e40e401000000188688bc8100000017a3cad83100000016a19135110000000e9431dda10000000c261f72010000000ef18d3a310000000e943bec010000000d15b297c10000000cb8614991000000074a1d2961000000057796632100000016a17c9241000000123923b3b10000000c2615d0b1000000091c8f8fe10000000c2624e641000000091c9c21e100000005778e220100000003a5096c010000000aef1323c100000003a503072100000003a50d1581000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,7,87],⟨[0,1],[]⟩⟩,[(24338,.height 7),(208,.vote 4 5),(2985,.vote 5 6),(2340,.successor 2),(10609,.both 3 4),(18618,.nested 4 5),(27953,.both 5 6),(12949,.successor 6)],0x1000000143ad06621000000129bb3e54100000011ce688191000000144dd1eeb10000000e90262c010000000d845bd1510000000cb70de3f10000000df4b945e10000000e0037c72100000008e8df5de10000000d727605510000000debbdc2e1000000085b22bab10000000852f9e9d1000000087c3a820100000003d17feca100000012747efc310000000c03b62d810000000b749a7de1000000065d3fa0010000000bfdb1838100000006d2c15ba1000000065d314501000000028baf0e01000000065d3b4211000000028bb70ba1000000028bab8fa1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,7,95],⟨[0,1],[]⟩⟩,[(24223,.height 7),(17718,.vote 4 5),(16658,.vote 5 6),(9393,.nested 4 5),(21875,.both 5 6),(10133,.successor 6)],0x1000000194ba8a1810000001707d125b1000000162987b4b10000001535988051000000178cea96810000001574b7410100000014966dd00100000013a27e9ba10000000c98c80d510000000b05ae28a10000000be87251210000000bcf3f919100000009d760674100000009942feef1000000064c63399100000004b94954e100000012fdc187110000000f38c209b10000000a7f70295100000007df93c711000000099445ad61000000075931b18100000004b95aba0100000003263c7c01000000032639bce1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,3,7,103],⟨[0,1],[]⟩⟩,[(36090,.height 7),(10724,.vote 4 5),(1899,.successor 1),(18995,.gap 3 6),(15196,.nested 4 5),(7598,.successor 5),(9497,.successor 6)],0x10000001e6d5e5e810000001be13a20810000001942decc8100000018f16e690100000013513fe3010000001277f0c88100000010c51f4e81000000108ed1f08100000010fb7b5281000000087dbbd4810000001a8900ca010000001759d24401000000104664ae010000000e26f125010000000e26f12501000000065e4bf5010000001759f6e3010000000edc28bf010000000e27023c01000000065e5a9b01000000131b0fd1010000000a9d41ad010000000a9d41ad01000000043ee712010000000a9d41ad01000000043ee71201000000043ee71201000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,7,3,7,111],⟨[0,1],[]⟩⟩,[(37658,.height 7),(30064,.vote 4 5),(21519,.nested 4 5),(10759,.successor 5)],0x10000002378ee048100000021114252c10000001d75cada410000001b0e1f28810000001f907da6e10000001e0fafd3410000001a74385ac1000000180c8ca9010000000f07d8d4010000000c064654810000001e0fd81bc1000000180cad9e810000001a0db8bb01000000140a8e3dc10000000c0658a4010000000904c27b01000000180c8ca901000000150afa29810000000c064654810000000904b3d501000000140a8e3dc10000000f07ea39210000000904c27b0100000006032c5201000000060328a881000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,1,7,3,7,119],⟨[0,1],[]⟩⟩,[(31846,.height 7),(22295,.vote 4 5),(3822,.successor 1),(17834,.gap 3 6),(10191,.nested 4 5),(5095,.successor 5),(8917,.successor 6)],0x100000019328ffe8100000016eb7342c100000016eb97e1c1000000156cd9662100000010f0def3e10000000ef2951a410000000ef2a769c10000000df38033010000000ff1bffa8100000007f8de288100000015c82a796100000014802479a10000000cf48b56e10000000b8815f2a10000000d4990c80100000005fab45a01000000147fffdaa10000000ccffa12810000000d497fb10100000005faa5b401000000109bf8074100000008d39f228100000009f72c960100000003fc783c0100000003fc783c01000000000000000,0x800000,4⟩,
  ⟨⟨[0,0,1,1,7,3,7,127],⟨[0,1],[]⟩⟩,[(29104,.height 7),(70896,.vote 4 5)],0x10000001d460c90010000001a056080010000001a0560800100000016c4b470010000001a0560800100000016c4b4700100000016c4b47001000000138408600100000010435c50010000000d02b04001000000138408600100000010435c500100000010435c50010000000d02b040010000000d02b0400100000009c2043001000000138408600100000010435c50010000000d02b0400100000009c20430010000000d02b0400100000009c204300100000009c20430010000000681582001000000000000000,0x200000000000000,4⟩,
  ⟨⟨[0,0,1,1,7,3,9,2],⟨[0,1],[]⟩⟩,[(10365,.height 7),(1550,.vote 3 4),(24628,.vote 4 5),(20410,.vote 5 6),(30288,.vote 6 7),(382,.successor 3),(1981,.nested 4 5),(4151,.both 5 6),(6245,.both 6 7)],0x10000000b244544b10000000a106ba61100000009c85c0d1100000008b8ea789100000009befcba8100000008c18e458100000008797eac81000000076a0c51410000000584de7f9100000004bb0868c1000000059a521c110000000516ab6ba10000000489a1df0100000003f1409c1100000003638d56110000000299b5b1c100000005055682210000000435aaca1100000004234d4071000000035ab26ff100000001f88c89e100000002683e49e100000001f8a19f810000000106034e21000000058333170100000004f25b1f71000000041ddb990100000004267f65f10000000351ff18c100000001efd2ee2100000001a8fe7e61000000027c2577810000000204a1814100000001d84b7b0100000001623858c100000000d48512c1000000008daf158100000002369a9ab100000001a8f1d841000000008da0536100000000d489ca41000000008db13181000000000000000,0x7810010000e2e9101800000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,3,9,3],⟨[0,1],[]⟩⟩,[(9830,.height 7),(5495,.vote 3 4),(26314,.vote 4 5),(21059,.vote 5 6),(25484,.vote 6 7),(354,.successor 3),(1835,.nested 4 5),(3845,.both 5 6),(5784,.both 6 7)],0x10000000b111cefa10000000a2360347100000009d58137e100000009224f14f1000000094894c8d100000008574841810000000814891fe100000007128cd021000000054aa1c031000000048915ed61000000055166331100000004ed4c20b1000000044e3e61e100000003c7a66f81000000034466c9110000000282dee52100000004c22f79f100000003f9ef8e2100000003ec362e61000000032bd2563100000001e3c79f610000000247f69d4100000001e3dc8ae100000000ffd6fb0100000005242d4d71000000049cd4bac100000003d800d801000000031330e42100000001cb3151b1000000018990fc61000000024e8ce511000000020cecf7d100000001b56921f100000001480cfc0100000000c4cd5591000000008330ef21000000020cd5931100000001899e16c100000000832f1e2100000000c4dfc7c100000000833fda81000000000000000,0x1e04004001d299d252406000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,9,5],⟨[0,1],[]⟩⟩,[(8762,.height 7),(5197,.vote 3 4),(27575,.vote 4 5),(22531,.vote 5 6),(27689,.vote 6 7),(247,.successor 3),(1280,.nested 4 5),(2683,.both 5 6),(4037,.both 6 7)],0x10000000a2b64278100000009469285710000000937da891100000008840f58c1000000089aba9e4100000007aaeed521000000079e51216100000006a2e0ae41000000052e4b6d510000000470cf6c41000000052b367a11000000049835bf51000000044872221100000003acf42a410000000357c67f51000000029a4baa4100000003d4f7d6e10000000398c90fb100000003098343f100000002be8865d100000001d67937e10000000282ebca1100000001d6735821000000011f5858210000000386657cd100000003383963a100000002914394d100000002257f4dc100000001409638e10000000112c663e1000000016e4b630100000000e4f29881000000008969a301000000005b9afa010000000150a529d10000000112ae5fc1000000005b906fe1000000005b8d8001000000000000000,0x780800800e94c6929140c00000800100000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,9,7],⟨[0,1],[]⟩⟩,[(8329,.height 7),(5055,.vote 3 4),(27906,.vote 4 5),(23247,.vote 5 6),(28412,.vote 6 7),(211,.successor 3),(1095,.nested 4 5),(2294,.both 5 6),(3451,.both 6 7)],0x100000009caf874a100000008ef5e61c100000008d1d689210000000839d6d6910000000847576f810000000765fc9f61000000074cacc121000000066c3fc0610000000515ae1721000000045bbee6a100000004fb53afc10000000465a23b410000000421797a510000000384863ee10000000353830f81000000029990196100000004216209d100000003672ca481000000034ddcc641000000029495305100000001c2254d61000000026dbd843100000001c246bae10000000125a2a1e100000002c08fab2100000001d5b538e10000000111f4e09100000000ead701010000000139399a1100000000c3c41aa100000000756c7ad1000000004e4ad5a100000000ead4b801000000004e4155c1000000004e520c81000000000000000,0x79930984c0008074a63a4a44062008001000200000000000100000004000000004000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,3,9,9],⟨[0,1],[]⟩⟩,[(15258,.height 7),(47454,.vote 2 3),(4579,.vote 4 5),(10639,.vote 6 7),(3907,.nested 4 5),(8188,.both 5 6),(9975,.nested 6 7)],0x10000000d3f961f810000000bb836f8810000000b4af26c0100000009c39345010000000c12f518110000000b05e6c5210000000a9c854a2100000008fa3255c1000000065f88724100000005ae36cbe100000007e7aea1c1000000065f9cecc10000000722e5eec100000005ae47dca100000003e5aefe010000000373f9620100000007f8c20011000000070bf5e6c100000006a2946bc10000000591ace36100000002d71dafe100000003c5c4f04100000002d72ec0a1000000012e4bb20100000007d0a9051100000006e99758c1000000068035ddc1000000057508c26100000002ba798ee100000003a366624100000002ba8a9fa1000000011761fe0100000005042f2201000000045dab18810000000403578a8100000003463e9d81000000011765a78100000001a32cf5c10000000117734e81000000000000000,0x1c0051c461800000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,9,11],⟨[0,1],[]⟩⟩,[(5939,.height 5),(3299,.height 6),(6953,.height 7),(63181,.vote 2 3),(17989,.vote 6 7),(2639,.nested 4 5)],0x10000000dc4af56010000000c085510410000000b56cee581000000099e430ce10000000a100b29c100000008ada7e581000000098794788100000007fb179dc1000000071ee1b70100000005baa1c3810000000988dc3ac1000000071ec63fc1000000066d1fbbc100000005ba8ae02100000004fdca420100000003d87a5e010000000671964fc100000005139ea30100000005e91f9e81000000048b27f1c100000002dd5a09810000000365be6b4100000002dd432621000000018dda9601000000040e43e601000000035187dbc100000001d7ff4c81000000027535454100000001d7e8692100000000bcc5320100000002754b3e4100000001d7fab8a100000000bcd3d801000000011b224cc100000000bcc18881000000000000000,0xe002a3a8d0e100086022110030004000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,9,13],⟨[0,1],[]⟩⟩,[(10607,.height 7),(59361,.vote 2 3),(891,.vote 4 5),(19455,.vote 6 7),(1596,.nested 4 5),(3345,.both 5 6),(4745,.both 6 7)],0x100000009f94057b100000008dc3b6e81000000075d0c12c100000007303b8ad100000007320c8141000000071e08ddb10000000648918d3100000006221ad5d10000000567a23ac1000000048f566a61000000070835ab110000000567a55c51000000055237ef91000000048f5cad8100000003edacca110000000338e5c78100000004b116590100000004782c8dd100000003b3a6a451000000036849c5510000000247acfbe1000000031e812b510000000247b128a1000000016361e4a1000000029b548ff10000000227e39351000000011d596c51000000011d5c0851000000007221fe410000000190ddb9b100000001439d4a810000000072258ba1000000007227a201000000000000000,0x6000434503a0a04088008300c5031c000ea20041020000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,9,15],⟨[0,1],[]⟩⟩,[(10023,.height 7),(56340,.vote 2 3),(2828,.vote 4 5),(1893,.vote 5 6),(20622,.vote 6 7),(1366,.nested 4 5),(2864,.both 5 6),(4063,.both 6 7)],0x10000000a0d877dc100000008fe8fd841000000081fa15931000000076bb5da710000000813ca1f21000000074e9bb561000000070f6fb761000000065bfd827100000005786ec3f100000004c4eb886100000006dcb635410000000539a860410000000514d52e11000000045318702100000003e3b1a6c1000000032dfbd1210000000516a891c10000000431e4290100000004124e2a01000000032e2f7db10000000229a4fc6100000002fc5ac8b1000000022987926100000001661f2861000000024a728a2100000001253deac100000000f44e22b10000000061bd806100000001253a09010000000061c2ea010000000061b43501000000000000000,0xc0010d1443c100800810c058a0630001d2060882040000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,3,9,23],⟨[0,1],[]⟩⟩,[(1802,.height 6),(2620,.height 7),(7942,.vote 1 2),(27507,.vote 2 3),(17746,.vote 3 4),(18060,.vote 4 5),(12302,.vote 5 6),(11061,.vote 6 7),(61,.wait 3 4 3),(901,.both 5 6)],0x100000005e7a6f0f1000000056b32306100000004e307c261000000046a0ce98100000004e6ca87e100000003e9769fc100000003e5ac8da10000000368e7a2a100000002ce79ddb10000000267c9a86100000002d5df9091000000020c1299d100000001f05f252100000001a728782100000001c9d708d100000001632e202100000002929e036100000001cca26b6100000001c8d859410000000167bf965100000001009406210000000126997b0100000000dd62ce010000000095eae80100000000c1c3b1b100000000a608f06100000000530bc4d100000000375850210000000037585021000000000000000,0x5f8001266249120c00000480286004004000004201498010000000000000000000040000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,7,3,9,31],⟨[0,1],[]⟩⟩,[(1260,.height 6),(2860,.height 7),(7818,.vote 1 2),(31242,.vote 2 3),(17146,.vote 3 4),(16699,.vote 4 5),(11793,.vote 5 6),(10552,.vote 6 7),(630,.both 5 6)],0x100000005a1708861000000052ce3e64100000004b1b786c1000000043e7e0a8100000004b7041e4100000003c89e428100000003c5f7f6c10000000350182ec100000002beec1ba1000000025f0c074100000002ea0c8fe100000002225983e10000000211a667c100000001bfd323c100000001d0863fe1000000016dffdfc10000000283188b4100000001bb657f4100000001b8bf3381000000015638d36100000000f10c278100000001474d100100000000f579cc0100000000a3a688010000000074186f410000000026b2cfc10000000026b2cfc1000000000000000,0xe00225492483001c0090d24201a006000200040000001b80124d24901a00400500080000d0008100000002000000000000080000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,9,35],⟨[0,1],[]⟩⟩,[(10448,.height 6),(19140,.height 7),(53737,.vote 4 5),(9863,.nested 4 5),(4931,.successor 5),(1881,.slope 6 7)],0x100000019715ca78100000016f67715c100000014aa98b34100000012d4534bc100000013b3ac1d6100000012d452134100000010e688c6010000000f27c214210000000b5965bd0100000008d5b4950100000011c7870a410000000e1aec0ea10000000ea16fc9810000000bdff90841000000087c192101000000065d1104010000000d16a225610000000c664893c10000000abf09bf4100000009a4e078810000000422104201000000092f75444100000006e39693a100000002c169f0010000000bf1029ac1000000092f8c75c1000000092f8b3d4100000006e3a8e321000000042234e10100000002c178960100000004222f62c100000002c174ec81000000000000000,0xf8003970800000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,9,39],⟨[0,1],[]⟩⟩,[(5641,.height 6),(22959,.height 7),(50825,.vote 4 5),(9533,.nested 4 5),(4767,.successor 5),(6276,.slope 6 7)],0x100000016dcddbd8100000014772f144100000012de0b16c100000010785c6d81000000130b64e4210000001233844dc100000010562fa6010000000ea658ce61000000087ab720010000000725c469010000000f234f29a10000000b2483d5e10000000dce5c72a100000009cf911ee100000005d0ca5f01000000047bd7a8010000000ca6e394210000000bfc70a1410000000a634ca3c1000000095290b18100000003fed0d20100000009527624a100000006a89d87e100000002a9d6c80100000008e0ec494100000006a8afd76100000003fed8250100000002a9e56e0100000002a9da7181000000000000000,0x780064c49800000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,9,43],⟨[0,1],[]⟩⟩,[(10102,.height 6),(19779,.height 7),(45519,.vote 4 5),(7310,.nested 2 3),(9960,.nested 4 5),(4980,.successor 5),(2348,.slope 6 7)],0x1000000182c91318100000015dfab230100000012296136010000001079562f0100000016baaf2141000000156639898100000011118df5010000000f4e57b40100000009c260790100000008d6cae70100000013908cb8810000000ddaed9c6100000011d63288810000000bddeb85010000000773420e81000000064d1dc3810000000fc5a3dd410000000e90ccc1010000000ada82d40100000009bd864901000000042cad8b010000000ba8ba938100000006f50eed8100000002c873b2010000000ba8a49a8100000006f4fc9e0100000002c8650c01000000063771ab0100000002c8650c01000000000000000,0x3800d72a30000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,9,47],⟨[0,1],[]⟩⟩,[(6946,.height 6),(21715,.height 7),(48916,.vote 4 5),(3097,.nested 2 3),(9553,.nested 4 5),(4777,.successor 5),(4996,.slope 6 7)],0x100000017d80ae34100000015873216c1000000130fae9bc100000011014a2381000000146f1ae721000000133fed1281000000105f2903010000000eae62e96100000009b081c40100000007e2ae3a01000000125d3a86c10000000d4e3dae410000000f6c6137a10000000a8de57c610000000731695e0100000005374bf0010000000dc2c70e010000000ce09049c10000000a690ccec10000000957b70d8100000004010c1c010000000a351547a100000006ac435e6100000002ab53a40100000006ac435e6100000002ab53a40100000002ab48a781000000000000000,0x7001aca9800000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,3,9,55],⟨[0,1],[]⟩⟩,[(2071,.height 6),(18498,.height 7),(71218,.vote 4 5),(8213,.slope 6 7)],0x10000000ef330be010000000ca6b4e3010000000ca6b4e3010000000a5a3908010000000ca4c2d7010000000b7e79ed010000000b7e79ed010000000933fec40100000005c1415201000000049b070e01000000080dbd2d0100000005c141520100000006e782e901000000049b070e010000000374c57701000000024e8b3301000000080bcb210100000006e5898a0100000006e5898a0100000005bf47f3010000000372c4c5010000000499065c010000000372c4c501000000024c832e010000000372aecc01000000024c748801000000000000000,0x1f0000073720c00000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,9,63],⟨[0,1],[]⟩⟩,[(1931,.height 6),(19244,.height 7),(70169,.vote 4 5),(8657,.slope 6 7)],0x100000010760781010000000e18352c010000000e18352c010000000bba62d7010000000d03eb31010000000bba62d7010000000bba62d701000000095c90820100000006febe2d0100000004a0ebd801000000095c90820100000006febe2d0100000006febe2d0100000004a0ebd80100000004a0ebd801000000024319830100000008484687010000000719610601000000071961060100000005ea7b8501000000038cb0830100000004bb960401000000038cb08301000000025dcb0201000000025dd9a801000000000000000,0x7c0000397218000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,9,73],⟨[0,1],[]⟩⟩,[(27541,.height 7),(12223,.vote 4 5),(5154,.vote 4 6),(7957,.successor 3),(10609,.nested 4 5),(22236,.both 5 6),(14279,.successor 6)],0x10000001a2ddefd4100000018783574c100000017528c028100000013d594dc010000001a35397c4100000016fcafb78100000015d7064541000000125a13e9010000000bdb5ff14100000009e16d0c010000000ed2349f010000000bdb5e89410000000d56b3ac010000000a5fe2608100000005edb25dc100000004723fc981000000153977418100000012c5e8724100000011a7bf30c10000000ed2243521000000076918f86100000009e17273c1000000076917366100000002f6db94010000000d9f7d42c10000000bdb45e2010000000ae5fdf30100000008e474968100000002f6d1ff81000000047238e34100000002f6d09781000000000000000,0x820,4⟩,
  ⟨⟨[0,0,1,1,7,3,9,75],⟨[0,1],[]⟩⟩,[(27673,.height 7),(12599,.vote 4 5),(4384,.vote 4 6),(7995,.successor 3),(10660,.nested 4 5),(22343,.both 5 6),(14348,.successor 6)],0x10000001a6019571100000018a85650c1000000177cba013100000013fb7cb8e10000001a65d44a41000000172b22cf3100000015ff867fa1000000127e47aca10000000be9de581100000009ed92fd010000000ee451b0b10000000be9db42b10000000d671ca4710000000a6ca4abc100000005f4ee66b10000000477b4ba61000000165fbe809100000012dcf74e2100000012659523c10000000ee457db7100000007722bedb100000009ed8ac401000000077228130100000002fa766e010000000be9e16d7100000008ef6974c100000002fa7983610000000477b1a50100000002fa766e01000000000000000,0x208,4⟩,
  ⟨⟨[0,0,1,1,7,3,9,77],⟨[0,1],[]⟩⟩,[(27560,.height 7),(12474,.vote 4 5),(4846,.vote 4 6),(7962,.successor 3),(10617,.nested 4 5),(22252,.both 5 6),(14289,.successor 6)],0x10000001a4045e341000000188a4d13c10000001760f3508100000013e363a5010000001a46724a41000000170eb7cf8100000015e55e0c410000001267ca8e010000000bdd55db4100000009e32b60010000000ed4ba71010000000bdd6085410000000d59215a010000000a61c39b8100000005eeacadc10000000473081e8100000016175572810000001347dd982100000011aaee76c10000000ed4d024a1000000076a65c8610000000a61d45ba1000000076a731ce100000002f75f6a010000000ae7fb300100000008e613e68100000002f758698100000002f7631381000000000000000,0x208,4⟩,
  ⟨⟨[0,0,1,1,7,3,9,79],⟨[0,1],[]⟩⟩,[(27620,.height 7),(12672,.vote 4 5),(4467,.vote 4 6),(7980,.successor 3),(10640,.nested 4 5),(22300,.both 5 6),(14321,.successor 6)],0x10000001a58cc944100000018a1e41b01000000177572b6e100000013f5ebb5a10000001a5deeb701000000172561d3c100000015f8f06fa100000012796910a10000000be40c004100000009e8a847010000000edd2222c10000000be419eac10000000d609f7dc10000000a6796e80100000005f2097ac1000000047585bc8100000016947220e10000001352720a01000000125c73ac810000000edcf3fe41000000076e70d7610000000a67832181000000076e823c8100000002f8f9920100000008eafcd30100000002f8fa4d8100000002f9083801000000000000000,0x208,4⟩,
  ⟨⟨[0,0,1,1,7,3,9,95],⟨[0,1],[]⟩⟩,[(22382,.height 7),(13630,.vote 2 3),(18065,.vote 4 5),(19831,.vote 4 6),(4668,.successor 3),(13046,.both 5 6),(8378,.successor 6)],0x1000000172063f1a1000000154105c98100000014d013143100000011e59a04110000001678c88b8100000013b07db0e1000000133f8afb9100000010550b77910000000c85563ba10000000a6f2f7a010000000af4a0f7e10000000963f89be10000000964126b6100000007d3639b810000000642a7e3e100000004b205fbc100000012837bd8710000000fa6ba4f410000000f5e717ec10000000c73f86ea100000007d359edb10000000642a1700100000004b1f91401000000032150b80100000003215d9fc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,9,107],⟨[0,1],[]⟩⟩,[(42522,.height 7),(21030,.vote 4 5),(24298,.nested 4 5),(12149,.successor 5)],0x1000000280de800010000002556b878810000002143f6ab810000001e8cc7240100000023a43d0dc100000021f1bdf9810000001ddefc2c810000001b27cca50100000010f8e47b010000000d93e9fc0100000021f1bdf9810000001b27cca5010000001d6b15c38100000016a125a7810000000d93e9fc010000000a2eef7d01000000203f428ec10000001e8cc37a810000001a7a01ad8100000017c2d226010000000a2eef7d0100000016a123368100000010f8db534100000006c9f4fe010000000a2ee4808100000006c9edab01000000000000000,0x80,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,3,9,111],⟨[0,1],[]⟩⟩,[(42254,.height 7),(21528,.vote 4 5),(24145,.nested 4 5),(12073,.successor 5)],0x100000027cd519381000000251a882541000000210e4fedc10000001e5b867f81000000236ac39d2100000021bb083cc10000001daed005410000001afc06970100000010dd8334010000000d7e034b8100000021badff4410000001afbe5a1810000001daeb374c1000000167c9722410000000d7df0fc010000000a1e74bd01000000200b43b4a10000001e5b8854410000001a4f501cc1000000179c86ae810000000a1e836301000000179c6c21a100000010dd71cee100000006bef87e0100000006befc2781000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,7,3,9,127],⟨[0,1],[]⟩⟩,[(32579,.height 7),(67421,.vote 4 5)],0x100000020c4d581010000001d20bdc8010000001d20bdc801000000197ca60f010000001d20bdc801000000197ca60f01000000197ca60f0100000015d88e56010000001234769d010000000e905ee40100000015d88e56010000001234769d010000001234769d010000000e905ee4010000000e905ee4010000000aec472b01000000197ca60f0100000015d88e560100000015d88e56010000001234769d010000000aec472b010000000e905ee4010000000aec472b0100000007482f7201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,11,2],⟨[0,1],[]⟩⟩,[(14381,.height 7),(25998,.vote 4 5),(15349,.vote 5 6),(22737,.vote 6 7),(287,.successor 3),(3721,.nested 4 5),(7798,.both 5 6),(9730,.nested 6 7)],0x10000000f31867e610000000d83b60b810000000ca27f37410000000b6f72fd610000000d4b24d9410000000c796b47410000000b7768a7410000000a652e6d410000000746ece121000000063cb4b9410000000824c18be100000006958be84100000006958058e10000000532a7a35100000004288c5061000000031e6090c1000000069562c00100000005328ef94100000002994532b100000003772252c100000002995948e1000000010a21e2010000000979cc236100000008510ca18100000006c1da846100000007cbd2ce41000000063ca6e54100000003a3764a21000000031e4f134100000004814af4e1000000037726424100000003771ab2e1000000029952ee51000000018f379b61000000010a1cccc100000004286e01a1000000031e507f01000000010a1579c1000000018f385141000000010a258b81000000000000000,0xf03130100000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,3],⟨[0,1],[]⟩⟩,[(12572,.height 7),(1395,.vote 3 4),(27340,.vote 4 5),(19222,.vote 5 6),(20644,.vote 6 7),(251,.successor 3),(3253,.nested 4 5),(6817,.both 5 6),(8506,.nested 6 7)],0x10000000d465484110000000c4843fc210000000b8361a6010000000a76f45c110000000b9f0967310000000ae7b226810000000a062438c10000000916697ca1000000065c9940f10000000573d828e1000000071e8dd95100000005e973b88100000005c17d9cb1000000048b47102100000003a2a6365100000002b9f30aa100000005c15dbda1000000048b2c80f1000000024593f68100000003078ddec10000000245a9f1e100000000e8a88c0100000007bcf94021000000065ffde61100000006d0bbb0810000000573c74ca1000000032e4b56f100000002b9de84e10000000404308bf1000000032f7a1481000000030783f8b10000000245a1b221000000015d00d85100000000e8a1f2a100000003a284df5100000002b9e174c100000000e89a9fa1000000015d02504100000000e8ac3581000000000000000,0x702229003000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,5],⟨[0,1],[]⟩⟩,[(8365,.height 7),(5304,.vote 3 4),(28316,.vote 4 5),(22217,.vote 5 6),(28166,.vote 6 7),(229,.successor 3),(1185,.nested 4 5),(2483,.both 5 6),(3735,.both 6 7)],0x100000009c80fb8c100000008ecfc59f100000008dafe59110000000838b5aa51000000081f09ed01000000075a7f77210000000734a92be1000000065ece798100000004fec845d1000000044801d78100000004f4c3ccd100000004655651d1000000041b85583100000003843d3381000000033caf53910000000285f73501000000036de18341000000029c8888c100000001c211a1210000000269250e7100000001c22796610000000118a3976100000003289b6ab100000002fa7776610000000245c902b100000001fc401c0100000001288bb40100000000fe1711610000000152fb57e100000000d3ce8731000000007f1659210000000054b0064100000000fe3009410000000054b704e10000000054c1ff81000000000000000,0x78000e94ce929101900000800080000000000000000004000000004000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,3,11,7],⟨[0,1],[]⟩⟩,[(7887,.height 7),(5579,.vote 3 4),(31243,.vote 4 5),(22305,.vote 5 6),(26369,.vote 6 7),(198,.successor 3),(1027,.nested 4 5),(2153,.both 5 6),(3239,.both 6 7)],0x1000000095ecdf981000000088eb19311000000086f35cec100000007ee454de100000007bcc6d9c100000007039c392100000006d52fd601000000061739c34100000004d3b64c710000000423363cc100000004b8bc5db1000000042a45893100000003ea4ceb71000000035506704100000003292c46710000000278a7a4c10000000338a71141000000027103306100000001aa8d9ea1000000024d64e2f100000001aa7f1a610000000117953d6100000002954e84e100000001b8e4cdc100000001012bf5a100000000dc7684a10000000125db814100000000b7ae9ea1000000006e372d0100000000497d2a0100000000dc6d4fc100000000497c30a1000000004974ee81000000000000000,0xf9c9810e34c71a4500c40080080004000000004000010000000020000000000800000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,11,9],⟨[0,1],[]⟩⟩,[(14326,.height 7),(52046,.vote 2 3),(2596,.vote 4 5),(11969,.vote 6 7),(3374,.nested 4 5),(7072,.both 5 6),(8616,.nested 6 7)],0x10000000c6bdb48010000000af8fd92810000000aae1256c1000000093b34a1410000000bd1edc3810000000a304ec2010000000a172913c100000008758a124100000006462bec01000000058c2e9a0100000007da72fd81000000064625818100000006cb727781000000058c2941410000000401d7aa01000000037ecd380100000006788efe8100000005216e1c4100000002c6174d0100000003a20c0a8100000002c611f4410000000146ba940100000006e6dc4ba100000005ec1fc38100000005abb0170100000004ad6e5f81000000025b5c28010000000324730881000000025b56cf4100000000f158100100000003b8fe608100000002cabf514100000000f15810010000000169fdad8100000000f153c901000000000000000,0x3800a8ea30c000020000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,11,11],⟨[0,1],[]⟩⟩,[(13342,.height 7),(56337,.vote 2 3),(285,.vote 4 5),(14840,.vote 6 7),(2690,.nested 4 5),(5638,.both 5 6),(6869,.nested 6 7)],0x10000000ba68888610000000a47e972c10000000a25b54cb100000008bc40b13100000009bab1954100000008990f1e4100000008e6d9898100000007c5371281000000064a369f21000000057efb6d4100000007fa75b321000000064a38f901000000064699efc1000000057efd62d100000004449d4ca100000003a5302341000000051927beb1000000047903dea100000002bf7b6cb1000000035365c38100000002bf7d62410000000172635601000000043aaf6841000000036e0d108100000001e103164100000002815bb66100000001e1050bd100000000c06977410000000291a5062100000001ed3b927100000000c065cdc100000001209b0e8100000000c0675f01000000000000000,0x380091d0c3080012304424100000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,11,13],⟨[0,1],[]⟩⟩,[(9276,.height 7),(54516,.vote 2 3),(4428,.vote 4 5),(4136,.vote 5 6),(22294,.vote 6 7),(881,.nested 4 5),(1847,.both 5 6),(2621,.both 6 7)],0x100000009f728e50100000008f7f4e571000000086c790301000000076f9b4261000000084da462d10000000757d5a58100000007664246a1000000066af092c100000005bd3c2c210000000522b6e2a100000006d905c4b100000004f0eaef3100000004d9255251000000040bc5bd4100000004145e5cf1000000034ebaf6c100000003bae6682100000002c2fb68410000000205e93de100000002de3ff8510000000205da76210000000187d3472100000001b1bed811000000017a56c7c100000000bd33cc61000000009d9e0001000000003f14688100000000bd198e41000000003f0afb61000000003f039781000000000000000,0x43b160740008100200104058b0307000016a01832100080080000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,3,11,15],⟨[0,1],[]⟩⟩,[(8916,.height 7),(52322,.vote 2 3),(5667,.vote 4 5),(5415,.vote 5 6),(23362,.vote 6 7),(711,.nested 4 5),(1491,.both 5 6),(2115,.both 6 7)],0x100000009df6c302100000008e88dfbd10000000871f57451000000077f3383e1000000085b524551000000076c0948e1000000076ec274810000000683ec098100000005d2a030c10000000542ccaf0100000006a515297100000004c95db6f100000004b6337bf100000003e789c70100000004175feb31000000034ef96181000000037d7a62c1000000028c78008100000001f3db52a100000002cb5199b100000001f3c2c1e1000000018e0d28e100000001314625810000000098a53461000000007f2853510000000032df0fc10000000098a8f6410000000032e714e10000000032dacc81000000000000000,0x86c581d000b000400604058b03000600002d2018304040020020000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,11,23],⟨[0,1],[]⟩⟩,[(559,.height 6),(4141,.height 7),(20929,.vote 2 3),(14437,.vote 3 4),(23107,.vote 4 5),(18071,.vote 5 6),(18458,.vote 6 7),(19,.wait 3 4 3),(280,.both 5 6)],0x100000006aacc16610000000624f80b81000000059a528e410000000516c0d1410000000513cc3181000000048fa3b901000000048d48cb010000000408899701000000037967070100000002fa55530100000003dadf780100000002dddb44c100000002d5461e01000000025f57b001000000026a197ac100000001eb0abd01000000020bddf601000000018d560481000000010f593c0100000001d844e101000000016256730100000000ecf32e01000000003c13e60100000000337bc9010000000019b987c100000000112461010000000011330701000000000000000,0x1fdf7bb7be7fffff8fec80fa743769fffffc75242bffff04006f400f480000001effffe1a600000003ef6fffffc6d307a25bfff08005e9007a400609000000e0d3000000000002dffc00000000001bff80000000000000,35⟩,
  ⟨⟨[0,0,1,1,7,3,11,31],⟨[0,1],[2]⟩⟩,[(40818,.vote 4 5),(25615,.vote 5 6),(13124,.vote 6 7),(4243,.both 5 6),(3411,.both 6 7),(4823,.late 2 7),(7966,.late 2 8)],0x10000000cbed433f10000000b59dae7610000000a836d2ba100000009e30955f10000000b2e14f7610000000adb7121f100000009e4d2a4710000000954872fa100000006f56633110000000646b34b0100000004fe0e3551000000047bbc64510000000419a5d031000000039753ff310000000407c31031000000032a86e981000000051e5847110000000419b5aaa1000000029d8523310000000210738271000000018e21b1710000000112fc1ee1000000030dbeee6100000001048eabc10000000104a196e1000000000000000,0x200812800000000000000080402000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,31],⟨[0,1,2],[3]⟩⟩,[(3376,.vote 2 3),(37418,.vote 4 5),(22975,.vote 5 6),(13177,.vote 6 7),(3934,.both 5 6),(7330,.both 6 7),(11790,.late 3 8)],0x10000000aa75a7ec100000009e19492c1000000094dc42a610000000ac1cb1d010000000a82f3cfa1000000098dce63a10000000911adbb41000000069a9781a1000000062f21928100000005d1a35da1000000044830f1a100000003feb7a5a1000000037f1da1a100000003e76ad8e1000000032dc17e8100000004e2c59fe100000003ea58578100000002939a1b01000000020dd205a1000000018e3801a1000000011e07f34100000002d509b8c100000000f1b1980100000000f1a688c1000000000000000,0x80201400000000000010100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,31],⟨[0,1,2,3],[5]⟩⟩,[(48890,.vote 2 3),(12124,.vote 4 5),(5270,.vote 5 6),(10839,.vote 6 7),(1102,.nested 2 3),(3440,.both 5 6),(6408,.both 6 7),(11927,.late 5 8)],0x10000000a348d5201000000090614820100000009d9af207100000008d4a61c4100000009d769a601000000089e1f0581000000068c337601000000064b3b2bc100000005d35507610000000495458a0100000003c318de4100000003f638f2810000000412526a010000000380bf710100000004967adbe100000003f7708c8100000002b491e041000000021c8fd9e100000001e72cb5810000000156bff7010000000279cd5c0100000000d33f830100000000d34e5601000000000000000,0x802840600000200,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,3,11,31],⟨[0,1,2,3,5],[7]⟩⟩,[(61634,.vote 2 3),(5192,.vote 4 5),(1259,.vote 5 6),(11231,.vote 6 7),(433,.nested 2 3),(3052,.both 5 6),(5685,.both 6 7),(11513,.late 7 8)],0x10000000829efdfe100000007cd5b11f100000006e5c1a4f10000000784e85a0100000007054752f100000006614f319100000005881af23100000006095a1a0100000004cffc4ee1000000038bce13f100000004091041b1000000044127930100000003862fede1000000044755b9b100000003d4db8ad100000002a91421810000000214eabb3100000002002d0c11000000016563e821000000020aa12de100000000bb681da100000000bb78ff81000000000000000,0x4203080040006,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,31],⟨[0,1,2,3,5,7],[]⟩⟩,[(2620,.height 6),(1406,.height 7),(52638,.vote 2 3),(25306,.vote 3 4),(9797,.vote 4 5),(3454,.vote 5 6),(3469,.vote 6 7),(1310,.both 5 6)],0x100000003b7c39961000000034cd7ee810000000341d3150100000002d42633c1000000022833af2100000001e2c2be4100000001fff5a86100000001648c80610000000141d2fcc100000001199922c1000000013c52a66100000000f15f48c100000001924f0a410000000141d93fe100000000c92679f100000000a0e768010000000078ad8e01000000005073b40100000000f167a241000000005077e0c1000000005077e0c1000000000000000,0x60181d4cf5cf3d7bdd7bcf1fc00a041800,15⟩,
  ⟨⟨[0,0,1,1,7,3,11,35],⟨[0,1],[]⟩⟩,[(13532,.height 6),(18945,.height 7),(51284,.vote 4 5),(10826,.nested 4 5),(5413,.successor 5)],0x10000001bed7eff0100000019349f5681000000173ab81b8100000014ab247881000000173ab9928100000014ab26e981000000135b996c4100000010a2b9c3c10000000d1b54d8010000000a1506300100000014ab26e98100000010a2b9c3c100000010a2c695010000000d9c6cf0810000000a15063001000000078fc4a4010000000d9c6cf0810000000a961a9f01000000048975fc010000000a15139d81000000078fcdcbc100000003064ea8010000000d1b64b6810000000a15112c810000000a15139d81000000078fcdcbc1000000048975fc0100000003064ea801000000048980f881000000030655fb01000000000000000,0x1e0ce1000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,11,39],⟨[0,1],[]⟩⟩,[(9991,.height 6),(21147,.height 7),(50310,.vote 4 5),(10379,.nested 4 5),(5190,.successor 5),(2983,.slope 6 7)],0x10000001ac6cbe181000000182aa791c100000016459c6d4100000013d11171c100000016459bb1c100000013d1103941000000128f58e8e10000000ff33499210000000b6209a701000000091c6b9c0100000012a1e6aa610000000e4857412100000010696c0a810000000c3751df41000000087b9a2d01000000066a95b5810000000d0cd2dac10000000a266c888100000004599fe4010000000a264c7d61000000073fed7e2100000002e660d40100000009aa9299c1000000073fed7e210000000459913e0100000002e660d40100000002e65d2a81000000000000000,0x3832c200000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,43],⟨[0,1],[]⟩⟩,[(12898,.height 6),(18934,.height 7),(43450,.vote 4 5),(8436,.nested 2 3),(10611,.nested 4 5),(5305,.successor 5),(365,.slope 6 7)],0x10000001a0059a2810000001791a42ec1000000136ee7ce4100000011b536af810000001a1157dac10000001701fb154100000012f9298861000000104e1d4da10000000ab3233d0100000009d0599f01000000154212c6c10000000f31a92c8100000013d71fbcc10000000d3d291f4100000008637bdc01000000074f4087010000000fb29998c10000000a60461a81000000047266aa010000000ca1d5f0410000000769699c2100000002f6f8e0010000000ca1bff7410000000769574ca100000002f6ea3a0100000006cdd397c100000002f6f53681000000000000000,0x381ac2300000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,47],⟨[0,1],[]⟩⟩,[(9760,.height 6),(20991,.height 7),(50820,.vote 4 5),(10250,.nested 4 5),(5125,.successor 5),(3053,.slope 6 7)],0x10000001a71812a0100000017dda70b8100000015feac64810000001391ec488100000015feaaed810000001391e9d78100000012543a53c10000000fc06035410000000beb3c360100000008fa4eb301000000145ff4f5310000000ff8ee5b81000000102f8397f10000000c08d5d901000000092bb66781000000064e8bf9810000000ce333f2810000000a060d2e01000000044bbfa5010000000a0607afc10000000728e0eb4100000002dd2a6e010000000728e0eb4100000002dd2a6e0100000002dd231b01000000000000000,0x3832c200000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,11,55],⟨[0,1],[]⟩⟩,[(4539,.height 6),(18272,.height 7),(70322,.vote 4 5),(6867,.slope 6 7)],0x100000011d50c58010000000f486b97010000000f486b97010000000cbbcad6010000000f4bae8d010000000cbf0dcc010000000d623f24010000000ad59e630100000007a2895401000000065c354a010000000a2f2a150100000007a289540100000008e8d60b01000000065c354a010000000515e8930100000003cf94890100000007a5cc4a01000000065f7f930100000003d2e62501000000051932dc0100000003d2e62501000000028c996e0100000003d2fc1e01000000028ca81401000000000000000,0x780c980c000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,11,63],⟨[0,1],[]⟩⟩,[(4228,.height 6),(19069,.height 7),(69283,.vote 4 5),(7421,.slope 6 7)],0x10000001239a44c010000000f9f1bf90100000010671b31010000000de2cadb010000000f9f1bf9010000000d0493a6010000000dab3ee2810000000b10b68f8100000008df1bcf010000000644937c010000000b79a4220100000008df1bcf0100000008df1bcf010000000644937c010000000644937c0100000003aa0b290100000007cf830001000000068242800100000003e7c18001000000053502000100000003e7c18001000000029a810001000000029a8fa601000000000000000,0x380cb2300000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,3,11,75],⟨[0,1],[]⟩⟩,[(24565,.height 7),(15336,.vote 4 5),(4438,.vote 4 6),(6531,.vote 5 6),(7097,.successor 3),(9463,.nested 4 5),(19834,.both 5 6),(12736,.successor 6)],0x100000017ff6725210000001679083381000000158b91c2b1000000126f1adb1100000014152377010000001526988241000000110cf69011000000111cae1b910000000a93486e610000000940dd27c10000000d381aece10000000a9347b6a10000000be5ae2d610000000940dc70010000000549a14a2100000003f738f54100000010beb972010000000d3841e5c1000000069c233cd100000008d02d2d41000000069c22572100000002a4dc5e010000000a93649d6100000007ee8b8d0100000002a4d96c4100000003f7450ec100000002a4d8b481000000000000000,0x12080,4⟩,
  ⟨⟨[0,0,1,1,7,3,11,79],⟨[0,1],[]⟩⟩,[(24327,.height 7),(18295,.vote 4 5),(8723,.vote 5 6),(7028,.successor 3),(9371,.nested 4 5),(19642,.both 5 6),(12613,.successor 6)],0x100000017c3d958210000001641406081000000156896fdc10000001253d8ce2100000013e3713d0100000014f241fe4100000010f5441b410000001104d563c10000000a7909a9610000000929fc2ec10000000d173a93e10000000a78fbefa10000000b852dcc0100000008ba39d061000000053c7ea72100000003ed671c410000001104ea76210000000d177b90c1000000068bc012510000000929f4e161000000068baeea21000000029e47cc0100000007dae7db01000000029e51dc41000000029e442281000000000000000,0x9080,4⟩,
  ⟨⟨[0,0,1,1,7,3,11,95],⟨[0,1],[]⟩⟩,[(19415,.height 7),(39043,.vote 2 3),(18910,.vote 4 5),(4049,.successor 3),(11316,.both 5 6),(7267,.successor 6)],0x100000014a19c04410000001301c7d081000000122e3923810000000fd748d301000000109c9e3541000000104ab137810000000e4bb2b5210000000d939358a10000000adc762dc1000000090d1273010000000980eb954100000006c9d0230100000006c9d8ffc1000000056e47bb21000000056e3fc1410000000412b676810000000d93860d810000000adc6ad74100000006c9c407a1000000056e3a70010000000412abd40100000002b71d380100000002b7193481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,11,107],⟨[0,1],[]⟩⟩,[(43489,.height 7),(19235,.vote 4 5),(24851,.nested 4 5),(12425,.successor 5)],0x100000028f709658100000026300967c10000002205937d410000001f3e937f810000002473b00c6100000022b74d89410000001e8cd79ec10000001bc5d7a101000000115ba7af010000000de2ebd08100000022b775d1c10000001bc5f896810000001e167400c10000001724f761c10000000de2fe20010000000a6a3e98010000001f3e91aac1000000184d1bc2810000000a6a2ff2010000001724f62941000000115bb9142100000006f17f10010000000a6a3919c100000006f17b6681000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,7,3,11,111],⟨[0,1],[]⟩⟩,[(43233,.height 7),(19709,.vote 4 5),(24705,.nested 4 5),(12352,.successor 5)],0x100000028b94bbb8100000025f67cbd4100000021d24ad3c10000001f0f7bd581000000243cbfb7a10000002282fd33c10000001e5ecb4a410000001b9bfc4c0100000011417a06010000000dcdfa7c810000002283257c410000001b9c1d41810000001e5ef0a4c100000017021ad2410000000dce0ccc010000000a5a8999010000001f0f7daa4100000018287cc2810000000a5a7af30100000018289ccda100000011419492e100000006e706660100000006e70a0f81000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,7,3,11,127],⟨[0,1],[]⟩⟩,[(33188,.height 7),(66812,.vote 4 5)],0x10000002161a58c010000001dac2160010000001dac21600100000019f69d34010000001dac21600100000019f69d340100000019f69d34010000001641190801000000128b94dc010000000ed610b0010000001641190801000000128b94dc01000000128b94dc010000000ed610b0010000000ed610b0010000000b208c84010000001641190801000000128b94dc010000000b208c84010000000ed610b0010000000b208c8401000000076b085801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,13,2],⟨[0,1],[]⟩⟩,[(9829,.height 7),(3866,.vote 3 4),(26580,.vote 4 5),(18618,.vote 5 6),(30045,.vote 6 7),(331,.successor 3),(1717,.nested 4 5),(3599,.both 5 6),(5415,.both 6 7)],0x10000000b0d671d410000000a061fff8100000009c38f2b0100000008f796da710000000934df3941000000084a822ec10000000831f25741000000072e7cd5010000000571adbc1100000004aaa01a0100000005fa40693100000004ff37ddc100000004c215f51100000003e37a3c810000000368a7f65100000002a192948100000003eac617e10000000324c18e8100000001f1b678b100000001f1b1689100000001135851610000000523015db100000004a56668a10000000420896c41000000037374c09100000002e11b8f8100000001adf89f4100000001709725e1000000025745046100000001eb5130a100000001880d00f100000001331d711100000000b84b2ae1000000007ae1f1c1000000017075ba41000000007ad34261000000007acf3581000000000000000,0xfb0c01e63780280c0080c0000080040000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,7,3,13,3],⟨[0,1],[]⟩⟩,[(9215,.height 7),(4497,.vote 3 4),(26504,.vote 4 5),(20273,.vote 5 6),(29493,.vote 6 7),(300,.successor 3),(1555,.nested 4 5),(3259,.both 5 6),(4903,.both 6 7)],0x10000000a6cf5c821000000098a2f8301000000094de82281000000089a7526d100000008b02714c100000007d2f074c100000007bcb1e04100000006c8c1c181000000052d0abe51000000046fbcf48100000005a4439e3100000004b7f0b04100000004850841f100000003b27471a100000003433d7b110000000285f10e0100000003ab91bca100000002ef3f378100000001d934e01100000001d938c8d1000000010b5aed61000000045168e02100000003e75bfaa1000000031fd74891000000029b560c0100000001854c7f81000000014dac2c6100000002238de12100000001bce869e10000000162f779d1000000011611203100000000a6da29a1000000006f3b3341000000014da47241000000006f35c5e1000000006f38e681000000000000000,0x1f23001cc67005010000100000000100000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,13,5],⟨[0,1],[]⟩⟩,[(7476,.height 7),(32444,.vote 1 2),(5330,.vote 3 4),(22148,.vote 4 5),(10620,.vote 5 6),(10788,.vote 6 7),(149,.successor 3),(1934,.nested 4 5),(4054,.both 5 6),(5058,.nested 6 7)],0x100000008764bc7a100000007bb06e10100000007de1d4441000000073e50439100000007c60116c10000000622bffcc1000000064f706ac1000000056777a6c100000003c8707621000000033e178541000000043931a96100000003c86419210000000329d3555100000002b3b8bb310000000229647961000000019f0bfcc100000003380c32e100000002b3c151a10000000159e53cb10000000159dca641000000008a5bec01000000052a51a84100000004cfb29d9100000003e0d2c4c1000000033e07f6c100000001e42ebc21000000019f03c14100000002295229e10000000159d2ed3100000000cf7eab61000000008a5424c100000001fcac4421000000019f0b8881000000008a5b77c1000000008a549901000000000000000,0x6034b291030000000000e0311808020000000f01ccce3220cc03003000e0000,8⟩,
  ⟨⟨[0,0,1,1,7,3,13,7],⟨[0,1],[]⟩⟩,[(8065,.height 7),(5064,.vote 3 4),(29437,.vote 4 5),(23478,.vote 5 6),(28383,.vote 6 7),(167,.successor 3),(865,.nested 4 5),(1813,.both 5 6),(2728,.both 6 7)],0x100000009ab39ba7100000008d342e74100000008bf1cc2e1000000082bdcebb1000000081b2869f100000007436b3ce1000000074284a4610000000666bdd321000000052da66f3100000004703e83610000000516c0f151000000044d8d7651000000042ef7c151000000037139b1a1000000037502481100000002b79dd321000000032f08f111000000027235326100000001b8993f4100000001b8991601000000013cdbd701000000022cf566c100000001734e772100000000d8a4feb100000000b9aafe6100000000f7893d51000000009ab5f5c1000000005cdcae91000000003de6252100000000b99c07c1000000003ddeb421000000003dde9f81000000000000000,0x1e06101d29868a440620040008004000000100000100000000100000000020000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,13,9],⟨[0,1],[]⟩⟩,[(11232,.height 7),(58079,.vote 2 3),(20383,.vote 6 7),(1824,.nested 4 5),(3824,.both 5 6),(4658,.nested 6 7)],0x10000000a4c5dda8100000009201aa58100000007deefed010000000799a37a010000000821920801000000080eb4918100000006c6f1ed8100000006b3a3408100000005baebd10100000004f29ea9c1000000075ce2fc8100000005bad470010000000620feb0c100000004f28b2e41000000041d5be4810000000372c5b50100000003f1876c8100000003bbbaef0100000002795d1081000000027949950100000001782ad4010000000375c901f100000002ec6e219100000002cf1a5961000000024b22c48100000001463397c100000001b87e34c10000000146201c410000000082700d01000000019e8cf88100000001463b938100000000828606010000000082767001000000000000000,0x180600030d8a0c70a0402001602818a081c00070000020000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,7,3,13,11],⟨[0,1],[]⟩⟩,[(9433,.height 7),(52097,.vote 2 3),(5638,.vote 4 5),(5500,.vote 5 6),(23704,.vote 6 7),(598,.nested 4 5),(1253,.both 5 6),(1777,.both 6 7)],0x10000000a923b4e21000000098b4372b1000000088faa978100000007b3e65861000000088faa978100000007bb5f9201000000078828606100000006a9373e81000000064ce2e30100000005b0c343e1000000071a4ba4d1000000051b75b7d10000000522eef17100000004262682010000000485c1be5100000003a5d56301000000038795c6a10000000293586c0100000002130d39e100000002131913a100000001bd8da9a10000000133d4f3310000000100737481000000008033e7a10000000088e15091000000006adfb5f1000000002aba0fc10000000080454541000000002abfc821000000002ac5b501000000000000000,0x30000030d8b03860008004001a50801318180f4002d284004820080000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,13,13],⟨[0,1],[2]⟩⟩,[(29914,.vote 4 5),(18431,.vote 5 6),(13052,.vote 6 7),(1716,.both 1 2),(3902,.nested 4 5),(8179,.both 5 6),(9964,.nested 6 7),(14842,.late 2 8)],0x10000000cacf0e5710000000b661ec0a10000000aec247f0100000009eb5a17310000000cea6713c10000000c095c01610000000c405102a10000000ae70ef961000000063fde6d51000000068aa40ca100000007149fe551000000061936b7c1000000060a3f22e1000000057382ca5100000003ab7a8471000000034550e0e100000005ef4cf271000000057397f77100000002b9d08f9100000002b9c48a4100000001171f140100000007584528a1000000068a92a961000000034546d0a100000002b9b51851000000011712b8e1000000038783a19100000003455a7ec10000000117215ee1000000011717c101000000000000000,0x804000808000400000201830124018000c000100c4094018008000006010400000010000,7⟩,
  ⟨⟨[0,0,1,1,7,3,13,13],⟨[0,1,2],[]⟩⟩,[(6416,.height 7),(34684,.vote 1 2),(20859,.vote 4 5),(14946,.vote 5 6),(22289,.vote 6 7),(143,.nested 4 5),(299,.both 5 6),(365,.nested 6 7)],0x100000006fe5a442100000006fb0ca9c100000006452346f100000007cb6d93e1000000065c4d33e1000000065f7a30e100000005a653826100000004d2b54c91000000042d6af0a100000004426d9bb1000000038e4e2871000000038e4e287100000002dd6c00e1000000036a81bab100000002bebcc7610000000190d94811000000018d3fbea1000000016e9bd9c1000000016eb28301000000015a3db2010000000049648fe1000000003d5cba61000000001eb1daa100000000199abed1000000000a41636100000000257fb411000000001e989041000000000a2f13e1000000000a3a6881000000000000000,0xc041800c5a444188076480000000008001f77698046c5b0181b3407dfcc860000e324000fdfdcc980076026201e99203192003de6430000000000006,26⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,7,3,13,15,2],⟨[0,1],[]⟩⟩,[(15541,.height 8),(17620,.vote 4 5),(11683,.vote 5 6),(9251,.vote 6 7),(13547,.vote 7 8),(3489,.nested 4 5),(7314,.both 5 6),(10375,.both 6 7),(11180,.nested 7 8)],0x100000012cd1e0b6100000010e8db10c10000000ff840e4010000000eb3ec4b6100000011b4599ed10000001099924ec10000000ff35d2ca10000000e9fa73b610000000a4a0ec0a100000009bfc24ca10000000b59cab50100000009892af93100000009c66e9651000000084953fe9100000006d9beb56100000005d96add6100000008a39f787100000007ccaf7b8100000004dfeab3c100000004dfd25e1100000002ecb46561000000084959433100000004dfd346210000000462f4dd31000000026fdb2e4100000004dfef9501000000026ff58091000000026fdd2ae100000000f989d6010000000c771e1c610000000b0fa00cc100000009577632610000000b3d1c35c100000009bff60d6100000005e7227da100000005d99af4a100000006f6de720100000005a303a13100000005e0473e5100000004dff1919100000003705c486100000002eccd5b6100000004e00c31310000000270121cc1000000026ff9c71100000000f9a0b96100000005d97327e100000002ecb8c881000000026fdfc22100000000f98be8a100000002eccf6e0100000000f9a0f74100000000f98d7f81000000000000000,0x189390010080000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,13,15,3],⟨[0,1],[]⟩⟩,[(15043,.height 8),(18020,.vote 4 5),(12230,.vote 5 6),(10109,.vote 6 7),(13279,.vote 7 8),(3377,.nested 4 5),(7079,.both 5 6),(10042,.both 6 7),(10821,.nested 7 8)],0x1000000119827b331000000105e35a1610000000f755553010000000e3b63413100000011232ab78100000010117059610000000f70918aa10000000e27bca22100000009f5be80d1000000096fda8fe10000000afcc3fad1000000093b06c4a1000000097652995100000008056bfac100000006a1a477f100000005a9833521000000085cc0e881000000078cb268d100000004b7f84c6100000004b7e4f41100000002d4c60bc1000000080556df8100000004b7dbeac1000000043f03dbb1000000025beb270100000004b7ea01d1000000025bfbdeb1000000025be8866100000000f195b4010000000ab4b36961000000090aabe3310000000ae0b8fb61000000096fd01e2100000005b69cd6d100000005a983bfe100000006bda250d10000000574aff4a100000005affbc95100000004b7e004c100000003541881f100000002d4c2192100000004b7f02d81000000025c020a61000000025beeb21100000000f19aa3c100000005a9658f2100000002d4b3d4a1000000025bdd6b6100000000f18cd1a100000002d4bf1a4100000000f19a316100000000f18ab781000000000000000,0xc1c8000881000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,13,15,5],⟨[0,1],[]⟩⟩,[(13760,.height 8),(19602,.vote 4 5),(12369,.vote 5 6),(11213,.vote 6 7),(14407,.vote 7 8),(3089,.nested 4 5),(6475,.both 5 6),(9186,.both 6 7),(9898,.nested 7 8)],0x10000000fd132d2b10000000e6b3b63610000000eb16751010000000d04a41a310000000facfc09210000000e250239a10000000ead0bba610000000cf2aad3a1000000091c4669d100000008a1cd5ce10000000962f70ed100000008717cfaa1000000081a21e97100000007564801610000000610da00f1000000052de12da10000000833ad000100000006e7cad7d10000000450e5b3a10000000450d992310000000296effa410000000756539a010000000450eec8a100000003e2608cf100000002287831610000000450dc64110000000228750fd1000000022868ee6100000000dcfc440100000009837db901000000084538a43100000009eda0446100000008a1bd7fa10000000539d737d1000000052ddc4ce100000004fd8beaa10000000450d51361000000030b6712f10000000296ec61a1000000052e3a64110000000450d65de100000002286f09a1000000022862e83100000000dcf77241000000052ddfb6a10000000296f5f62100000002286a75c100000000dcfd7d210000000296e73f4100000000dcfafbe100000000dcf14781000000000000000,0x70390004044400800000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,7,3,13,15,7],⟨[0,1],[]⟩⟩,[(12839,.height 8),(25627,.vote 4 5),(13690,.vote 5 6),(10109,.vote 6 7),(11002,.vote 7 8),(2883,.nested 4 5),(6042,.both 5 6),(8571,.both 6 7),(9236,.nested 7 8)],0x10000000ec21e4ee10000000d741e2f410000000d317724810000000c2586a3e10000000e7f4e19310000000d329a6d410000000d2d689ea10000000c14c386e10000000880191121000000080dd4aa2100000008c22fd08100000007e0db00f1000000078f5b0ab100000006d899f07100000005a8e0cce100000004d51b1be10000000723050f5100000006717588a10000000406e6eda10000000406f31171000000026a8d25e100000006d87b7cb10000000406d73a21000000039fd023f100000002036ad1210000000406e4854100000002036b64d100000002037788a100000000ce2a520100000007b79de0e1000000080defece100000004e05aa02100000004d52b622100000004a831b8f1000000040705d17100000002d74cade1000000026a9c25e10000000406f6411100000002037d20a1000000020389447100000000ce3881e100000004d50de561000000026a81dc810000000203788cc100000000ce2b2221000000026a8c7f0100000000ce2b984100000000ce354e81000000000000000,0x1ca32004040c6400800000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,13,15,9],⟨[0,1],[]⟩⟩,[(4506,.height 5),(13153,.height 8),(46332,.vote 2 3),(579,.vote 4 5),(4985,.vote 6 7),(2520,.vote 7 8),(5452,.nested 2 3),(3556,.nested 4 5),(3256,.both 5 6),(6951,.both 6 7),(8708,.nested 7 8)],0x10000000e220800410000000c701490c10000000a8aae0f81000000094db75b0100000010a8a59f210000000f226d49010000000cf1313c510000000b4a6d178100000007382c814100000008368985d100000009bc754841000000073827e0410000000b8404d1410000000836816c11000000053b77444100000005baa43f21000000090b255ac100000007796e432100000004e4b7a19100000004e4b0b01100000002e8007331000000070d50d0e100000004789907110000000478921591000000027be0b07100000004916d6601000000027be28c41000000027bdcc30100000000fe584e010000000c759641110000000ad519d37100000008ffd95c11000000078c7690b100000004f7bf852100000007b30ac90100000004f7b9bbe100000002fb09152100000005b12543e100000004916b2b11000000027be0b071000000027bdae73100000000fe56d1610000000491721c91000000027be679b1000000027be0b07100000000fe5b72610000000294bba1c100000000fe5cef0100000000fe584e01000000000000000,0x429800920800000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,13,15,11],⟨[0,1],[]⟩⟩,[(227,.height 5),(14278,.height 8),(44286,.vote 2 3),(390,.vote 4 5),(3994,.vote 6 7),(3685,.vote 7 8),(3661,.nested 2 3),(3236,.nested 4 5),(6571,.both 5 6),(9439,.both 6 7),(10232,.nested 7 8)],0x10000000c375034d10000000ad7789081000000097d0aff51000000086bc1d4410000000da83f57e10000000d13bf26c10000000b25114d810000000a3a9581e1000000068c1417d1000000077374aac100000008796bb871000000068c148df100000009dd35e1210000000773755bf100000004bd1c0bf10000000530cb894100000007a3c0634100000006d8cfc3610000000485686ad1000000048568fe7100000002b678aa6100000006650135b100000004119da43100000004119e55610000000242b1c85100000004226021d10000000242b60ed10000000242b6a28100000000e7839401000000093ceca07100000006d898dd5100000004853aab11000000067b39f9f100000004853b3ec100000002b6541101000000042245076100000002429f78d10000000242a00c7100000000e7718261000000042244563100000002429ee52100000002429f78d100000000e7710c410000000253606a5100000000e77477e100000000e774ee01000000000000000,0x210800a41000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,7,3,13,15,13],⟨[0,1],[]⟩⟩,[(12352,.height 8),(43452,.vote 2 3),(5136,.vote 4 5),(4853,.vote 6 7),(5418,.vote 7 8),(3072,.nested 2 3),(2773,.nested 4 5),(5813,.both 5 6),(8246,.both 6 7),(8885,.nested 7 8)],0x10000000b5395d5910000000a2838e961000000090c6141c10000000822ef55910000000ca568c2710000000b3b2842310000000a8a40e671000000094c6f0df100000005cfd02df100000006962228a10000000771d8171100000005cfc17351000000082196038100000006960fbf510000000443082bd100000004a62f7a61000000075cf152510000000633015f4100000003dfe317b100000003dfd0ae7100000002531c994100000005cfcc2a71000000037cb0a201000000037c9a8a1100000001efe92ed100000003dfe649b100000001effa02a100000001efe7996100000000c6622201000000072b4b79110000000632e685f100000003dfcab1a100000003dfb84851000000025309146100000004a698ebd100000003dfda09c100000001efedc2b100000001efdb597100000000c658554100000003dfda238100000001efeddc8100000001efdb733100000000c65869e1000000025322e5c100000000c665e02100000000c6572581000000000000000,0x10002808800000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,13,15,15],⟨[0,1],[]⟩⟩,[(11882,.height 8),(44108,.vote 2 3),(4430,.vote 4 5),(7533,.vote 6 7),(4352,.vote 7 8),(2956,.nested 2 3),(2668,.nested 4 5),(5592,.both 5 6),(7932,.both 6 7),(8547,.nested 7 8)],0x10000000ae51b1e4100000009c524f1c100000008b357dd0100000007d2cf7b810000000b86adc0010000000acdd269a1000000097bbdc84100000008f1dae86100000005971040410000000655f3aa6100000007294b4441000000059710134100000007d28097e10000000655f37221000000041975a5410000000478e58681000000069af84bc100000005f6a0414100000003ba225fc100000003ba222781000000023c79fc01000000059724e7c1000000035aa70641000000035aa6c2c100000001dd014b2100000003ba27228100000001dd13914100000001dd13590100000000bed48a0100000005f688c06100000003ba0bc76100000003ba0b8f21000000023c67e88100000003ba22980100000001dd0f06c100000001dd0ece8100000000bed0e80100000003ba1514a100000001dd01836100000001dd014b2100000000bec61881000000023c7df80100000000bed4b70100000000bed48a01000000000000000,0x2880034822000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,13,15,23],⟨[0,1],[]⟩⟩,[(7250,.height 8),(30608,.vote 4 5),(20760,.vote 5 6),(17123,.vote 6 7),(13805,.vote 7 8),(1911,.both 5 6),(3560,.both 6 7),(4983,.both 7 8)],0x100000008ab6fd1b100000007e007fb6100000007d7fe7c01000000070c96a5b10000000881d42cc100000007b2ae1c3100000007c1a7053100000006fcb4eee10000000565b3fa51000000051ae1f2c1000000044499537100000003abd9527100000003abd9527100000003309179d100000003a9dc4f91000000032419f74100000003e3ed60710000000359aa2151000000029e1d222100000001c421271100000001a2b4a521000000038d4d0c7100000002747dc96100000001abd688d1000000014f0d5bb100000001f2852a21000000014f13957100000000cd0e82b10000000096ad016100000002bfa9742100000002c02ded41000000019a7ecac1000000016012f32100000001256c9eb100000000755aa26100000001601e062100000000755dae61000000007562a961000000000000000,0x23000240000008008000930400698010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,1,7,3,13,15,31],⟨[0,1],[]⟩⟩,[(1996,.height 5),(6748,.height 8),(47883,.vote 2 3),(10025,.vote 4 5),(5205,.vote 5 6),(12005,.vote 6 7),(8899,.vote 7 8),(350,.both 5 6),(2511,.both 6 7),(4376,.both 7 8)],0x100000009debd50a100000008e54ec30100000008e3d5ee4100000007ea6760a100000009100daf4100000008739ef921000000081be6e0d1000000078d373b0100000005f4989be10000000596a66121000000058bf0a921000000041dd7f521000000041dd7f521000000037b4b3f6100000003fec9d721000000036570dce1000000045cc8f0b100000003afa980c100000002d49158a100000001e43342e100000001bbf169610000000402f8a15100000002bd84868100000001d0a18bb1000000016a4572210000000228120961000000016a4d87b100000000d4cadf81000000009a218f01000000032e20252100000001970c2fe100000001533d73210000000087ae4b6100000001971543010000000087af99210000000087b610c1000000000000000,0x8000001918180100000010000000042008000200200000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,13,15,35],⟨[0,1],[]⟩⟩,[(6329,.height 6),(6329,.height 7),(11392,.height 8),(55408,.vote 4 5),(11534,.vote 5 6),(3946,.vote 6 7),(5063,.nested 4 5)],0x10000001764293d0100000014d84c6841000000148162e54100000011ebde04c100000014a1fa4781000000122838c36100000011dfcb80e10000000f53eeac210000000c8b6242010000000ae8ee3c0100000011af26ce410000000ececb6ba10000000f3e1926210000000c4ea6c5c10000000aa82aa501000000087ce01a810000000a2f7093e10000000858a6ba2100000005784c9001000000081034e3c100000004f38133810000000a77e095810000000639725d01000000081034e3c100000004f381338100000005845bb88100000002b013760100000004f37c9fa1000000028bdb00010000000b2b8dfc5100000008f59597c10000000926347e010000000706fd61c1000000059cdcea010000000432b6f40100000003895a5321000000016a25f60100000003895a5321000000016a25f601000000016a224c81000000000000000,0x3c7603a80003b2ca176596245890300000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,2,31,31],⟨[0],[1]⟩⟩,[(6350,.vote 3 4),(46726,.vote 4 5),(21829,.vote 5 6),(9357,.vote 6 7),(196,.successor 0),(2855,.wait 5 6 5),(4782,.nested 6 7),(7904,.late 1 8)],0x10000000925da30e10000000902babbe100000008819ac0c1000000087af1342100000007d7250ec100000007c3fd82f100000006ed5903a100000006de062d6100000006038cf8810000000459cc8dc1000000042ff4e2410000000454213b81000000042c59508100000003a71c6d810000000316a87281000000028634778100000002863477810000000217f4970100000001bea9af5100000000b2a46c010000000218079e4100000000b2abbf0100000000b2b02041000000000000000,0x3c60d880180000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,34],⟨[0],[1]⟩⟩,[(46891,.nested 4 5),(13756,.successor 5),(5802,.late 1 7),(33551,.late 1 8)],0x10000001a40dc77610000001f0255f3a10000001a206464c1000000146e7c844100000012e18a798100000018dd107b6100000018bc9868c1000000130ab08841000000117dbe7d810000000463d6a30100000003b1f0a50100000029632a5e810000002331d2484100000019cc35cba100000021c001bc61000000184c8ffd4100000007aaa968010000000704aa4a01000000024e24a901000000046cadd2010000001c60e12aa1000000178ad67bc10000001057e37081000000163ed83fc10000000f0be5348100000001f1fd5a01000000014bfe3c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,35],⟨[0],[1]⟩⟩,[(46897,.nested 4 5),(12469,.successor 5),(5767,.late 1 7),(34867,.late 1 8)],0x10000001ae70d05a10000001f38e37d410000001a6ac3b34100000015026a63c1000000132c0abd810000001983f0d1a10000001907a77f41000000139f4e2fc100000011c8ee898100000004ae98d20100000003fd0ab8010000002b4d6465c1000000240b0416c10000001a80eb646100000022c0a7a3e10000001928cf0bc1000000083a998d0100000007959ac8010000000299ee840100000005019fb401000000178579314100000010534f9081000000163b7ba7410000000f0952068100000001eefc4f010000000149fd8a01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group55 : List Query := [
  ⟨⟨[0,0,1,1,7,2,31,39],⟨[0],[1]⟩⟩,[(46989,.nested 4 5),(13935,.successor 5),(5608,.late 1 7),(33469,.late 1 8)],0x10000001a11bf4f210000001ee60511210000001a01e8704100000014445b9ac100000012c521868100000018b91bc52100000018a944e64100000012ebb810c1000000116c7dfc81000000044b93b301000000039f41ee010000002a07e369810000002300c70ba100000019a10064e10000002189c352810000001829fcabc1000000077ff9ac0100000006df87740100000002469e6401000000045dbe940100000010432561810000000f0240f18100000001e156a8010000000140e47001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,43],⟨[0],[1]⟩⟩,[(47548,.nested 4 5),(13274,.successor 5),(4466,.late 1 7),(34712,.late 1 8)],0x100000019deae7e810000001e8c1e704100000019b59541010000001415dbeb010000001284d4580100000018c6128e81000000189cf9510100000012fd3ffb01000000116c38680100000004235286010000000397048e010000002d7af5e641000000264b9c1f010000001cc20a9e01000000220134b701000000188441310100000009aee79c0100000006c9c90c01000000027e689e0100000004cab1340100000015ec70ab010000000ec837c40100000000ff8bec01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,47],⟨[0],[1]⟩⟩,[(47571,.nested 4 5),(14214,.successor 5),(4435,.late 1 7),(33779,.late 1 8)],0x1000000195e6946610000001e5e4fd0c100000019797ae6c100000013a3a3ce4100000012493fa88100000018487dd06100000018638f70c1000000128db85841000000113354328100000003e8c92c01000000035dd371010000002c0dfa4ac1000000250575dbc10000001bb18b1881000000213613fb8100000017e22938410000000909b59201000000065b1052010000000247e7fb01000000045f84ae010000000ec733c18100000000fdc5d201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,55],⟨[0],[1]⟩⟩,[(6967,.wait 3 4 3),(46179,.nested 4 5),(18964,.successor 5),(337,.late 1 7),(27553,.late 1 8)],0x100000014adfadf910000001b8af3d4c100000016c38dce610000000ff1d449e1000000102a0e2d010000000f94206361000000125acee5c10000000b891561410000000c9b55828100000002f70eea41000000012fb295010000001fee84ebe10000001a3b0ec48100000012b57f02210000001515450cc10000000e69bb888100000004b79a33d10000000212087a01000000010912e30100000001eb776e0100000001d0f945410000000013488601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,2,31,63],⟨[0],[1]⟩⟩,[(49644,.nested 4 5),(15627,.successor 5),(356,.late 1 7),(34373,.late 1 8)],0x100000016a37d05010000001c63177ba1000000177524e5010000001130cc010100000010715da801000000167abf5501000000174c67350100000011080e510100000010489ff8010000000269cf2e01000000025570560100000028adc25ba100000021b1ab6301000000189fbfc4010000001d6ca4ef01000000145ab95001000000067be886010000000459654c01000000022cb2a6010000000430a79c0100000000145ed801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,2,31,95],⟨[0],[1]⟩⟩,[(49446,.vote 4 5),(21222,.vote 5 6),(3724,.nested 0 1),(8277,.wait 5 6 5),(17330,.late 1 8)],0x10000000fdb1d57d1000000111cfbb8810000000f16fab3e10000000e157721210000000d10f398810000000ed81b30d10000000e13f88ce10000000d1274fa210000000c0df171810000000904e561c10000000801e33ac10000000801d7894100000006fedb790100000005fbd9520100000005fbd9520100000004f8d72b0100000004f8d72b0100000003f5d50401000000075f1629f100000003dfa16c01000000020609e8c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,2,31,127],⟨[0],[1]⟩⟩,[(24900,.vote 4 5),(12205,.nested 4 5),(6103,.successor 5),(56792,.late 1 8)],0x10000003728e3e5e100000036652fca01000000326f6ae0410000002f2f8ee3410000002a05c814a1000000304c964c510000002c21bb8b210000002868fddf0100000023161091c10000001c5334980100000016a8f79b810000002c33874781000000283dc9b0c1000000209654e6e1000000217092f5410000001a11dd858100000016a8e54c0100000010feabf90100000010feba9f010000000b5472a601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,34],⟨[0],[1]⟩⟩,[(8939,.gap 3 5),(40754,.nested 4 5),(14372,.successor 5),(35936,.late 1 7)],0x100000018dd65a0410000001d91b78c0100000018f74836810000001379eb43810000001234769d0100000012bbb9b04100000013d55b77810000000e57fe84810000000e12490f0100000004aed36a01000000028c243e01000000280b23712100000022196a39810000001940cd9fc10000001c1aef1381000000144211aac10000000885be9c8100000004d1e6e8010000001a9c00f001000000161329ff810000000f61f0cb0100000011146e0a810000000b62f4070100000001ff7e6201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,35],⟨[0],[1]⟩⟩,[(8892,.gap 3 5),(40789,.nested 4 5),(12648,.successor 5),(37671,.late 1 7)],0x100000019bd3f3aa10000001ddc36a861000000195be1ff410000001440aac7c100000012987fbe8100000013a253cea1000000143f5d87410000000f24264fc10000000e7a623a810000000511bb3d0100000002f06ba1010000002a78d0dfe1000000233ed323c10000001a349db3610000001d48696bc1000000153c9aef610000000979ca32810000000597d3da010000001610321c410000000f5f10b58100000011182f58410000000b6574e58100000001fccde801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,39],⟨[0],[1]⟩⟩,[(8634,.gap 3 5),(41059,.nested 4 5),(14213,.successor 5),(36094,.late 1 7)],0x100000018e36e1ee10000001d8f671ac100000018f53e5cc1000000137c9d92410000001230459d8100000012f62c26e100000013ff01b2c10000000e8660e8410000000e310e418100000004a6541f010000000295275f0100000029672756e1000000226c8a6fe100000019471d87a10000001ca26a9be100000014740301a100000008869a568100000004e40a76010000000f54d9f6810000000b78c4be8100000001ee0a9c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,43],⟨[0],[1]⟩⟩,[(23024,.nested 4 5),(11512,.successor 5),(12586,.late 1 5),(52878,.late 1 7)],0x100000032a6c91201000000338b9eeb010000002e3ae854010000002a5ed31c0100000024fbed10010000002ccf2354010000002810eb7c010000002434d644010000001ed1f03801000000127df688010000000dde78e6010000002d61a213010000002810eb7c010000001ed1f038010000001ed1f03801000000171d742a010000000dde78e601000000093efb44010000000dde78e601000000093efb4401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,2,47],⟨[0],[1]⟩⟩,[(22465,.nested 4 5),(11232,.successor 5),(13495,.late 1 5),(52808,.late 1 7)],0x1000000330cbfaba100000033c6aa26e10000002e76da65c10000002ab2c9dc41000000252be074010000002d7a356d1100000028e38a4ec10000002480dbef810000001ef9f287410000001295ec90810000000df07082010000002e3375e4e100000028e39ed0c10000001efa039e4100000020868470a1000000173b832be10000000df07f2801000000094aff7001000000094b031981000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated55 : group55.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group56 : List Query := [
  ⟨⟨[0,0,1,1,7,2,55],⟨[0],[1]⟩⟩,[(9784,.gap 3 5),(39961,.nested 4 5),(18822,.successor 5),(31434,.late 1 7)],0x100000015feac06c10000001cde9c4941000000180622344100000011957bc2c1000000114a797d81000000100834932100000012714812410000000c00a1a0c10000000ccd8b838100000003d328100100000001861266010000002324e739410000001cf236c54100000014dc57af810000001662add5410000000f64bae7810000000641e3020100000002d1aa1801000000022fd85001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,2,63],⟨[0],[1]⟩⟩,[(22108,.vote 4 5),(12659,.nested 4 5),(6329,.successor 5),(58904,.late 1 7)],0x1000000336d1d7861000000328aba88810000002e6f4924410000002bde15a8310000002663c397c10000002d4a22ffc1000000288f1e00c10000002526dfa1610000001fa13c26a10000001780a8e48100000011a07dc10100000027f85cf18100000023dce43a410000001bec88b8210000001ccee505c10000001529fd9d8100000011a08c67010000000bc05d9a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,1],⟨[0],[]⟩⟩,[(10288,.height 6),(3512,.vote 3 4),(32132,.vote 4 5),(47064,.vote 5 6),(1432,.wait 3 4 3),(2399,.nested 4 5),(3172,.nested 5 6)],0x100000009edbae95100000009f379260100000008f8d2314100000008d0c88f0100000007e7f6db2100000007f1f29ce100000006f7a046c100000006d54ee04100000005d26830810000000494d882010000000387f804010000000379f56001000000034d2227c100000002774e6141000000024a7b2901000000024a6e9c0100000001972e4801000000027fca24e10000000273605941000000022ebd8c410000000219bf67010000000195397ce100000001667e4ac100000001442ce441000000010cdd588100000000e00a858100000000599b74010000000139c04341000000010ced0b01000000008679a8c10000000059a670810000000059a02a01000000000000000,0x83bbed80100000800200040000300000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,2],⟨[0],[1]⟩⟩,[(32377,.vote 4 5),(22775,.vote 5 6),(4926,.wait 3 4 3),(9171,.nested 4 5),(12107,.nested 5 6),(18069,.late 1 7),(575,.slope 3 4)],0x10000000e5eaa91610000000ea112fc610000000daa147e810000000c46f712010000000b2adee3810000000a8211d64100000009fec8d40100000008ce66770100000007ff04dd8100000006a9df0ac100000003ff7cf08100000007548542a100000005d6321c0100000004713d6c410000000354ecb1a10000000354f25921000000015525fc0100000008a1e80e6100000008557c8e810000000680d9f1810000000554c3e20100000003ff92e98100000003550014c1000000015530f8810000000455e9a501000000032bdf844100000001ffc974c1000000015530f8810000000155357e81000000000000000,0xd4000000200000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,3],⟨[0],[1]⟩⟩,[(27611,.vote 4 5),(17492,.vote 5 6),(4948,.wait 3 4 3),(11242,.nested 4 5),(14801,.nested 5 6),(22060,.late 1 7),(1846,.slope 3 4)],0x100000011529e4ee100000010c879e441000000106bfa82810000000eb956cf410000000d467d3a410000000cc89203e10000000c2b37ba410000000ab6ab69c100000009bc2e0c01000000081cc58c2100000004de1aaf8100000008d98d2a4100000006c8faff0100000005687dee81000000040e5f5d41000000040e587341000000019f5d020100000009ee867a810000000798b7b341000000067d72334100000004de170601000000040e5d0721000000019f60ab810000000510647801000000038a460681000000026f008681000000019f55af01000000019f502701000000000000000,0x3500000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,5],⟨[0],[1]⟩⟩,[(1765,.vote 3 4),(37064,.vote 4 5),(31015,.vote 5 6),(3054,.both 3 4),(4886,.nested 4 5),(7606,.both 5 6),(14611,.late 1 7)],0x10000000c8118e9710000000bedaf25210000000b659d42010000000b1412038100000009e0a1bd2100000009b2af0d0100000008ac7364a100000008668e53a1000000074546ec81000000060f130c81000000041d439741000000063149d90100000004dc6f19010000000410d7302100000003077b21e100000003078449a100000001b0d161c1000000043bc1a04100000003f5c4e701000000027bb17d810000000232d2c74100000001d507982100000000bba0d3c10000000220b2d5a100000000bb911fc100000000bb9872c1000000000000000,0xf660000000010000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,7],⟨[0],[1]⟩⟩,[(2764,.vote 3 4),(39495,.vote 4 5),(30109,.vote 5 6),(2504,.both 3 4),(4007,.nested 4 5),(6237,.both 5 6),(14883,.late 1 7)],0x10000000d402c33610000000cac4ca2e10000000c164e58510000000bb4d446c10000000a97233ce10000000a8575a5210000000961f50ae1000000090e67d74100000007e8657b2100000006792f1e6100000004abc02f6100000006447b364100000004cc19086100000004694fc551000000033caac821000000033c94cf210000000208f585210000000377c7eaf100000001cd84ebc100000001808dfca10000000099d5252100000001cd84e8010000000099daa1810000000099cfa501000000000000000,0x3d9800000004000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,9],⟨[0],[1]⟩⟩,[(36871,.vote 2 3),(21429,.vote 3 4),(15798,.vote 4 5),(4508,.vote 5 6),(256,.successor 3),(3321,.nested 4 5),(6961,.both 5 6),(10857,.late 1 7)],0x10000000b220f1e010000000b84b212f10000000b22ad35e100000008a62b0801000000085a00a0c100000007fa00a37100000006f5a7a70100000006a8df27e10000000591540ba1000000033f7f0a7100000002c8acd4e1000000059150bd1100000003b63319910000000317d22e310000000251de566100000001645bc8d100000000ed8ef1a10000000443c4dcf100000003b633595100000003696ada3100000002c8a736c100000000ed8ef1a100000001644dfd4100000000ed895381000000000000000,0x74c20f00400000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated56 : group56.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group57 : List Query := [
  ⟨⟨[0,0,1,1,7,3,11],⟨[0],[1]⟩⟩,[(32277,.vote 2 3),(21363,.vote 3 4),(20774,.vote 4 5),(7236,.vote 5 6),(2810,.nested 4 5),(5889,.both 5 6),(9651,.late 1 7)],0x10000000a62b2b3010000000a5ca9a1f100000009fd605661000000083a76a10100000007942d49c1000000073cc77391000000066bf5fd4100000006123a8f01000000052afa3d2100000002ef7dc57100000002a902bce100000004e5ff02510000000345bef35100000002d885a4f1000000022745a341000000014f475bd100000000f007dfa10000000323da6e91000000025ae29e4100000000c8f2fda1000000012d7af48100000000c8fca301000000000000000,0xecc0a06c400000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,13],⟨[0],[1]⟩⟩,[(8300,.vote 3 4),(45177,.vote 4 5),(31958,.vote 5 6),(703,.nested 4 5),(1473,.both 5 6),(12388,.late 1 7)],0x10000000ccc1025e10000000c4cfde5b10000000bb11d2c410000000b9f2fb6610000000ab89736d10000000aba4bdd310000000962833fe1000000095874c96100000007fb0f98a1000000064ec16a71000000051fc472e1000000057b114b510000000429a54a110000000429a54a1100000002db523ea100000003abf080d10000000276c19da100000000b8cf21b10000000096cabfc100000000324137a10000000032485081000000000000000,0xe9800000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated57 : group57.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,2,31,31,55,0,0,0,0] [0,0,1,1,7,3,13,15,35,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5))) (Vetted.join (Vetted.all validated6) (Vetted.join (Vetted.all validated7) (Vetted.all validated8)))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))) (Vetted.join (Vetted.join (Vetted.all validated12) (Vetted.all validated13)) (Vetted.join (Vetted.all validated14) (Vetted.all validated15))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated16) (Vetted.join (Vetted.all validated17) (Vetted.all validated18))) (Vetted.join (Vetted.join (Vetted.all validated19) (Vetted.all validated20)) (Vetted.join (Vetted.all validated21) (Vetted.all validated22)))) (Vetted.join (Vetted.join (Vetted.all validated23) (Vetted.join (Vetted.all validated24) (Vetted.all validated25))) (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.all validated27)) (Vetted.join (Vetted.all validated28) (Vetted.all validated29)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated30) (Vetted.join (Vetted.all validated31) (Vetted.all validated32))) (Vetted.join (Vetted.join (Vetted.all validated33) (Vetted.all validated34)) (Vetted.join (Vetted.all validated35) (Vetted.all validated36)))) (Vetted.join (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))) (Vetted.join (Vetted.join (Vetted.all validated40) (Vetted.all validated41)) (Vetted.join (Vetted.all validated42) (Vetted.all validated43))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated44) (Vetted.join (Vetted.all validated45) (Vetted.all validated46))) (Vetted.join (Vetted.join (Vetted.all validated47) (Vetted.all validated48)) (Vetted.join (Vetted.all validated49) (Vetted.all validated50)))) (Vetted.join (Vetted.join (Vetted.all validated51) (Vetted.join (Vetted.all validated52) (Vetted.all validated53))) (Vetted.join (Vetted.join (Vetted.all validated54) (Vetted.all validated55)) (Vetted.join (Vetted.all validated56) (Vetted.all validated57)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H4_R1.H4 := by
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
