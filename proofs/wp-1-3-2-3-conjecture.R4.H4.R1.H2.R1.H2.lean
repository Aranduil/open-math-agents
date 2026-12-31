import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H4_R1_H2_R1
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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,37],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,53],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,5,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,3,5,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,5],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,3,5,5,15,15,31,0,0,0,0] [0,0,1,3,5,7,5,23,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15],⟨[],[0]⟩⟩,[(13056,.height 7),(28042,.vote 4 5),(29422,.vote 5 6),(17400,.vote 6 7),(3902,.nested 5 6),(8178,.both 6 7)],0x10000000dff265b810000000c899d5b810000000c899d5b810000000b14145b810000000bd9b3c6a10000000a370f89810000000829025b8100000006f1c70f41000000046da157e100000003e211cde1000000038a19a7c10000000584b7e1a1000000046d9c772100000002e4c2b2d1000000023f709ea100000001b3e114a1000000013984014100000003453b0b81000000011711a541000000011717c101000000000000000,0x48840000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,21],⟨[],[0]⟩⟩,[(17218,.height 6),(29296,.height 7),(33588,.vote 4 5),(1078,.wait 2 3 2),(16039,.both 4 5),(2782,.successor 5)],0x100000024a6120b910000001f9baf04210000001ef81a11910000001a05e524410000001b564a33a10000001634a6fca100000010ef91ec410000000e36ad9ff100000017c3a282f1000000146f5e77110000000c37f4d601000000125b715ca10000000e8236dc2100000006cfc92d610000000f8c3518b10000000c37f2643100000005ed24ac010000000cd4135781000000099f0b8c3100000003d938cc0100000005c5d5ec3100000003d936d761000000000000000,0x1044000,4⟩,
  ⟨⟨[0,0,1,3,5,5,23],⟨[],[0]⟩⟩,[(16773,.height 6),(28996,.height 7),(36353,.vote 4 5),(15625,.both 4 5),(2253,.successor 5)],0x1000000240f2eeeb10000001f000c1ce10000001ed512117100000019d8774ec10000001a6ee0dca100000015bbde345100000010f8982fc10000000dfb7bcf110000001a555660110000001436af15f10000000c2881c20100000011ba66bfe10000000e3c5c3ce100000006bcd995a100000010c3d6dc710000000c2889c4c100000005fa3f2a01000000095f6d9dc100000003bfc23e0100000003bfc8a6a1000000000000000,0x2044000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31],⟨[],[0]⟩⟩,[(24812,.height 7),(66504,.vote 4 5),(7754,.vote 6 7),(930,.wait 6 7 6)],0x1000000189a2bc48100000015d19d684100000015d9a6f1010000001313c66d010000001306324741000000104c6010610000000dc1db39810000000afe79a1410000000db9c643210000000afe79a1410000000841b2946100000010039df4010000000d5858f6010000000801cefa010000000aad13f8010000000801cefa01000000055689fc01000000003a34e381000000000000000,0x400000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,37],⟨[],[0]⟩⟩,[(28391,.height 4),(3677,.height 5),(38276,.height 7),(19771,.nested 5 6),(9885,.successor 6)],0x100000037a15b5a810000002fc4cc82810000002f5b90d001000000277f01f8010000002b5cdf1ec100000022e6d7a421000000182f1ffa81000000152710b6c10000001b7f9f8e0100000015271635010000000984c3090100000022e6fc43210000001c8e6f8ec10000000fdd58e5210000001527274c010000000fdd5d790100000006588bca01000000152721cdc10000000fdd58e52100000006588820810000000984d1af0100000006588bca01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,39],⟨[],[0]⟩⟩,[(28523,.height 4),(4473,.height 5),(38143,.height 7),(19240,.nested 5 6),(9620,.successor 6)],0x10000003833f36e010000003040a5d5010000002fc0ac9a0100000027cd5f01010000002b90ad730100000023108b9b010000001866bd0a010000001540549c010000001c0d3c7c010000001540549c0100000009902613010000002574951fc10000001cb07239010000000ff03f7501000000165058d7010000000ff03f750100000006601962010000000ff03f750100000006601962010000000660196201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,47],⟨[],[0]⟩⟩,[(10759,.height 5),(53019,.height 7),(24148,.nested 5 6),(12074,.successor 6)],0x1000000356a33b4010000002e497fae0100000030d6c1910100000029b60d8b01000000292ef49501000000249b827201000000239c18b4010000001e818d9b0100000016e13aaf01000000124dc88c010000000dba566901000000249b8272010000001e818d9b0100000016e1285f81000000124dc88c010000000dba5669010000000926e446010000000926d5a001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,53],⟨[],[0]⟩⟩,[(27863,.height 4),(57379,.height 7),(14758,.gap 4 6)],0x1000000406580160100000036deb5080100000036deb508010000002d57e9fa01000000321b4f810100000028948473010000001a4a53de010000001586ee57010000002c07d1f00100000021f4489c010000000ff06b67010000002fd142350100000025cd7c8601000000133ce10b0100000024a43c55010000001bf08eb0010000000cd340b2010000000e4a3095010000000986cb0e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,55],⟨[],[0]⟩⟩,[(28667,.height 4),(57111,.height 7),(14222,.gap 4 6)],0x100000040b22cfe01000000371c0c2801000000371c0c28010000002d85eb52010000003250fbbd0100000028badae7010000001a59a9a601000000158e993b010000002cba78cd010000002212f42c010000000ff8164b01000000317de1420100000025c85fee010000001325e05f01000000271d9490010000001bf08eb0010000000cc3eaea01000000099620d601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,5,63],⟨[],[0]⟩⟩,[(55640,.height 7),(44360,.vote 4 5)],0x100000037f6dbc80100000031befc4001000000311ae7db010000002ae30853010000002b871cb801000000254f3d30010000001f175da80100000018df7e20010000001f175da80100000018df7e200100000012a79e9801000000254f3d30010000001f175da80100000012a79e980100000018df7e200100000012a79e98010000000c6fbf1001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,0],⟨[],[0]⟩⟩,[(33130,.height 7),(26700,.gap 4 6),(8594,.both 5 6),(31576,.nested 6 7)],0x100000018968932e10000001400d472e10000001400d472e10000000f6b1fb2e1000000127b970f810000000df0910bb1000000063fb632e100000004ca0ae8210000000cb67fafe10000000928bdae8100000001c4f009410000000ae7e7a49100000002c1bcd54100000006a9a0a0010000000058ebac0100000016d9eed6e10000001270afece10000001270afece10000000e077102e10000001117e85f810000000cb95831b10000000534f32ee100000003ebbdba210000000b7f46d5e1000000081dfaaa81000000011318b1410000000a099a7691000000020fe57d4100000005f7c94801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,7,0],⟨[0],[]⟩⟩,[(22167,.height 6),(14665,.vote 3 4),(12088,.vote 4 5),(22638,.vote 5 6),(6737,.gap 3 5),(6275,.both 4 5),(15430,.nested 5 6)],0x100000013d00466c100000013d00466c100000010e773454100000011f75ea8e10000000f0ecd87610000000b165102410000000908e32ea100000009af4afd610000000787735a510000000484775be100000007875bc73100000003c3ade39100000003c3bc4f0100000001817e86010000000e705da7410000000c488bc8c10000000c488bc8c10000000a20b9ea410000000b30a54de10000000908d36f6100000005d1162d410000000484679ca1000000052acf6b6100000003c3b70b5100000001817a4fe10000000484647fc1000000018172fce100000001817e8601000000000000000,0x24000,4⟩,
  ⟨⟨[0,0,1,3,5,7,1],⟨[],[0]⟩⟩,[(700,.height 4),(37111,.height 7),(15114,.vote 6 7),(10748,.gap 4 6),(10665,.both 5 6),(25662,.nested 6 7)],0x10000001fd85507410000001c97f3cb010000001b1ad871b100000017989cef3100000017cb0ed21100000013313a5d6100000010487a7cb10000000ccb8829d100000010753e92b10000000ccb78188100000007ad50c3a10000000b83ee28f10000000665c8a8c10000000665b89781000000028f1df601000000125b7bf3010000000ea3b412310000000ed625f5110000000b83e07b61000000089b209ab10000000665bd42d100000008c7e4b0b10000000665ad3181000000028f14d7a10000000665b65941000000028f1c2aa1000000028f0f5001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,3,5,7,2],⟨[],[0]⟩⟩,[(8929,.height 4),(22238,.height 7),(13040,.vote 4 5),(15391,.vote 5 6),(18775,.vote 6 7),(8318,.both 5 6),(13308,.nested 6 7)],0x10000001cd4e414f10000001966614c01000000199e038ce100000015c321f2e100000016636e2121000000132695fe510000000eb2166c810000000bf9a66e410000000c17be339100000009fab4a1f100000005fcd7cec100000009fabb766100000004fd66e2f100000004fd600e8100000001fefa8c010000001047d67e810000000d6c722a810000000bf976c3c100000007b5a9828100000005fcb6ca4100000004fd4243f100000001fee2b6c100000005fcce9f8100000001fef15cc100000001feebe601000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,3,5,7,3],⟨[],[0]⟩⟩,[(8540,.height 4),(21269,.height 7),(20849,.vote 4 5),(14231,.vote 5 6),(14427,.vote 6 7),(7955,.both 5 6),(12729,.nested 6 7)],0x10000001bbc948f410000001867bcec410000001867bcec41000000156df0c80100000016108d1d210000001316c0f8e10000000e0e2a84810000000b74110ba10000000b90db1ac1000000098b6189f100000005ba0ac661000000098b45053100000004c5a2829100000004c5a8240100000001e8a9a8010000000cd6f554010000000b741a58e1000000075fd8b88100000005ba1413a100000004c5b965f100000001e8b7766100000005b9f3f5c100000001e8a526e100000001e8a9a801000000000000000,0x18,3⟩,
  ⟨⟨[0,0,1,3,5,7,5],⟨[],[0]⟩⟩,[(7182,.height 4),(21626,.height 7),(18653,.vote 4 5),(15483,.vote 5 6),(13901,.vote 6 7),(1129,.both 4 5),(8793,.both 5 6),(13233,.nested 6 7)],0x100000019e94e612100000016b11a492100000016b11a4921000000137b45f7710000001659b77a4100000012c2dd09810000000d061e3ad10000000b41b2e9810000000c0828159100000009616fc47100000005a0d7802100000009615d6de100000004b0a5ba9100000004b0b2cfc100000001e04056010000000de895f7410000000b41dbb18100000005a0f1e781000000066767139100000004b0ceed7100000001e056d42100000005a0d7352100000001e0443f4100000001e04eb6a1000000000000000,0xa20,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,3,5,5,15,15,31,0,0,0,0] [0,0,1,3,5,7,5,23,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.split [.reserve,.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,5,15,15,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,143],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,207],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,239],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,15,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,15,21,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,149],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,151],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,181],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,183],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,21,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,15,23,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,151],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,183],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,23,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,15,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[11]⟩,⟨[0,1,2,3,5,7,11],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[11]⟩,⟨[0,1,2,3,5,7,11],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,31,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,5,15,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,15,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,21,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,117],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,119],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,21,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,23,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,119],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,23,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,7],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,5,31,11,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,139],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,143],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,11,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,5,31,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[11]⟩,⟨[0,1,2,3,5,7,11],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[11]⟩,⟨[0,1,2,3,5,7,11],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,143],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,15,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,5,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,23],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,5,31,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,31,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,5,31,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,127],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,5,37],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,53],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,5,63],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,7,3],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,7,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,23],false⟩ [⟨[0,1,2],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,3,5,5,15,15,31,0,0,0,0] [0,0,1,3,5,7,5,23,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,15,31],⟨[0,1,2],[]⟩⟩,[(4104,.height 8),(22966,.vote 1 2),(7060,.vote 3 4),(19755,.vote 4 5),(18035,.vote 5 6),(14698,.vote 6 7),(8157,.vote 7 8),(1026,.both 5 6),(1642,.nested 6 7),(2556,.both 7 8)],0x10000000568196dc1000000058401a021000000050c6eb481000000047d443dc1000000041d48dd41000000036dc08c610000000315b09a610000000307953e41000000029564b621000000023d54c42100000001f88bb601000000027e9ab52100000002268ac32100000001e721adc100000001fe72dda10000000195e884b10000000121de0a410000000105b4108100000002047afac10000000168914791000000010822ce6100000000caf93fb10000000127cc84e100000000caf017f1000000008a3da4c1000000006353b981000000017a46584100000000bd268141000000009d9734f1000000003f0c9d8100000000bd207fc1000000003f0d4641000000003f05f341000000000000000,0x6021ab20c000039c1040d200100004000002c00401a806031a90668900000000000000000000000000001400701cc00831c8109071c9c22040100000000200000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,37],⟨[0,1,2],[]⟩⟩,[(5390,.height 7),(4192,.height 8),(23995,.vote 1 2),(3239,.vote 3 4),(30664,.vote 4 5),(17671,.vote 5 6),(8860,.vote 6 7),(2395,.nested 4 5),(1198,.successor 5),(2395,.nested 6 7)],0x100000009daa2ad8100000009961b57c100000008fbe5cdc100000008801295c100000007b277164100000005f5010041000000055acb764100000005051b6d4100000007784fb26100000006518c1a210000000505039f8100000004de8299110000000415305c010000000358b7272100000003ae722ca1000000023b3678010000000302fee0c100000001ac5ddd8100000004af46c54100000002ad4b2e410000000302e3698100000001ac46fa210000000257b69c81000000010108c80100000001ac46fa2100000000ab516c0100000005697ce7f10000000471d602c10000000358b293410000000325579a41000000028b22104100000002020de68100000001ac5949a100000000ab60120100000001ac42664100000000ab4dc28100000000ab4dc281000000000000000,0x181960316b29366d9658696c8020000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,39],⟨[0,1,2],[]⟩⟩,[(5118,.height 7),(3981,.height 8),(13256,.vote 3 4),(36155,.vote 4 5),(20946,.vote 5 6),(12024,.vote 6 7),(2834,.vote 7 8),(2275,.nested 4 5),(1137,.successor 5),(2275,.nested 6 7)],0x10000000b0e28dfc10000000be1a3ab010000000aac8350c1000000090582bdc10000000842429c4100000006ec9520c10000000608cd5c4100000005b7769b4100000008127a3fe100000006dd5292a10000000567118d41000000058799304100000004a3cdc24100000003d047fa81000000037ecf59a10000000239669a01000000032d95e4a100000001e825d2010000000472f75141000000028ad8d24100000002dc43b7810000000196d1d021000000023971968100000000f40b96010000000196d1d02100000000a2bc2801000000045261f2a1000000032d7f0141000000026a3b364100000001e81382810000000196bf80a100000000a2ad82010000000196cd3c4100000000a2b87e8100000000a2b87e81000000000000000,0x306660337597cd3760820a6f8069684c0c0000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,15,47],⟨[0,1,2],[]⟩⟩,[(4157,.height 7),(3841,.height 8),(13235,.vote 3 4),(33110,.vote 4 5),(21819,.vote 5 6),(14327,.vote 6 7),(5500,.vote 7 8),(1848,.nested 4 5),(316,.successor 5),(1848,.nested 6 7)],0x10000000a118d84010000000a77ce4601000000097cb8ee010000000847e7500100000007868e3e0100000006f478c801000000062a1542010000000575f3fa0100000007c757ef8100000006a97857810000000556b5ee010000000593e11c0100000004b818760100000003e9879a0100000002f988648100000001f13799010000000342a1c581000000021786ba0100000003bfe6dd0100000002336bd70100000002bb17490100000001a15a0a8100000001f1463f0100000000e8f91d0100000001a15a0a8100000000c9b3be010000000294c0d501000000018c6c6001000000014a606a8100000000841f3e01000000014a72ba0100000000842de40100000000842de401000000000000000,0x9180046a98640646a60244480d351802445013400003000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,53],⟨[0,1,2],[]⟩⟩,[(4294,.height 7),(2386,.height 8),(23659,.vote 3 4),(37499,.vote 4 5),(20545,.vote 5 6),(9174,.vote 6 7),(534,.vote 7 8),(1909,.nested 6 7)],0x100000007f6dd7681000000080484f2410000000745672a410000000678a1e68100000005c72b9a4100000004ecb787c10000000471dd55c1000000042da112c100000004e067acc1000000042149e4c1000000036fd39881000000040ee751f1000000036e81760100000002d85936e100000002442c2b8100000001d649110100000001d6491101000000016c2a5181000000033337d941000000022225d7c100000001c71d664100000001555681e1000000015551ee0100000000cccac20100000000cccac2010000000088872c01000000028188c9c10000000206ae97c100000001997be181000000008878860100000000888ad581000000000000000,0x30158012430600080004a000f01800040900e0000000000010000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,55],⟨[0,1,2],[]⟩⟩,[(4194,.height 7),(2330,.height 8),(23383,.vote 3 4),(37028,.vote 4 5),(20694,.vote 5 6),(9564,.vote 6 7),(944,.vote 7 8),(1864,.nested 6 7)],0x100000007eb8cbc0100000007f8e1d201000000073e3a9e0100000006763e540100000005c8ec36010000000536444401000000047b9d10010000000438f3a20100000004ca93e801000000040fecb40100000003629a96010000000438f3a201000000037e4c6e0100000002eba47c010000000236a0270100000001d2a2020100000001d2a202010000000175d23e01000000031ff1280100000002154b700100000001bc698801000000014d4f2601000000014d4f260100000000c7fc4a0100000000c7fc4a01000000008552dc0100000001faa14401000000018ff89401000000008552dc01000000008552dc01000000000000000,0x680ac00921818000000128003c0c00020480700000000000040000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,63],⟨[0,1,2],[]⟩⟩,[(3650,.height 7),(2028,.height 8),(22282,.vote 3 4),(32830,.vote 4 5),(21754,.vote 5 6),(12434,.vote 6 7),(3400,.vote 7 8),(1622,.nested 6 7)],0x1000000074c2d2c810000000757c7250100000006b5543b01000000060747588100000005706e670100000005366c8c810000000493f9a281000000041454a201000000042b8c3c81000000038919528100000002f240610100000003f186b881000000034f13ce8100000002b83add0100000001ed2ee2010000000196269c010000000196269c01000000015c21180100000002b8288d8100000001d019d0810000000182c473810000000122126c4100000001221b940100000000ae108c0100000000ae108c0100000000740b0801000000015c19c50100000000740b0801000000007403b501000000000000000,0x3812c0012088800000800180000c000020090241c00000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,15,79],⟨[0,1,2],[]⟩⟩,[(2620,.height 7),(4655,.height 8),(18803,.vote 3 4),(33322,.vote 4 5),(24358,.vote 5 6),(7718,.vote 6 7),(2096,.nested 4 5),(4393,.both 5 6),(2035,.successor 6)],0x10000000885ca3681000000092a2afb110000000841cc83c100000006e582d48100000006710f952100000003f3ef19f100000003a17ab3f10000000419674fe10000000510c8b35100000004735ed95100000003b578731100000002b91d13510000000266a8ad510000000257a9f2a100000004645cc3e100000002a29e8ff100000002a2a114010000000176cb440100000003ce6e8121000000020cb123e100000001f3b7bb1100000000e0deaea100000002ed9256910000000176c92b410000000176cb44010000000095eae80100000002ed9256910000000176c92b410000000176cb44010000000095eae80100000001c1bd5d410000000095e93aa10000000095eae801000000000000000,0x100c31a142316001431b2364430000040000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,95],⟨[0,1,2],[]⟩⟩,[(2688,.height 7),(3847,.height 8),(20273,.vote 3 4),(31996,.vote 4 5),(29355,.vote 5 6),(8177,.vote 6 7),(2504,.both 5 6),(1160,.successor 6)],0x10000000807153601000000084299328100000007825d7301000000069125ac010000000601e5f40100000004a7d1f28100000004347e0581000000043486500100000003f45aeb81000000038106fe810000000300ee824100000003275a738100000002b4068681000000026726ac0100000003ce06140100000002b40e7e8100000002009725010000000180733081000000034dc27401000000021a31d001000000013381824100000000e6a12c01000000026727a381000000018073fec100000000e6a087010000000099c05a010000000180864e410000000099cf00010000000099cfa501000000000000000,0x7f00c308c10080041000000000000000000000000000000000000000000000,11⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,111],⟨[0,1,2],[]⟩⟩,[(3048,.height 7),(5294,.height 8),(17857,.vote 3 4),(32650,.vote 4 5),(31049,.vote 5 6),(7473,.vote 6 7),(2438,.nested 4 5),(191,.successor 5)],0x1000000098701fc8100000009e29e228100000008dd0c770100000007a9acb88100000006d1e92001000000065e5a9b01000000059290320100000004c6c5c90100000007f5f141c100000006b58cfe4100000005281e7081000000053c6af9010000000453374401000000036a038f0100000003f9dbe6410000000293af650100000003c12cca81000000024701448100000003c11328010000000264584101000000031ce5208100000001b5fe7701000000029d142e0100000001405947010000000246f81cc10000000123fefa0100000001b3fbf04100000000ae68700100000000ae611d01000000000000000,0x1804200c10008248000020000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,127],⟨[0,1,2],[]⟩⟩,[(3155,.height 7),(3155,.height 8),(16914,.vote 3 4),(36537,.vote 4 5),(30588,.vote 5 6),(9651,.vote 6 7)],0x100000007c1d6060100000007c1d60601000000070d4e34010000000658c6620100000005a43e900100000005a43e900100000004efb6be01000000043b2eec01000000052be4040100000004775c32010000000386a71a01000000043b2eec010000000386a71a0100000002d21f480100000002ff413c810000000259c4bc010000000259c4bc0100000001c3538d010000000277db5f0100000001c3538d0100000001690fa401000000010ecbbb0100000001c3538d01000000010ecbbb01000000010ecbbb0100000000b487d20100000000b487d201000000000000000,0x800820c1000824800002000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,143],⟨[0,1,2],[]⟩⟩,[(3576,.height 4),(21704,.height 8),(9649,.vote 6 7),(5679,.successor 3),(6119,.nested 4 5),(16158,.both 5 6),(20957,.nested 6 7),(10478,.successor 7),(5679,.slope 1 2)],0x10000001411f725910000001370120d31000000122eebb23100000010e59f4481000000122b2f35410000000e6b774ce10000000d2a50f1e10000000c36a8f9c10000000e6b5c02a10000000d2a35a7a10000000c3686dcf10000000966c6402100000008259fe52100000007832bfa410000000dccc63111000000085d2ce921000000085d03f9c100000003c37a640100000011906baca10000000b4aa593810000000b4a7ca4210000000645e1e3d10000000b4a8d1ee10000000645ef9f710000000645cd82a100000002825b5c010000000b4a8a1c410000000645ed1d410000000645cb00710000000282595a410000000645d8bc1100000002826456c10000000282490c81000000000000000,0x20000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,15,159],⟨[0,1,2],[]⟩⟩,[(23116,.height 8),(13637,.vote 4 5),(16360,.vote 6 7),(2468,.successor 3),(12338,.both 5 6),(19742,.nested 6 7),(9871,.successor 7),(2468,.slope 1 2)],0x100000016b8607c9100000015fe8c8931000000148393ef310000001499c6f40100000014b3c2b4c1000000117cdf50610000001001e6b6610000000f97ed56610000000d0bff22210000000b910688210000000b4a658c410000000b910ddb210000000a1615412100000009cf7445410000000ded2fee5100000009de4510e100000005ebc51c010000000470d3d501000000124cf540210000000d52958e4100000009de6606610000000766cefa510000000b646d6fe10000000766b383110000000470d3d50100000002f5e28e010000000766cc1a6100000002f5f63a4100000002f5e04141000000000000000,0x4800000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,175],⟨[0,1,2],[]⟩⟩,[(29124,.height 8),(12419,.vote 6 7),(13751,.nested 4 5),(1012,.successor 5),(10924,.both 5 6),(21847,.nested 6 7),(10924,.successor 7)],0x100000019b81c62a100000018f8e58a61000000170d257fa100000017cc65d041000000170d3476410000001149d920610000000f5e1915a10000000f5e1e93e1000000170d268f81000000152165e38100000015217397a10000000f5e18e3010000000d725837010000000d725d14010000000f5e2e7c6100000007af136c610000000cce7b61c100000005c350aa0100000015214bd2610000000cce50f5c10000001149cf24c1000000099abd35010000000cce68d28100000005c340c181000000099ad117a100000003d7815801000000099acaf0a100000003d77c6c0100000003d78c5481000000000000000,0x8000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,191],⟨[0,1,2],[]⟩⟩,[(24193,.height 8),(20699,.vote 4 5),(7291,.vote 5 6),(27080,.vote 6 7),(13825,.nested 6 7),(6912,.successor 7)],0x1000000190063e0c100000018f18fd3b10000001645a1eb8100000016561bc12100000014ca9442e1000000152dd1aff100000012b60a000100000011a348c7e100000013b2e39d4100000010feb8ca410000000f73314c0100000011c47d73c10000000f1052a0c10000000d84cb22810000000b9659fc8100000007b994fc8100000007b994fc8100000005cb2ed30100000012dc52b8610000000db0b533410000000ce01c524100000009a815b2e100000009a8111f0100000005cb3d790100000005cb3d790100000003dcd3a60100000003dcd74f81000000000000000,0x82000000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,207],⟨[0,1,2],[]⟩⟩,[(21920,.height 8),(2941,.vote 4 5),(13265,.vote 6 7),(4377,.both 1 2),(6056,.successor 3),(8361,.nested 4 5),(17524,.both 5 6),(17834,.nested 6 7),(6365,.successor 7),(1358,.slope 1 2)],0x100000012f47d84610000001295a14851000000116a7e90c10000000f1455aaa1000000103f6107c10000000d6b53b3810000000c402b54c10000000a7f9c77810000000d6b5728810000000c403084410000000a7fa0c9c100000008bf34d061000000079421afc100000006691564810000000de951f301000000088c12cac1000000088c17fa4100000004130b0b010000001201d3af010000000b751e3b810000000b75236b010000000691a722810000000cb75db88100000007441856a100000007441ca8e1000000037a107201000000065542ad0100000002560306810000000256067b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,223],⟨[0,1,2],[]⟩⟩,[(19549,.height 8),(13682,.vote 4 5),(32889,.vote 6 7),(3745,.successor 3),(11234,.both 5 6),(11323,.nested 6 7),(3833,.successor 7),(3745,.slope 1 2)],0x100000013a6998c21000000138caa10f100000012339635d1000000102df7f701000000102e005f810000000f3bf11c210000000de2e10a610000000bdd4d18c10000000b30d471d100000009d7c96b81000000087eb969b100000009d7cd34e1000000087ec320e10000000725b503c10000000d9af618d10000000987a29be10000000600fc04810000000473a8ee010000000ffbd86b710000000b75cd4e41000000081272e831000000061b3b3dc10000000c0211a22100000007c2ac3d110000000544ea4401000000038346d80100000002b20fbf41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,239],⟨[0,1,2],[]⟩⟩,[(24567,.height 8),(11645,.vote 4 5),(6622,.vote 5 6),(36109,.vote 6 7),(14038,.nested 4 5),(7019,.successor 5)],0x100000017e1a5fe810000001816b11881000000165000f301000000164a53178100000014b8ae0c01000000103e82db810000000e77d2b6010000000ce07fcf0100000015928bf901000000139c7aeb8100000010ab68aa410000000dba5dbc010000000bc450580100000009ce42f4010000000fb063cd0100000007d83590010000000d12f8f38100000005e2282c0100000010cc93440100000008f46507010000000d12f8f38100000005e2282c010000000dba56690100000005e2282c0100000009ce39cc4100000003ec1ac80100000003ec137501000000000000000,0x100000040000080000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,15,255],⟨[0,1,2],[]⟩⟩,[(20746,.height 8),(40924,.vote 4 5),(10173,.vote 5 6),(28158,.vote 6 7)],0x100000018471603010000001809c4614100000015f589c50100000015f589c50100000013a3fd87010000001366abe541000000115de2f9010000000f9ddd5e81000000128c61f001000000103ad5b2010000000de9497401000000103ad5b2010000000de94974010000000b97bd36010000000de9497401000000094630f801000000094630f80100000006f4a4ba010000000f9ddd5e810000000afac4e281000000094630f80100000006f4a4ba010000000b97bd360100000006f4a4ba0100000006f4a4ba0100000004a3187c01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,3],⟨[0,1,2],[]⟩⟩,[(2254,.height 5),(6072,.height 8),(24115,.vote 3 4),(23149,.vote 4 5),(18683,.vote 5 6),(8298,.vote 6 7),(13372,.vote 7 8),(80,.successor 4),(1803,.nested 6 8),(2174,.both 7 8)],0x10000000a0a892f6100000009f0c17e210000000911b9d4c1000000080b2eda21000000070dcb9f810000000646f011c100000005cb562f410000000509dd6a4100000004e6fb7a810000000448709b210000000386f64a810000000465f4650100000003c76b11410000000305f24c410000000386f148f10000000284f8ebd1000000020401a941000000018300c24100000003489a790100000002c56023f10000000284e52eb1000000020c034cc100000001adf53761000000014279d09100000001427e647100000000810522c100000006c3e7cd81000000060b9b04410000000545929b010000000488b1f1c10000000386bf12e10000000305c8df4100000002445c102100000001c36450e10000000203d917a10000000182e2e4010000000203e4c46100000001426c14f100000000c174d2610000000080f67cc100000001c3605e410000000182e5690100000000c170dfc10000000080f5ea810000000080f99401000000000000000,0x246000000000f001800000d800038060001c00008000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,5],⟨[0,1,2],[]⟩⟩,[(13452,.height 8),(24071,.vote 1 2),(10804,.vote 3 4),(3784,.vote 5 6),(16888,.vote 7 8),(9162,.both 1 2),(766,.both 3 4),(623,.successor 4),(3910,.both 5 6),(7284,.both 6 7),(9255,.nested 7 8)],0x10000000968a518310000000f16e7b4910000000b0e2bad4100000008496a37310000000939947f910000000cf8d96d41000000084948827100000007813b8ca10000000b9139840100000007f96b138100000005f107fe81000000099c9ee1e100000005f0e3652100000004b0c3519100000005f115bfc100000004b0cec7f100000003c0ae45c100000002d0784b010000000960419c410000000528c4e4b100000004b0c3af510000000654117b21000000032075576100000002585e5151000000025869c7b100000000f0277e010000000a66223e9100000006d579f64100000005cb6781a100000009604455c10000000528c729f100000004b0c5f491000000075887cd010000000438cd1b810000000320918481000000065414a8e100000003207810e1000000025860969100000003209f45c100000002586c0cf100000001684b8ac100000000f0294f0100000006a54d7bb10000000348799e6100000002d0750e41000000040fce7bc100000001682f3be100000000f023f64100000000f02d21c1000000000000000,0x8120800001040000000020000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,7],⟨[0,1,2],[]⟩⟩,[(2174,.height 5),(2174,.height 6),(4117,.height 8),(22904,.vote 3 4),(26658,.vote 4 5),(20020,.vote 5 6),(9181,.vote 6 7),(10596,.vote 7 8),(77,.successor 4),(2097,.both 7 8)],0x1000000099d90b63100000009af3253d100000008bf37baa100000007b931b03100000006cd9f0501000000063f97b3610000000596a0c30100000004dc064f6100000004d330c28100000004216903510000000366cf82810000000456ced9c100000003a50627c100000002ea6bb4210000000366ce1641000000026e03a11100000001f19c80e1000000017536cce10000000347c5bbc100000002ac31bd01000000026dfee30100000002124015a1000000019eab3071000000013700a101000000013700a101000000007c6799a100000005d4ca20e1000000045f9904e10000000366ce8fb100000002ea67e8e1000000022fca9cd100000001b364e8d100000001f19b8e11000000017534e74100000001f197c2d1000000013700a10100000000ba9980d1000000007c6799a100000001b363f6010000000175311c0100000000ba988e01000000007c65b401000000007c65b401000000000000000,0x21800020000006800600000d8000e5900c000038000040000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,11],⟨[0,1,2],[]⟩⟩,[(1339,.height 5),(1339,.height 6),(3183,.height 8),(18480,.vote 3 4),(27706,.vote 4 5),(20805,.vote 5 6),(14207,.vote 6 7),(11600,.vote 7 8),(1339,.both 7 8)],0x100000006e6a63f7100000006e53dd601000000063d8e97010000000598b02af100000004ee30190100000004991f5e310000000414ee6d4100000003992ff5210000000393eceb9100000003128ccd910000000293fd828100000003441f3a5100000002bfee4961000000023e8e2b61000000027a182d9100000001dc731f01000000018b9ba0a100000001308aa3a100000002905cb721000000021dfabe4100000001aa402cd1000000019e05aee10000000142f4b1e100000000eab487d100000000eab487d1000000006f255de1000000033562a6a100000002c27543a100000001dc9a7da1000000010efab9f100000000f11e11c1000000013549daf100000000c695b4510000000075be35f100000000523fe7e100000000e5dac601000000004c9e4201000000004c9e4201000000000000000,0x1e0030000b87c20000632008200000000010082450000e000116710104481080000000000020000000020000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,15],⟨[0,1,2],[]⟩⟩,[(1360,.height 5),(1360,.height 6),(3310,.height 8),(19033,.vote 3 4),(28283,.vote 4 5),(19711,.vote 5 6),(14357,.vote 6 7),(11226,.vote 7 8),(1360,.both 7 8)],0x1000000071abc3101000000071d985201000000067113480100000005c1b21d01000000051809340100000004c1a2f10100000004392ab60100000003b946de0100000003b6234101000000033087270100000002adc72e010000000362e09b0100000002da6860010000000254cc460100000002902b0d8100000001eef2c981000000019cd6b801000000013e238e0100000002a52194c1000000022e90c60100000001b672eb8100000001ae706e81000000014fbd448100000000f3e63b8100000000f3e63b8100000000754cb60100000002cd89a60100000001e414060100000001133ab10100000000f4e62401000000013a23a10100000000c9b30281000000007796f10100000000538a220100000000e975a001000000004dd1e001000000004dd1e001000000000000000,0xe0000aa4e790000320040000000000330060000c0065788002301100000000000000000800000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,21],⟨[0,1,2],[]⟩⟩,[(7174,.height 8),(25413,.vote 3 4),(23189,.vote 4 5),(18197,.vote 5 6),(8510,.vote 6 7),(6014,.vote 7 8),(29,.both 1 2),(424,.both 3 4),(2165,.both 5 6),(4034,.both 6 7),(4850,.nested 7 8)],0x10000000921195121000000095401c77100000008806c524100000007865a810100000006d940742100000006c104a39100000005f9849eb100000005320dcfa100000003eb8fe371000000035a78d95100000002c964b88100000004ad06561100000003e585d751000000031e0841e1000000033624f4f10000000298fb787100000001a72eea21000000018eff8a41000000031deec0a100000002db7141d10000000299001f110000000213f5847100000001bb4d7bc1000000014c7ee4b1000000014c75c1a10000000084faf80100000004281dcb9100000003a31b42b1000000031e21efa100000002991a76110000000214177351000000018f1759e1000000014c880c710000000085099a410000000213f7629100000001d179a6d1000000018f0520e10000000109fda75100000000c77f71b100000000850425610000000084fcd621000000000000000,0x2300000002429220000682a44481208090a10008010180000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,23],⟨[0,1,2],[]⟩⟩,[(1633,.height 5),(1633,.height 6),(3859,.height 8),(24515,.vote 3 4),(26136,.vote 4 5),(19822,.vote 5 6),(11819,.vote 6 7),(9060,.vote 7 8),(1521,.both 7 8)],0x1000000085c903261000000085c9032610000000790b7236100000006c4de146100000005f9050561000000059b941f610000000504d91d01000000046152e76100000004524e2a4100000003b52d8e4100000003180cf24100000003fd7c67c100000003605bcbc100000002bcd596210000000301cd9c21000000024808951100000001ddcbba410000000175c92ae100000002ccbc4fc1000000023c58e081000000020da06d8100000001e43190d10000000175c7e4a10000000124062e810000000124062e81000000008c2da5a1000000028e0bb3b100000002309c50e10000000175bc081100000001184ca54100000000e9967701000000005d6ddfa100000001470b2501000000011852b201000000008c295901000000005d70e601000000005d70e601000000000000000,0x1a380000000000444008080001006984804c680c410000440a120200020000c000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,31],⟨[0,1,2],[]⟩⟩,[(4714,.height 8),(18178,.vote 3 4),(25338,.vote 4 5),(20541,.vote 5 6),(15314,.vote 6 7),(11140,.vote 7 8),(873,.both 5 6),(1626,.both 6 7),(2276,.both 7 8)],0x1000000063f5e1a61000000064bf73d1100000005c342e8c10000000531a15e6100000004b1da4021000000046401375100000003ede853f10000000395ef04a10000000367ef519100000002fa0afe91000000029167f50100000003422f6df100000002cc168a910000000260082de10000000263d99af100000001fab9b37100000001ab1cbc21000000015fc159c100000002585824b100000001eb1ad6e100000001835e579100000001a9e3e881000000014e98538100000000fd57453100000000fd6039610000000095135e810000000141a18aa100000000a0ce1261000000008609473100000000359a9cc100000000a0d1b461000000003598d8e10000000035a002a1000000000000000,0x7869c00008270000000000b840908180005f0a6302c319200940000002c0000000200000000000000000000000000000000000000000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,37],⟨[0,1,2],[]⟩⟩,[(3595,.height 6),(3595,.height 7),(3595,.height 8),(27404,.vote 3 4),(38313,.vote 4 5),(18707,.vote 5 6),(4792,.vote 6 7)],0x10000000c0d7fb2010000000c0d7fb2010000000ad8efff0100000009a4604c01000000086fd09901000000077fd29c0100000006d483a1010000000606ce7f0100000006875fb441000000057dab1301000000046b643b0100000006208523410000000516d08201000000040489aa01000000039daf190100000002adb11c0100000002adb11c01000000020244d501000000040489aa01000000039daf19010000000336d488010000000336d4880100000002adb11c01000000020244d50100000001348fb30100000000cdb52201000000046b643b01000000039daf190100000002cff9f701000000040489aa010000000336d4880100000002691f660100000001348fb30100000000cdb52201000000019b6a440100000001348fb30100000000cdb52201000000000000000,0xc1ad8800324080c320c05001001000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,39],⟨[0,1,2],[]⟩⟩,[(3426,.height 6),(3426,.height 7),(3426,.height 8),(26894,.vote 3 4),(37749,.vote 4 5),(19245,.vote 5 6),(5833,.vote 6 7)],0x10000000b7c8f34010000000b7c8f34010000000a5680e2010000000930729001000000080a643e0100000007a85f7801000000068251260100000005be479a010000000661a4e401000000053b969201000000043634820100000005ffa01e0100000004d991cc0100000003d42fbc0100000003722af601000000028d752801000000028d75280100000001ea17de01000000043634820100000003722af601000000031026300100000003517eb401000000028d75280100000001ea17de0100000001260e520100000000c4098c0100000003722af60100000002ae216a010000000310263001000000024c1ca40100000001260e520100000000c4098c0100000001260e520100000000c4098c01000000000000000,0x835b08060003190451400400400000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,47],⟨[0,1,2],[]⟩⟩,[(2799,.height 6),(2799,.height 7),(2799,.height 8),(24853,.vote 3 4),(41596,.vote 4 5),(18556,.vote 5 6),(6598,.vote 6 7)],0x1000000096266a601000000096266a6010000000872292f010000000781ebb8010000000691ae41010000000691ae410100000005a170ca0100000004b133530100000005515c4d0100000004611ed6010000000370e15f01000000050147d00100000004110a59010000000320cce20100000002d0b865010000000215ddec010000000215ddec01000000019066710100000003c0f5dc010000000320cce2010000000280a3e80100000002d0b8650100000002308f6b01000000019066710100000000f03d770100000000a028fa0100000002308f6b0100000001e07aee0100000000f03d770100000000a028fa0100000000a028fa01000000000000000,0x41a6f0820830020006301929208d0001000080000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,53],⟨[0,1,2],[]⟩⟩,[(2492,.height 6),(2492,.height 7),(2492,.height 8),(26947,.vote 3 4),(30791,.vote 4 5),(21060,.vote 5 6),(10602,.vote 6 7),(3123,.vote 7 8)],0x10000000930ca74010000000930ca7401000000085ae69801000000078502bc0100000006af1ee0010000000656afb70100000005c817cf0100000005035728010000000591ef100100000004bc0b340100000003e62758010000000503572801000000042d734c0100000003578f70010000000281ab940100000001f313ac01000000023a5fa00100000001abc7b80100000002c8f788010000000281ab9401000000023a5fa001000000023a5fa00100000001db4fb00100000001647bc40100000000d5e3dc01000000008e97e80100000002c8f78801000000023a5fa00100000001abc7b801000000008e97e801000000011d2fd00100000000d5e3dc01000000008e97e801000000000000000,0x2410001881202014b410901440045000400000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,55],⟨[0,1,2],[]⟩⟩,[(2373,.height 6),(2373,.height 7),(2373,.height 8),(20170,.vote 3 4),(33084,.vote 4 5),(22448,.vote 5 6),(13597,.vote 6 7),(3584,.vote 7 8)],0x100000008c0703f0100000008c0703f0100000007f4c322010000000729160501000000065d68e801000000065d68e8010000000591bbcb0100000004c60eae01000000054dd76c0100000004822a4f0100000003b67d320100000004c60eae0100000003fa619101000000032eb47401000000026307570100000001db3e9901000000021f22f80100000001975a3a0100000002ead015010000000263075701000000021f22f801000000024c65e20100000001c49d2401000000015375db0100000000cbad1d010000000087c8be01000000021f22f80100000001975a3a010000000087c8be0100000000cbad1d010000000087c8be01000000000000000,0x1cd420d000002204019602422000000040000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,63],⟨[0,1,2],[]⟩⟩,[(1751,.height 6),(1751,.height 7),(2181,.height 8),(17943,.vote 3 4),(33118,.vote 4 5),(22480,.vote 5 6),(15448,.vote 6 7),(5327,.vote 7 8)],0x100000007151db70100000007151db7010000000672862e0100000005cfeea501000000052d571c01000000052d571c01000000048abf930100000003e8280a010000000458a6de0100000003b60f5501000000031377cc0100000003e8280a01000000034590810100000002a2f8f801000000020caed901000000019c30050100000001ce48ba01000000015dc9e6010000000296ab8e0100000002262cba0100000001b5ade60100000001fa3aba010000000189bbe60100000001193d120100000000bb325d01000000007ccc3e01000000012c943e010000000064316a010000000064316a01000000000000000,0x28cc106a41080000000801800191b0034c830800000000080000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,79],⟨[0,1,2],[]⟩⟩,[(2912,.height 7),(5072,.height 8),(31337,.vote 3 4),(27846,.vote 4 5),(25799,.vote 5 6),(2348,.vote 6 7),(515,.both 1 2),(553,.successor 3),(2712,.both 5 6),(906,.successor 6)],0x100000008838c54c10000000910392f610000000816488a0100000006b65c15e1000000062262ed01000000052896bc7100000004d544b0410000000481d9ab41000000045f08706100000003b86306810000000311b68f0100000003d489a1910000000341052961000000029e748881000000048ad09b010000000359642881000000028ef2040100000001fa420d010000000311caa44100000002be778381000000026b11630100000001c48770610000000171322681000000011dd5cf0100000001fa35d1c100000000ee616401000000029a68898100000001a08464c100000000f9f0600100000000a6a0400100000000a6967701000000000000000,0x10088000018800061400000c0000400000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,95],⟨[0,1,2],[]⟩⟩,[(2983,.height 7),(4270,.height 8),(25674,.vote 3 4),(32234,.vote 4 5),(24277,.vote 5 6),(5011,.vote 6 7),(95,.both 1 2),(1389,.both 3 4),(2779,.both 5 6),(1287,.successor 6)],0x1000000087047a9f100000008f2bb1cf100000008178aa6a100000006d0746271000000066126888100000006000c7321000000055566021100000004aabfffa10000000423259141000000039d4f20e100000002ec9ffb61000000040006bae100000003555eb11100000002aab643e1000000040be1f3c100000003001eefd1000000020bc5d02100000001aab8b90100000002fff3262100000002aaa4da11000000025556fca100000001aa9db7e100000001554dd31100000000fffd8ae100000001aabd6b5100000000aab04a0100000001aabd6b5100000000aab04a0100000000aab40be1000000000000000,0x4000400c100000002000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,111],⟨[0,1,2],[]⟩⟩,[(3950,.height 7),(3950,.height 8),(28320,.vote 3 4),(34863,.vote 4 5),(22455,.vote 5 6),(6462,.vote 6 7)],0x100000009abd0980100000009abd0980100000008c9cb440100000007e7c5f0010000000705c09c0100000006cd3f4701000000062e254c01000000054c1ff80100000005bd22a20100000004db1d4e0100000003f917fa01000000054c1ff801000000046a1aa401000000038815500100000003f917fa0100000002f167180100000002f167180100000002350d5201000000031712a60100000002a60ffc0100000002350d520100000002350d520100000001c40aa801000000015307fe01000000015307fe0100000000e2055401000000015307fe0100000000e2055401000000000000000,0x100004100800000080000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,127],⟨[0,1,2],[]⟩⟩,[(3441,.height 7),(3441,.height 8),(27081,.vote 3 4),(32910,.vote 4 5),(27128,.vote 5 6),(5998,.vote 6 7)],0x10000000875da02010000000875da020100000007b0f4bc0100000006ec0f760100000006272a3001000000060c83ad81000000056244ea01000000049d5fa40100000005c4b78d0100000004ffd2470100000003c94d9a01000000049d5fa40100000003d87a5e010000000313951801000000037607bb01000000029051940100000002b122750100000001ec3d2f0100000002b1227501000000024eafd20100000001ec3d2f0100000001ec3d2f010000000189ca8c01000000012757e901000000012757e90100000000c4e5460100000000c4e54601000000000000000,0x2000000008000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,149],⟨[0,1,2],[]⟩⟩,[(22992,.height 8),(50423,.vote 3 4),(1474,.vote 5 6),(102,.wait 1 2 1),(1523,.both 3 4),(1238,.successor 4),(7770,.both 5 6),(14477,.both 6 7)],0x100000011d03dec3100000011d79cc0010000000f79a416810000000f0cf5a2810000000d124e6fc10000000fdb156c510000000e8ad9a0b10000000c238a6dd10000000cd31441d10000000af5c553510000000918727fb10000000af5b137810000000a070151610000000829b4f1a1000000091862fa910000000829a56c81000000055dc69371000000046f15ed210000000f47b965310000000e591cdab10000000d6a78ed410000000abb90b32100000009ccf16d7100000008c131813100000008c11e1ad100000005239ce00100000007753bd561000000066134b95100000004e889450100000003baa4e4a100000002cc00289100000001dd57876100000001dd480241000000000000000,0x21c861000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,151],⟨[0,1,2],[]⟩⟩,[(22726,.height 8),(50968,.vote 3 4),(1588,.vote 5 6),(1506,.both 3 4),(1223,.successor 4),(7680,.both 5 6),(14309,.both 6 7)],0x100000011a6d18e61000000119e5cb2810000000f4f741db10000000eebaa58a10000000cf11a625100000010b2a79f810000000e63b791410000000c05565c710000000ca6b2fb810000000ad53d448100000008fd6e71b10000000bbaf66f1100000009e978cb510000000811a2f26100000008fd6405910000000811988641000000054ddf6e51000000046204fc21000000127fa7deb10000000e2ea23c310000000d42aa5b510000000d1fb4f1f100000009afeef49100000008a73b742100000008a72e6d01000000051464640100000006520d00e100000004df95312100000002c3b8135100000001d7cb2c2100000001d7c0c001000000000000000,0x10e4308000000000200000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,159],⟨[0,1,2],[]⟩⟩,[(21062,.height 8),(53269,.vote 3 4),(1834,.vote 4 5),(2307,.vote 5 6),(503,.successor 4),(7344,.both 5 6),(13682,.both 6 7)],0x1000000113f3be78100000010dfcff5610000000edd3e0b210000000f1c8053110000000d0bf622b10000000f60cce6210000000d5e3db7410000000b8cf88a310000000b86dc334100000009effe7c41000000088557b2e10000000aa545b961000000090e6abdc100000007a3c6afc10000000922c703a100000007a3cc268100000004ff2e69a1000000041da2dd4100000013d3d14bb1000000102845afa10000000c7e1844a10000000e09f690710000000afa0af8710000000816564e1100000008165d228100000004b52d640100000004cac36c1100000001c317a74100000001c31d1e01000000000000000,0x1821000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,181],⟨[0,1,2],[]⟩⟩,[(19380,.height 8),(42024,.vote 3 4),(14756,.vote 5 6),(51,.wait 1 2 1),(764,.both 3 4),(4465,.successor 4),(11158,.both 6 7),(7402,.successor 7)],0x100000012ec2fe54100000013a4ebd85100000011448183a1000000109206bca10000000f1926c24100000010105ebd910000000eb9bc63910000000ce644565100000010108b8f410000000d63246b010000000ab5b78da10000000d62f943810000000b9a1c642100000008ecb4c90100000006b1960d41000000055ada5931000000055adf0661000000040424c7c10000000d62e8f5c10000000c0c43e5a10000000a92cdefa10000000ab5878f2100000008eca3044100000006b17987b10000000404147a0100000002ad62fc01000000055ac4c1e10000000404178f6100000002ad64a3c1000000000000000,0x1841800000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,183],⟨[0,1,2],[]⟩⟩,[(19286,.height 8),(42313,.vote 3 4),(14728,.vote 5 6),(760,.both 3 4),(4443,.successor 4),(11104,.both 6 7),(7366,.successor 7)],0x100000012d9a7fd810000001389d86de1000000113046f7810000001081e17a010000000f07e94081000000114cb88f010000000ea76f69810000000cd7ae6ee10000000ff96223810000000d527dc0810000000aa8692f010000000e320f15010000000b8bb5fe0100000008e1a5f70100000006a9454e81000000055437b281000000055437ba0100000003ff2ad2010000000ea35ba3410000000bfd4a1d810000000a86f182010000000b886c5a0100000008e18e438100000006a92e130100000003ff1a100100000002aa11600100000003ff19110100000002aa137c01000000000000000,0xc20c000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,21,191],⟨[0,1,2],[]⟩⟩,[(18766,.height 8),(44204,.vote 3 4),(15155,.vote 5 6),(3914,.successor 4),(10938,.both 6 7),(7024,.successor 7)],0x1000000128abdfd8100000012ffdf09c100000010cb3a0da100000010767084610000000ee485798100000011129ac8110000000ebb336a210000000cbb4abf410000000f7a48de410000000cf16796410000000a7f868f610000000ded33d4710000000b5511dc6100000008bf999e01000000068fb45381000000053fc2dcd1000000053fc37d2100000003efd218410000000ea70800a10000000c593a26a10000000a713120610000000b8a7625b1000000090194ddb1000000068fb3d6d100000003efd2ee01000000029fe1f401000000029fe11e41000000000000000,0x3090000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,223],⟨[0,1,2],[]⟩⟩,[(17966,.height 8),(52277,.vote 3 4),(8446,.vote 6 7),(67,.wait 1 2 1),(999,.both 3 4),(2311,.successor 4),(9850,.both 5 6),(4736,.both 6 7),(3349,.successor 7)],0x10000000ff2ae11710000000ffccf7a110000000e416cd7f10000000de59e8d410000000c7ba0ac310000000e5acb38910000000d2051fd110000000b8c2fb3d10000000b42baeb310000000a1437c8f100000007c18f3e5100000009a0acdb110000000866318b7100000006d21477510000000be5212a310000000988e541610000000688aac06100000004e68913010000000b169bfa9100000009e80f6621000000087b20c501000000065c705f11000000052de1b68100000003ff4e5f410000000709cc87510000000344643601000000025d0c3641000000000000000,0x4002000000800000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,21,255],⟨[0,1,2],[]⟩⟩,[(19307,.height 8),(61370,.vote 3 4),(5271,.vote 5 6),(14052,.vote 6 7)],0x100000014205d5f0100000013dc80b0c100000011d9d37d01000000118ee1b2810000000f6681018100000011b41fffc10000000fb172cc010000000dd479158100000011430588010000000f1aa4d7010000000c5beb61010000000f1aa4d7010000000cf24426010000000ac9e375010000000ac9e3750100000008a182c40100000008a182c40100000006792213010000000d635e9dc10000000b60b16a010000000983b7b3810000000ac9e3750100000008a182c401000000067922130100000006792213010000000450c16201000000000000000,0x8000000001000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,3],⟨[0,1,2],[]⟩⟩,[(9938,.height 8),(25650,.vote 3 4),(16215,.vote 4 5),(10616,.vote 5 6),(4190,.vote 6 7),(17257,.vote 7 8),(566,.both 3 4),(460,.successor 4),(2888,.both 5 6),(5381,.both 6 7),(6837,.nested 7 8)],0x10000000cbb5c55e10000000ccba4e3910000000bccfbe2d10000000a1e84eea100000009074b6ad1000000080cef87b10000000786e2230100000006ee4bcc21000000068a26058100000005e4300f4100000004da0c1d7100000005c2113ab10000000532bd7d6100000004289a426100000004d9f428510000000377221b4100000002c5bf3b1100000002144ecda100000003cfcebcb100000003771e4091000000024f6ef72100000001bb95d3e100000001bb8c9bc100000000b170ce0100000008e6b2739100000008510a678100000006fb4bda51000000063ccabd8100000004d9f0e8c10000000428889421000000031e6cd741000000026d014c7100000002c5b2ac61000000021447d86100000002c5a46c9100000001bb881841000000010a25381100000000b16d31a1000000026cf2bb11000000021440ff41000000010a21b05100000000b16d752100000000b1661501000000000000000,0x82e000002001600000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,23,5],⟨[0,1,2],[]⟩⟩,[(12245,.height 8),(33695,.vote 3 4),(8967,.vote 4 5),(7284,.vote 5 6),(918,.vote 6 7),(17014,.vote 7 8),(698,.both 3 4),(567,.successor 4),(3559,.both 5 6),(6630,.both 6 7),(8424,.nested 7 8)],0x10000000d528e7e410000000ecff86c410000000d1de6b5410000000a92f4de0100000009b37277610000000946b683d100000007d9e10da10000000723a7627100000008873a225100000007423e55510000000582cfe1d100000006c6321f01000000059d189001000000046c76d31100000005fa59cce100000004451e19e1000000036a7f6b21000000028fe0dbc100000004b25b05e10000000445023b8100000002d8b58761000000022284e6e1000000022291a0b100000000daa3ae010000000a3ddf6ff100000009460fc86100000006b63f388100000006009cd14100000005011932110000000493c067b100000004af59935100000003d7af9d5100000002f2e4d7d100000003c8f53e01000000030d2d86010000000249dda011000000036a704691000000022284e6e10000000147e6382100000000da997fc100000002fd1a4871000000028fc481a10000000147e330d100000000da93712100000000da9d9f61000000000000000,0x21010000040020000800400800000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,7],⟨[0,1,2],[]⟩⟩,[(8793,.height 8),(24166,.vote 3 4),(20318,.vote 4 5),(13829,.vote 5 6),(7645,.vote 6 7),(10975,.vote 7 8),(501,.both 3 4),(407,.successor 4),(2556,.both 5 6),(4761,.both 6 7),(6049,.nested 7 8)],0x10000000b2f8622e10000000beb0374a10000000b09b0b8a100000009364704c10000000895c43d61000000071f7268e1000000070d4f02410000000621d81c2100000005c92c479100000005365a3851000000044ae47a7100000005182dcd61000000049960ea8100000003adea5e61000000044afe3cd10000000310ff28810000000273f9b2b100000001d6fdfa21000000035f5be3410000000310e22531000000020b408b910000000188724ca1000000018885d3e1000000009d035001000000075b9cd8a10000000584b3ad61000000044ac01a4100000003adcadc2100000002c24cf851000000022558e2710000000273d5528100000001d6e06e610000000273f4ca71000000018876e08100000000eb716ab1000000009cf75a2100000002255e5ed100000001d6e4cdc100000000eb6af131000000009cf1ba21000000009d015981000000000000000,0x9121400000000021000000010000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,11],⟨[0,1,2],[]⟩⟩,[(1225,.height 5),(1225,.height 6),(3258,.height 8),(18546,.vote 3 4),(28202,.vote 4 5),(20362,.vote 5 6),(13267,.vote 6 7),(12691,.vote 7 8),(1225,.both 7 8)],0x100000006d0ed4f2100000006cfa39501000000062c54f101000000058b99c15100000004e5b7a901000000048d9724d100000004150f08c10000000399f37861000000039f094231000000031ec6c93100000002a117c4810000000346f9dcd100000002c94ad8210000000249085f21000000027a8da20100000001e5616e51000000019b6be9e1000000013e359be1000000021421f3c1000000019eb53cc1000000014a1b3f7100000000ef7865c100000000ef7865c100000000797b2ea100000002ef7440e100000002864fbfe100000001b406bde100000000f7e8a15100000000dc96d341000000011af4cc5100000000b5ad79c1000000006bb7f551000000004b3f3ea100000000d249020100000000461856010000000046185601000000000000000,0xf8100f00032be00000120020000000000242480c9500007000199999c41dd2852396a400000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,23,15],⟨[0,1,2],[]⟩⟩,[(1237,.height 5),(1237,.height 6),(3198,.height 8),(18302,.vote 3 4),(28224,.vote 4 5),(20835,.vote 5 6),(13660,.vote 6 7),(12071,.vote 7 8),(1237,.both 7 8)],0x100000006bbee9af100000006be888501000000061c418d01000000057760aaf100000004d7b39d01000000047eb618910000000407a0edc1000000038df1d8e10000000390732e7100000003119045710000000295474681000000033a28289100000002bddf29a1000000023efc40a100000002724e4d6100000001dcfc9d7100000001924da0610000000136cec661000000020fb3fcc1000000019c323521000000014422da1100000000eb3dea2100000000eb3dea210000000075696a21000000028ca48a6100000001b84c306100000000fa56531100000000dec00241000000011dba621100000000b7751421000000006cc61711000000004bfbf22100000000d4585a010000000046c81e010000000046c81e01000000000000000,0x3c000b87c00000319002000000000004848024a800020136666206650a432548000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,21],⟨[0,1,2],[]⟩⟩,[(6314,.height 8),(23664,.vote 3 4),(24625,.vote 4 5),(18845,.vote 5 6),(9792,.vote 6 7),(6662,.vote 7 8),(374,.both 3 4),(1906,.both 5 6),(3551,.both 6 7),(4268,.nested 7 8)],0x1000000080b8a84b100000008341bada1000000077b74810100000006a0ad9cf1000000060700d04100000005d0c892b10000000542340de1000000049292f9a100000003718d922100000002f3706a210000000273bda951000000040d05d371000000036def6a8100000002be54306100000002d39fa26100000002494cd801000000017463dbf1000000015f2970610000000283fb18c100000002496275a100000001864793210000000124b065810000000124b06c91000000007512b40100000003876b0eb100000003335fe3e100000002be4829a10000000238bb037100000001d42df481000000015f1c146100000001249e160100000000750408610000000199d1c691000000015f3c108100000000afa3df9100000000751403a10000000075140941000000000000000,0x12200000000882921200003028125024100011050402004030000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,23],⟨[0,1,2],[]⟩⟩,[(5719,.height 8),(21923,.vote 3 4),(26344,.vote 4 5),(19435,.vote 5 6),(10767,.vote 6 7),(6667,.vote 7 8),(338,.both 3 4),(1726,.both 5 6),(3216,.both 6 7),(3866,.nested 7 8)],0x100000007498bbbe1000000076e423ea100000006c701e1410000000600e168a10000000575a9540100000004d5d490c100000004c34b9f2100000004244b0141000000031e99054100000002ac5b6a410000000238b4c8c10000000373fcaa01000000031b338e21000000027c2d2ac1000000028f6d0b51000000021220f53100000001515bfac1000000013e14d901000000024722fdf100000002122be85100000001616e25a100000001091739f10000000109105771000000006a078e0100000002e629a021000000027c2cc94100000001a8191d21000000013e1680c100000001090e1231000000006a05bd010000000173158aa1000000013e1b9241000000009f0ac4a1000000006a0b06c1000000006a0584c1000000000000000,0xc600000000000414122800006028131a04410000410509020008001800000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,23,31],⟨[0,1,2],[]⟩⟩,[(4448,.height 8),(17649,.vote 3 4),(25418,.vote 4 5),(21083,.vote 5 6),(15402,.vote 6 7),(12060,.vote 7 8),(720,.both 5 6),(1342,.both 6 7),(1878,.both 7 8)],0x100000005f75a2a610000000601be97c10000000580f8dec100000004f8d5ea61000000047f6d6cc10000000424215fc100000003cdc8f481000000037535e801000000035f3cb74100000002f4940741000000028e4160a1000000032295edc100000002beb2aa0100000002558d9301000000024b0f2ce100000001e6cd860100000001b043ede100000001621f500100000001cfe1c1e10000000167a2a811000000014685240100000000f37b414100000000f36897c1000000009af473c100000001096419010000000084b037c1000000006e8c9921000000002c3668810000000084c0df81000000002c4366c1000000002c3a1201000000000000000,0x1fc34e1000020992000000000005f808103229400026f414c241bc18c98012f40000000df400100000200000000000000000000000000000000000e00000000000000000000000000000000000000000,12⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,37],⟨[0,1,2],[]⟩⟩,[(3473,.height 6),(3473,.height 7),(3473,.height 8),(27192,.vote 3 4),(38991,.vote 4 5),(18249,.vote 5 6),(5150,.vote 6 7)],0x10000000ba4e65a010000000ba4e65a010000000a7acf51010000000950b848010000000826a13f01000000075fe7390100000006992d330100000005d2732d01000000064ea770c1000000054df729010000000444ff210100000005eb4a6dc100000004ea9a260100000003e1a21e01000000037e451b0100000002966c140100000002966c140100000001f0d10f01000000037e451b01000000031ae8180100000002966c140100000001f0d10f01000000012a17090100000000c6ba06010000000444ff2101000000037e451b0100000002b78b150100000003e1a21e01000000031ae8180100000002542e1201000000012a17090100000000c6ba0601000000012a17090100000000c6ba0601000000000000000,0x30db71000c90201c3218a280080020000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,39],⟨[0,1,2],[]⟩⟩,[(3326,.height 6),(3326,.height 7),(3326,.height 8),(26593,.vote 3 4),(37481,.vote 4 5),(19662,.vote 5 6),(6287,.vote 6 7)],0x10000000b26ba8c010000000b26ba8c010000000a09417e0100000008ebc8700100000007ce4f6201000000076f2708010000000651adfa0100000005935d46010000000631f5dc0100000005147cce010000000416bbde0100000005d2cd820100000004b554740100000003b793840100000003586b2a01000000027a625801000000027a62580100000001dbc9c20100000003586b2a0100000002f942d001000000027a62580100000001dbc9c201000000011d790e0100000000be50b40100000003586b2a01000000029a1a760100000002f942d001000000023af21c01000000011d790e0100000000be50b401000000011d790e0100000000be50b401000000000000000,0x106b608060003190451400400400000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,47],⟨[0,1,2],[]⟩⟩,[(2687,.height 6),(2687,.height 7),(2687,.height 8),(24454,.vote 3 4),(41433,.vote 4 5),(18975,.vote 5 6),(7077,.vote 6 7)],0x100000009024546010000000902454601000000081ba4bf010000000735043801000000064e63b101000000064e63b1010000000567c32a01000000048122a301000000051ae2fd010000000434427601000000034da1ef0100000004ce02d00100000003e76249010000000300c1c20100000002b3e195010000000200812c010000000200812c01000000018060e1010000000300c1c2010000000267016801000000021a213b01000000018060e10100000000e6a087010000000099c05a01000000021a213b0100000001cd410e0100000000e6a087010000000099c05a010000000099c05a01000000000000000,0x21b37849020c0080018c0609208d0001000020000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,23,53],⟨[0,1,2],[]⟩⟩,[(2261,.height 6),(2261,.height 7),(2261,.height 8),(19303,.vote 3 4),(33990,.vote 4 5),(22931,.vote 5 6),(13755,.vote 6 7),(3238,.vote 7 8)],0x10000000856b1ef010000000856b1ef010000000794a1c20100000006d2919501000000061081680100000005e2fc9301000000054e713b01000000048c610e01000000050dc12c01000000044bb0ff010000000389a0d201000000048c610e0100000003ca50e101000000030840b401000000024630870100000001c4d0690100000002058078010000000184205a010000000246308701000000020580780100000001af4064010000000143704b0100000000c2102d010000000081601e010000000286e0960100000002058078010000000184205a010000000081601e0100000000c2102d010000000081601e01000000000000000,0x798106a08800008810019603202200000001000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,55],⟨[0,1,2],[]⟩⟩,[(2182,.height 6),(2182,.height 7),(2182,.height 8),(18645,.vote 3 4),(34624,.vote 4 5),(23154,.vote 5 6),(13772,.vote 6 7),(3259,.vote 7 8)],0x1000000080c1bb201000000080c1bb2010000000750d35c0100000006958b060100000005da42b00100000005da42b001000000051efa5a010000000463b2040100000004e08ce80100000004254492010000000369fc3c010000000463b2040100000003a869ae0100000002ed2158010000000231d9020100000001b4fe1e0100000001f36b9001000000017690ac010000000231d9020100000001f36b900100000001a02ef8010000000138233a0100000000bb485601000000007cdae40100000001f36b9001000000017690ac01000000007cdae40100000000bb485601000000007cdae401000000000000000,0x78c0835a11000000040800c40120220000000040000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,63],⟨[0,1,2],[]⟩⟩,[(1466,.height 6),(1466,.height 7),(2413,.height 8),(17593,.vote 3 4),(32957,.vote 4 5),(22420,.vote 5 6),(15515,.vote 6 7),(6171,.vote 7 8)],0x100000006c853830100000006c8538301000000062f67900100000005967b9d0100000004fd8faa0100000004fd8faa010000000464a3b70100000003cbb7c401000000043ab2690100000003a1c676010000000308da830100000003cbb7c4010000000332cbd1010000000299dfde01000000021c0bf40100000001ad114f0100000001d7029d01000000016807f801000000020fcd300100000001a0d28b0100000001846d41810000000115729c8100000000cf1c0501000000008a12ae0100000000fba7d4010000000053e29c010000000053e29c01000000000000000,0x1464106a4101000000000880180006540064832403000000000040000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,79],⟨[0,1,2],[]⟩⟩,[(2824,.height 7),(4970,.height 8),(31663,.vote 3 4),(27927,.vote 4 5),(26107,.vote 5 6),(2622,.vote 6 7),(484,.successor 3),(2630,.both 5 6),(774,.successor 6)],0x1000000089e64cac100000008d030c72100000007f984ee4100000006c4b906c10000000614c98c810000000588e8a98100000004d1c67111000000047ea27ce10000000425e09ce1000000039ffb44e100000002fe5efdc100000003c205d111000000033c2079110000000299f1496100000004750c2141000000034cdb8ea1000000028412d00100000001f61c0a0100000002ad8e4ea1000000025cb37141000000016a6a1ce10000000119996dc100000001f60f503100000000f018d8010000000286434c610000000193ed3e3100000000f262c80100000000a197300100000000a18d01c1000000000000000,0x202200000c400018480000100001000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,95],⟨[0,1,2],[]⟩⟩,[(2875,.height 7),(4116,.height 8),(25300,.vote 3 4),(32425,.vote 4 5),(24550,.vote 5 6),(5477,.vote 6 7),(1339,.both 3 4),(2678,.both 5 6),(1241,.successor 6)],0x1000000082c0190d1000000089a6cc30100000007ccc78021000000069658b0f1000000062639aea100000005bd63ee91000000052421eb61000000047fa5c34100000003f748b571000000037be35a7100000002dcbd888100000003d57b26d10000000336977dc10000000292153bc100000003e64aba2100000002e4467da100000001f8cb4ae1000000019b45a501000000029218e361000000023fdddc41000000014910b7c100000000f6cf96c1000000019b42963100000000a4824201000000019b42963100000000a482420100000000a47fcfc1000000000000000,0x400040060a000000040000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,23,111],⟨[0,1,2],[]⟩⟩,[(3782,.height 7),(3782,.height 8),(27451,.vote 3 4),(34216,.vote 4 5),(25239,.vote 5 6),(5531,.vote 6 7)],0x1000000090a321501000000090a3215010000000831c9b1010000000759614d010000000680f8e90100000006c343200100000005deaa9e010000000512725801000000057ea68a0100000004a63e260100000003cdd5c2010000000512725801000000043a09f4010000000361a1900100000003cdd5c20100000002d15bf80100000002d15bf801000000021d04fa010000000289392c01000000021d04fa0100000001b0d0c80100000001449c960100000001449c960100000000d868640100000001449c960100000000d8686401000000000000000,0x22000444000000020000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,127],⟨[0,1,2],[]⟩⟩,[(2518,.height 7),(4124,.height 8),(27409,.vote 3 4),(32403,.vote 4 5),(28021,.vote 5 6),(4722,.vote 6 7),(803,.slope 7 8)],0x100000007b773550100000007b773550100000006f96bdf01000000063b646901000000057d5cf301000000057d5cf30100000004bf557d0100000004014e07010000000557c896810000000499c12081000000034346910100000004014e0701000000034346910100000002853f1b010000000357219301000000025323f501000000025faabe8100000001a1a34881000000023a16620100000001db12a701000000017c0eec01000000011d0b3101000000011d0b310100000000be07760100000000be077601000000000000000,0x2000000004000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,151],⟨[0,1,2],[]⟩⟩,[(18773,.height 8),(50286,.vote 3 4),(5710,.vote 4 5),(4812,.vote 5 6),(1244,.both 3 4),(1011,.successor 4),(6345,.both 5 6),(11820,.both 6 7)],0x100000010f72731c100000010c3225ad10000000ef409c0b10000000ea16d35810000000cfeffeaa10000000dcc66f1210000000c2f5a34410000000a842e74b10000000a735e8c1100000008f2e05f11000000076d2495e1000000097ea84ad1000000082fe51a5100000006aa359021000000086e00e73100000006aa4794a10000000461b5fe41000000039ed0b2810000000bb703fb910000000af421e51100000008006e6a110000000725d90e210000000725ef93c10000000432331e010000000553fb0ab100000004911b32e100000002488914910000000185adba210000000185bfbea1000000000000000,0x8c88400000000010000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,159],⟨[0,1,2],[]⟩⟩,[(15354,.height 8),(45141,.vote 3 4),(9497,.vote 4 5),(5365,.vote 5 6),(2645,.successor 4),(6129,.both 5 6),(11419,.both 6 7),(4450,.successor 7)],0x1000000102f3cd741000000102ed91f510000000eb739ff610000000d92bd7ed10000000c58ec0a6100000009e60185210000000acbbc8f1100000009789b341100000008e006bab1000000078c6c40b1000000065db8647100000006f503ad8100000006d0164871000000058beab97100000007777376c1000000058be435a1000000036cb634f100000002b06fb1e10000000abffd0331000000088fc2c641000000068cf351a100000004e289896100000004e2841b81000000026fee900100000004697a0ea100000001787f778100000001787b1fa1000000000000000,0x648800000100000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,183],⟨[0,1,2],[]⟩⟩,[(16438,.height 8),(47658,.vote 3 4),(756,.vote 4 5),(14971,.vote 5 6),(648,.both 3 4),(3787,.successor 4),(9464,.both 6 7),(6278,.successor 7)],0x100000010a4f3ee81000000111c016bc10000000f2c9011010000000e7a746a810000000d384f69810000000cee194d810000000c7d727fc10000000b3ffbd2510000000d9d8405810000000b5adfb28100000009158185810000000a8ad5518100000009d73992810000000791df5f0100000005c3180d81000000048ac34f41000000048ac5df8100000003681309010000000a380e0a01000000091561ff810000000791d3868100000005ad5f0fc100000003680a300100000002455c2001000000036801d6810000000245565301000000000000000,0x184180002000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,191],⟨[0,1,2],[]⟩⟩,[(15675,.height 8),(50359,.vote 3 4),(932,.vote 4 5),(14763,.vote 5 6),(3269,.successor 4),(9136,.both 6 7),(5867,.successor 7)],0x1000000101521c501000000105bdab1810000000e93463b010000000e232c69010000000cd37256010000000cc47b5ce10000000c762da1a10000000ae62f61610000000ceda191010000000acfa3910100000008c4dbc0010000000a1f1a290100000009773b4701000000074eb7a7010000000595bab401000000046278d50100000004627362010000000349db14010000000a749d920100000008c4cd0b010000000785ca4681000000057b0275810000000349d3d001000000023137e0010000000231307e01000000000000000,0x308300004000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,23,223],⟨[0,1,2],[]⟩⟩,[(16491,.height 8),(53429,.vote 3 4),(1283,.vote 4 5),(19363,.vote 6 7),(199,.both 1 2),(559,.both 3 4),(345,.successor 4),(8159,.both 5 6),(173,.successor 7)],0x10000001046025ed10000000fa21f89010000000e8fe6fe110000000e97193e310000000d0730d3610000000d4d85db810000000c52f28b510000000b471967f10000000b3fbfe7e10000000a3b465d8100000008bf82e70100000009631df1c1000000086883e491000000076de02c610000000c32390b11000000099fa83c91000000074b7aff610000000578a4740100000008ad06125100000007a6f3a90100000004c2a6119100000003c809ac6100000007019fd7f100000003a5b9340100000001f52d1261000000000000000,0x80000000040100100000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,23,255],⟨[0,1,2],[]⟩⟩,[(16544,.height 8),(51466,.vote 3 4),(13807,.vote 5 6),(18183,.vote 6 7)],0x1000000127d46c00100000011cc36fdc10000001055a47d0100000010a3f2e0010000000eca9f00010000000ff2e31dc10000000e7c509d010000000cf14b20010000000eca9f00010000000cf14b20010000000b17f740010000000cf14b20010000000b17f74001000000093ea36001000000093ea3600100000007654f800100000007654f8001000000058bfba0010000000ac9a8dd01000000093ea3600100000007654f8001000000058bfba001000000058bfba00100000003b2a7c001000000000000000,0x20800000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,3],⟨[0,1,2],[]⟩⟩,[(7967,.height 8),(5958,.vote 3 4),(28368,.vote 4 5),(17664,.vote 5 6),(13789,.vote 6 7),(13891,.vote 7 8),(162,.successor 4),(2366,.both 5 6),(4407,.both 6 7),(5428,.nested 7 8)],0x10000000a98f1a5210000000a2a88c0a100000009ec4e914100000008e5272d9100000007f23e7c0100000006500f23e10000000628eb9be100000005ad03cf210000000534a0cec100000004b6924cc100000003f91bf8d1000000048780b5210000000412b73f210000000367ca62e100000003f934524100000002d68b2821000000024536e0b100000001b3e68b6100000002d673a7c1000000016b319421000000016b457471000000009148620100000007313f592100000006b34aa4c100000005c6191291000000051bd49201000000039b25e2e10000000367e24721000000027170c4c100000001fc9ea1d1000000021639e82100000001b3f13ce1000000024557df91000000016b56332100000000da01ebb1000000009155c76100000001b3e0f101000000009145ae2100000000915594c1000000000000000,0x2219800200400031200000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,5],⟨[0,1,2],[]⟩⟩,[(9154,.height 8),(46909,.vote 1 2),(3964,.vote 3 4),(3998,.vote 4 5),(6630,.vote 5 6),(3457,.vote 6 7),(11685,.vote 7 8),(186,.successor 4),(2718,.both 5 6),(5064,.both 6 7),(6236,.nested 7 8)],0x100000009fa8b6f310000000a26a17721000000093c92082100000008aa1fb5a100000007ec3b09e100000007e0c22ad100000007015757d1000000066064f0810000000654671a61000000056a57ab6100000004844758a1000000057af7b411000000049b8ce11100000003d72571710000000490ab5c910000000342c5f8b1000000029bcc158100000001f4dcc3010000000342d3b45100000001a16bee3100000001a16831f100000000a6f8240100000006904cb12100000005f9b954210000000565e8d09100000004b07d352100000004248e742100000003e9a9dd4100000003650a786100000002ce771b61000000024841074100000002f1aae2610000000265bc216100000001f4d0c3c1000000029bc3c56100000001a1599eb100000000fa5fbb8100000000a6ec7b0100000001f4e46c4100000000a6f7cdc100000000a6f4d0c1000000000000000,0x3030000010000004000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,7],⟨[0,1,2],[]⟩⟩,[(6242,.height 8),(22765,.vote 3 4),(26118,.vote 4 5),(17269,.vote 5 6),(9166,.vote 6 7),(8754,.vote 7 8),(127,.successor 4),(1853,.both 5 6),(3453,.both 6 7),(4253,.nested 7 8)],0x1000000082073aff1000000088691d2d100000007eadfd30100000006bb4823f10000000639cdec6100000004f23240f100000004d384dc3100000004726b4381000000041428f47100000003b1604231000000031ce8fd91000000038c8001d10000000330fba99100000002ab0b9981000000031cd009e10000000239256f3100000001c758efd100000001557e8aa10000000239369501000000011c998051000000011c8aef610000000071cfbe010000000540015f010000000400bf366100000002d35e053100000002ab2c4b8100000001ea214a31000000018e91e49100000001a2a4909100000001559c5f8100000001c76018a1000000011c9e143100000000aad194d10000000071df0ea100000001558f1fa10000000071de42410000000071d29b21000000000000000,0x118de00000000004001000015a90192400000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,31,11],⟨[0,1,2],[]⟩⟩,[(4130,.height 8),(19297,.vote 3 4),(27312,.vote 4 5),(20431,.vote 5 6),(12037,.vote 6 7),(12058,.vote 7 8),(909,.both 5 6),(1693,.both 6 7),(2134,.nested 7 8)],0x100000005b0e9993100000005aec43b110000000536b1dd8100000004c4978d3100000004468d2261000000039c5bd0710000000340348171000000032ceffe0100000002fa14e3b1000000029ded94b10000000256827a5100000002ac37155100000002500fc651000000020c341081000000022ad5d52100000001b1ed74910000000174bb731100000001234e40210000000160121b0100000000d485285100000000d48f7e61000000007236480100000002506d0131000000020b7dba61000000016416de0100000000c6c47e5100000000b591388100000000e2cb07e1000000009465c091000000005733bf11000000003ee1b02100000000a771cda10000000037cdd8410000000037d61d21000000000000000,0x20790f803e405dd9ce7c0000b61448404000000000e00ddcce0039ca6b5800011fc0018037bb99e67006eee6148706240066660020000c00067733800c00000001000000000000000000000000000000000000000700000040000000000000000000000000000000000000000000000000000,14⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,15],⟨[0,1,2],[]⟩⟩,[(3985,.height 8),(22669,.vote 1 2),(6746,.vote 3 4),(22074,.vote 4 5),(18431,.vote 5 6),(11057,.vote 6 7),(10315,.vote 7 8),(906,.both 5 6),(1688,.both 6 7),(2128,.nested 7 8)],0x1000000055cca2681000000057915f8a100000005052b3b810000000478c42081000000041d55c1410000000373a82661000000031b90e161000000030c2673c100000002d5a97c21000000027d923721000000023a27dbc1000000028bd2ac210000000233bb672100000001f3ddbf4100000002143b1cb1000000019d9ba61100000001609f7e8100000001133bfb0100000001558731f100000000ca649a9100000000ca635bd1000000006a422601000000020a0b034100000001631ddbc100000000c64056c100000000b5174d4100000000e21b78210000000093f647110000000056fa1f81000000003eb7af0100000000a6f6cec10000000037a7ef410000000037a6f041000000000000000,0x3c00bb6733801b0a410201000000002d9800400003806ee67260077734a4709200cd2000000001bb98006000008000000000000000000000003805b67330003614242043252400000401210000000019998006000000008000000000000000b260000801000000000000000000000000000000000000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,31,21],⟨[0,1,2],[]⟩⟩,[(4523,.height 8),(19998,.vote 3 4),(25403,.vote 4 5),(21300,.vote 5 6),(12426,.vote 6 7),(12576,.vote 7 8),(740,.both 5 6),(1378,.both 6 7),(1656,.nested 7 8)],0x1000000062db1d0e100000006385f74c100000005b569a681000000052ae2eee100000004af7e0a01000000047ac38c410000000402afcd4100000003a0aa0fc100000003761d61810000000309e1dc8100000002a21a8661000000035d277bc100000002e513bcc1000000027459fe41000000025fd31f6100000001fddc36c100000001c0bb1ea100000001757e7f4100000001776b3a0100000000fee1358100000000fef6370100000000a40d12010000000146823241000000012074fc41000000011075c7c100000000ccf333c100000000a6e5fdc1000000008832c84100000000718f2931000000002d645b41000000008848b601000000002d6a11c1000000002d749281000000000000000,0x4346000010400000000199b2702213993200c00d9993a20901cd9a520c046eec9c00c00403773270013993200d930000006c980000018000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,23],⟨[0,1,2],[]⟩⟩,[(4250,.height 8),(19853,.vote 3 4),(24903,.vote 4 5),(21380,.vote 5 6),(13357,.vote 6 7),(13302,.vote 7 8),(579,.both 5 6),(1079,.both 6 7),(1297,.nested 7 8)],0x100000005ddfd349100000005e6588771000000056b88e80100000004eacd58910000000475e9a92100000004278dbe1100000003da5b2b510000000379515001000000036c493e910000000303420991000000029db761b10000000331ee7f3100000002d22e2af10000000265a17e0100000002412ac68100000001e034ff8100000001c4afdd7100000001758280e10000000158a1633100000000f0237a8100000000f01a7fc100000000a8f8d60100000000e1fb685100000000d56df8010000000082c73df1000000006ab6fc010000000058ea1431000000002390d4e1000000006abb79610000000023955241000000002390d4e1000000000000000,0x4006a700000018000000003fb649c08875cc99b498034803f6b727530482f3321d29230097f75b938006002017f35ad43c00339938201db260000003db26000000300000000000000000000000000000000000100000000000000000000000000000000000000,13⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,31,31],⟨[0,1,2],[3]⟩⟩,[(35244,.vote 3 4),(17097,.vote 4 5),(14740,.vote 5 6),(3865,.vote 6 7),(5083,.vote 7 8),(2848,.both 5 6),(5306,.both 6 7),(6379,.nested 7 8),(9437,.late 3 9)],0x10000000b7183b0410000000b098ebd810000000a86a212610000000955866241000000085eaa70610000000645a53a0100000006ab403ec100000006c367362100000004bc7825a1000000049104048100000003e5a648a100000004aebcbde10000000483489cc10000000410b38e4100000004572a5661000000036ad58ff1000000024a54a461000000020cecf8c1000000036ac15da100000001b566d5d100000001b567000100000000aefaec010000000419b85ac1000000020cdf33c100000001b56241f100000000aef720c1000000020cd2f88100000000aef0f24100000000aef11401000000000000000,0x2000010010000100000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,31],⟨[0,1,2,3],[5]⟩⟩,[(15787,.vote 3 4),(27820,.vote 4 5),(21895,.vote 5 6),(11256,.vote 6 7),(5920,.vote 7 8),(2058,.both 5 6),(3835,.both 6 7),(4610,.nested 7 8),(6819,.late 5 9)],0x100000008ee18e2e10000000826ad27c100000006e1641d310000000697d5b18100000005605892a100000004d821f7a100000004f035792100000003d4cd4381000000034c96a88100000002d0c46e9100000003d1811c6100000003494a816100000002f681efe10000000322cc40a100000002780ba0e100000001a78e7671000000017b38a6e100000002782e6421000000013c14c9a1000000013c04cfd1000000007e66660100000002f69be121000000017b4ebde1000000013c0ba1e1000000007e6bdae1000000017b585081000000007e770821000000007e6a4041000000000000000,0x4000000000000020821004000010084020100000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,31],⟨[0,1,2,3,5],[7]⟩⟩,[(15530,.vote 3 4),(29498,.vote 4 5),(22085,.vote 5 6),(11639,.vote 6 7),(6516,.vote 7 8),(1751,.both 5 6),(3261,.both 6 7),(3921,.nested 7 8),(5800,.late 7 9)],0x100000006eeddd98100000005da301531000000059b9fae2100000003e05a9f91000000041ed18a9100000004334d4a4100000002e919dd9100000002ce69719100000002651bcad100000002e643cb3100000002cb935f3100000002852cc7c100000002ab016d910000000219b3f4010000000168580c5100000001429aeaa100000002198c3a71000000010cbfb821000000010cd7d331000000006b846a0100000002853ba24100000001429f89c1000000010ce8eb01000000006b9216a10000000142855e61000000006b7b5c81000000006b8ea561000000000000000,0x20000100000518934c6200000000000920008250042000002640210204002000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,31],⟨[0,1,2,3,5,7],[11]⟩⟩,[(25045,.vote 3 4),(25947,.vote 4 5),(20227,.vote 5 6),(10219,.vote 6 7),(6611,.vote 7 8),(1381,.both 5 6),(2572,.both 6 7),(3092,.nested 7 8),(4906,.late 11 9)],0x1000000054c482dc100000004cb2303a1000000033da472d100000002fe7f46b1000000039bfadfe10000000276400ef100000002371ae2d10000000225fa6e61000000026a85be71000000022b6092510000000235c652a1000000024ee1b51100000001d7891d01000000014ba6a6c1000000012466218100000001bfb8993100000000ebb73d8100000000ebc8c8210000000067cc440100000001fcc9cfe100000000fe6186a100000000d40a73010000000054cd998100000000fe6103610000000054c653a10000000054d45c21000000000000000,0x40001002000000053000041012484c020004c000c524a6310004200231200012205018a96030000000640210002,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,31,31],⟨[0,1,2,3,5,7,11],[]⟩⟩,[(3130,.height 8),(44660,.vote 1 2),(15564,.vote 4 5),(16735,.vote 5 6),(9131,.vote 6 7),(7546,.vote 7 8),(634,.both 5 6),(1181,.both 6 7),(1420,.nested 7 8)],0x1000000032e772a0100000002ce8482a100000002871b42a1000000027110d06100000002373b784100000001efd2384100000001ac3a09f10000000218c04c6100000001d1570c61000000019a62bba100000001995450c10000000155fe18310000000115c5669100000000eaa65d21000000010c52424100000000aaf993b100000000aafd2cd10000000061d8d40100000000e9ad80610000000074d83fa100000000616006310000000026f4b5210000000074cf61010000000026eed5610000000026f1b641000000000000000,0x11f8ec3a20088224c0000029f9772740482ed934a49804ad9308810002,11⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,37],⟨[0,1,2],[]⟩⟩,[(2779,.height 6),(2779,.height 7),(2779,.height 8),(22346,.vote 3 4),(40280,.vote 4 5),(22269,.vote 5 6),(6767,.vote 6 7)],0x100000009513c1e0100000009513c1e010000000862b61b0100000007743018010000000685aa150100000005e6a613010000000547a2110100000004a89e0f01000000050c009041000000043e9b6301000000036a960b0100000004bc7e8f4100000003ef196201000000031b140a0100000002cb92090100000002120d5c0100000002120d5c01000000018d8a0501000000027c100801000000018d8a050100000000ee860301000000009f040201000000036a960b0100000002cb920901000000022c8e0701000000031b140a01000000027c10080100000001dd0c060100000000ee860301000000009f040201000000009f040201000000000000000,0x1d0ec830e80801a200032a7036980200000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,39],⟨[0,1,2],[]⟩⟩,[(2628,.height 6),(2628,.height 7),(2628,.height 8),(23230,.vote 3 4),(40106,.vote 4 5),(21810,.vote 5 6),(6969,.vote 6 7)],0x100000008cfa1680100000008cfa1680100000007ee114401000000070c812001000000062af0fc0100000005dfc0f00100000004fe30cc010000000467d0b40100000004e520c801000000040390a401000000033b1084010000000499f0bc0100000003b860980100000002efe0780100000002a4b06c0100000001f540500100000001f54050010000000177f03c0100000002598060010000000177f03c0100000000e1902401000000009660180100000002a4b06c01000000020e505401000000025980600100000001c320480100000000e190240100000000966018010000000096601801000000000000000,0x1d0d90c3a11019102001da9c064d5101a000100004000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,47],⟨[0,1,2],[]⟩⟩,[(1448,.height 6),(1448,.height 7),(2505,.height 8),(20845,.vote 3 4),(35709,.vote 4 5),(21630,.vote 5 6),(11175,.vote 6 7),(5239,.vote 7 8)],0x100000006e03e8f0100000006e03e8f010000000645b8740100000005ab3259010000000510ac3e010000000510ac3e01000000047626230100000003dba00801000000044cb8ab0100000003b23290010000000317ac750100000003dba00801000000034119ed0100000002a693d201000000022a4b6a0100000001b932c70100000001e2a03f010000000171879c0100000001a624d901000000011abd978100000000d7018101000000008f5656010000000121fe480100000000f890d001000000007c4868010000000052daf0010000000052daf001000000000000000,0x3632b80240500c0000c9005000c1980436402900a01d000018000010000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,31,53],⟨[0,1,2],[]⟩⟩,[(524,.height 6),(524,.height 7),(3710,.height 8),(17206,.vote 3 4),(34616,.vote 4 5),(21530,.vote 5 6),(13461,.vote 6 7),(8429,.vote 7 8)],0x1000000068fb4e201000000068fb4e2010000000607944001000000057f739e0100000004f752fc0100000004f752fc01000000046f325a0100000003e711b801000000046034760100000003d813d401000000034ff3320100000003e711b801000000035ef1160100000002d6d0740100000002a9d6c8010000000230b40a01000000023fb1ee0100000001c68f300100000001896402010000000110414401000000013e6e8e0100000000d449b4010000000095eae8010000000077ef20010000000059f35801000000001dfbc801000000001dfbc801000000000000000,0x458a0052014100c4000040000000010801130a00432000d208a41102070400002100000200000000000000000000000000000000000000000000,12⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,55],⟨[0,1,2],[]⟩⟩,[(420,.height 6),(420,.height 7),(3786,.height 8),(17155,.vote 3 4),(34413,.vote 4 5),(21375,.vote 5 6),(13650,.vote 6 7),(8780,.vote 7 8)],0x1000000067076d601000000067076d60100000005ec1d00010000000567c32a0100000004e369540100000004e3695401000000045f0f7e0100000003dab5a80100000004530b520100000003ceb17c01000000034a57a60100000003dab5a80100000003565bd20100000002d201fc0100000002adf5780100000002359fce010000000241a3fa0100000001c94e500100000001810956010000000108b3ac010000000144f47a0100000000d8a2fc010000000060216001000000004819080100000000180858010000000018085801000000000000000,0x21b140148050700c400004000000021801c4e3af0020e4010d20c520e281c0e08000043001c00400000000000000000000000e000000000000000000000,16⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,63],⟨[0,1,2],[3]⟩⟩,[(37246,.vote 3 4),(35075,.vote 4 5),(7495,.vote 5 6),(4239,.both 6 7),(5559,.late 3 8),(7468,.late 3 9),(2918,.slope 7 8)],0x10000000cc5d13c210000000bfd933a010000000b511ca32100000009e41983c100000008784ee5f1000000072cb3912100000006bd387001000000057d11bd91000000077197bca100000006c52125c100000004baa790410000000583a952e100000004d732bc0100000003745219610000000466c7cdf1000000026fed55f1000000025e195f91000000016b961ec100000004117e4ef1000000028aec5971000000018687960100000001045a6401000000028ae469710000000104540a61000000010462b061000000000000000,0x30a0800000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,63],⟨[0,1,2,3],[5]⟩⟩,[(14337,.vote 3 4),(46618,.vote 4 5),(13649,.vote 5 6),(5424,.vote 6 7),(146,.successor 5),(3385,.both 6 7),(3977,.both 7 8),(9964,.late 5 9),(2500,.slope 7 8)],0x10000000a661d46e10000000944dd6ce1000000077afbbb1100000007025db8e100000006920b5b7100000005accde3d100000004b1a186410000000614f3cb8100000004fc0e9d81000000038770be5100000004bcb44ef100000003a3cf20f100000002a9e05231000000035abb497100000001d9ec8b7100000001aa40d431000000010a0c4121000000033fa690e10000000207c8b4110000000137d4ed5100000000cfe64ea1000000026fb4232100000000cfe3574100000000cfed74a1000000000000000,0x18900880000006008408000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,63],⟨[0,1,2,3,5],[7]⟩⟩,[(16674,.vote 3 4),(40368,.vote 4 5),(18174,.vote 5 6),(8811,.vote 6 7),(189,.successor 5),(2754,.both 6 7),(5131,.both 7 8),(7899,.late 7 9)],0x1000000089dfd1c41000000072c90af8100000006cf308c4100000005c1ce79d100000005b53ded3100000004f4cedd0100000005180ab1c100000004b4dffee100000003de14d481000000046c6cf0f10000000409423e11000000034dd5fb3100000002d82da4810000000233ee4ff1000000021954414100000001a6e854c100000002a4b20f1100000001a6e5fa6100000000fdc6c2f100000000a926a9e100000001fb84858100000000a92ccd2100000000a92aeb41000000000000000,0x4480800400000800624044100020000008000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,63],⟨[0,1,2,3,5,7],[11]⟩⟩,[(26860,.vote 3 4),(31385,.vote 4 5),(19254,.vote 5 6),(8897,.vote 6 7),(2653,.vote 7 8),(129,.successor 5),(1888,.both 6 7),(3518,.both 7 8),(5416,.late 11 9)],0x100000005ec85e98100000005593b2281000000043cfcd38100000003cf59d201000000041400d081000000038eaa6c010000000321076a8100000002e0fcea810000000352f3848100000002e550830100000002b80a11c100000001f33efcc10000000195fc882100000001aa85e481000000015c0aee4100000001cfed3b610000000121fd337100000000adfec561000000007404c6c1000000015bfbbd8100000000740160c10000000073f8fc01000000000000000,0xcc0000048440180010022400000190008011204d0120000400002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,31,63],⟨[0,1,2,3,5,7,11],[]⟩⟩,[(1458,.height 6),(1458,.height 7),(1458,.height 8),(46922,.vote 1 2),(21975,.vote 4 5),(17027,.vote 5 6),(7779,.vote 6 7),(1923,.vote 7 8)],0x100000003e921100100000003e9211001000000036bfcee0100000002eed8cc01000000034246380100000002c52216010000000247fdf40100000002eed8cc010000000271b4aa0100000001f490880100000001776c66010000000123fefa01000000014db5b00100000000fa484401000000014db5b00100000000d0918e01000000007d24220100000000536d6c0100000000fa48440100000000536d6c0100000000536d6c01000000000000000,0xb2402822004401418180002,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,79],⟨[0,1,2],[]⟩⟩,[(2471,.height 7),(3537,.height 8),(23142,.vote 3 4),(32930,.vote 4 5),(25993,.vote 5 6),(8558,.vote 6 7),(2302,.both 5 6),(1066,.successor 6)],0x100000007614b01010000000797fecce100000006e743a88100000006098331010000000585cd5fc10000000447b3ef2100000003ddac612100000003dda96241000000032cefcb6100000002c2e83d61000000027c3789c100000002e63da661000000027c36186100000002358564c1000000037f83d241000000027c47a12100000001d74e4c0100000001617ab90100000001eeca5f4100000000d40aabc100000001617e5471000000008d644a010000000235985ee100000001617e547100000000d4166f01000000008d644a01000000008d672cc1000000000000000,0x821030400000000300800000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,95],⟨[0,1,2],[]⟩⟩,[(955,.height 7),(4439,.height 8),(24639,.vote 3 4),(34825,.vote 4 5),(25859,.vote 5 6),(4996,.vote 6 7),(2067,.both 5 6),(957,.successor 6),(1263,.slope 7 8)],0x100000005eb7ec481000000061c9bafb1000000057df01f4100000004b6d91881000000044098fe610000000322ff305100000002c3cf835100000002c3cddaa100000002e37f5c9100000002844faf9100000001c5f0559100000001e5a80f710000000186786271000000014702b6e100000002c3f669e100000001c609f811000000014712780100000000c820e90100000001bc4679a100000000be6591e1000000013d6cd311000000007ef8e201000000013d5a8391000000007eea3c01000000007ef7c6e1000000000000000,0xbf8583010000100103bf071980800000010000000000000000000000000000000,11⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,111],⟨[0,1,2],[]⟩⟩,[(842,.height 7),(4711,.height 8),(25784,.vote 3 4),(35565,.vote 4 5),(26251,.vote 5 6),(4913,.vote 6 7),(1934,.slope 7 8)],0x100000005bee8bc0100000005bee8bc010000000520095901000000048129f60100000003e24a930100000003e24a930100000003436b300100000002a48bcd0100000002f3f7d501000000025518720100000001b6390f0100000002a48bcd010000000205ac6a010000000166cd070100000002a48bcd010000000166cd0701000000011759ac0100000000c7eda401000000018d40c70100000000ee5a110100000000ee5a1101000000009ee6b60100000000ee441801000000009ed81001000000000000000,0x1000200007000006430803000300004000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,127],⟨[0,1,2],[]⟩⟩,[(992,.height 7),(4151,.height 8),(25672,.vote 3 4),(32808,.vote 4 5),(31352,.vote 5 6),(3981,.vote 6 7),(1045,.slope 7 8)],0x1000000059e7e6501000000059e7e6501000000050b59f0010000000478357b0100000003e511060100000003e51106010000000351ec910100000002bec81c0100000003e51106010000000351ec9101000000022ba3a70100000002bec81c01000000022ba3a70100000001987f320100000002bec81c0100000001987f320100000001987f320100000001055abd0100000001bc511e01000000010a971201000000010a97120100000000b1ba0c0100000000748ede01000000000000000,0xa00808000000034314040000000100000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,159],⟨[0,1,2],[]⟩⟩,[(6889,.height 8),(27950,.vote 3 4),(25096,.vote 4 5),(15431,.vote 5 6),(9731,.vote 6 7),(846,.both 1 2),(908,.successor 3),(1719,.successor 4),(2931,.both 5 6),(5461,.both 6 7),(3037,.successor 7)],0x100000007ed88d1b1000000096a3a13310000000853cc5001000000065c3cacf10000000626f617210000000432a4f61100000003d8965791000000043ebe1941000000044b9f1b51000000038f36799100000002b081611100000002ca856a7100000002707972b10000000256807d410000000398726eb100000002731cdf21000000017c53a61100000001224d242100000003b6b8c01100000001f498134100000001f4910d9100000000dc69c801000000021c2a04e100000000b40fe10100000000b40a42e1000000000000000,0x4900000010000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,191],⟨[0,1,2],[]⟩⟩,[(7154,.height 8),(21034,.vote 3 4),(25635,.vote 4 5),(22503,.vote 5 6),(15334,.vote 6 7),(1492,.successor 4),(4170,.both 6 7),(2678,.successor 7)],0x100000009b3a35d610000000a67272381000000096fc9f181000000081a48716100000007810f8d8100000005aa4f26810000000508516c810000000580cb7d4100000005e67a0e4100000004ef1cdc410000000400848061000000046653b28100000003c455f8810000000380802cc100000003005ed821000000020045e0510000000200407021000000018034dc4100000004008bc0a1000000028055145100000001802d9c0100000001001e6801000000010025a841000000000000000,0x12080000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,31,223],⟨[0,1,2],[]⟩⟩,[(6800,.height 8),(26822,.vote 3 4),(28368,.vote 4 5),(21390,.vote 5 6),(8489,.vote 6 7),(1083,.both 1 2),(1163,.successor 3),(3840,.both 5 6),(2044,.successor 6)],0x100000007df3a5ac100000008f76fbee1000000080b8fa8010000000650ff14e10000000633c3c6010000000547cee7c100000004d1e4db01000000045bf4600100000003f81adbe100000003822af501000000030329b981000000037008dfe100000002fa18f901000000028424fa0100000004e3e910010000000354bd2c01000000022047f001000000019835f40100000003d0e8ac0100000001b68d2401000000027b056e01000000011023f80100000000ebe06001000000000000000,0x100000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,31,255],⟨[0,1,2],[]⟩⟩,[(6637,.height 8),(25808,.vote 3 4),(24980,.vote 4 5),(21767,.vote 5 6),(20807,.vote 6 7)],0x100000008e6a2140100000008e6a214010000000828bf3d01000000076adc660100000006acf98f0100000006acf98f0100000005ef16b801000000053133e10100000005ef16b801000000053133e1010000000473510a01000000053133e1010000000473510a0100000003b56e33010000000473510a0100000002f78b5c0100000002f78b5c010000000239a8850100000003b56e33010000000239a885010000000239a88501000000017bc5ae01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,37],⟨[0,1,2],[]⟩⟩,[(14909,.height 7),(22731,.vote 3 4),(43650,.vote 4 5),(5044,.vote 5 6),(4970,.nested 4 5),(2485,.successor 5),(6212,.slope 6 7)],0x10000000ad4930d810000000c7f2727810000000a69f55a01000000077f797f81000000063f91bf010000000378a23c0100000002c6e8300100000002152e240100000007a31651c100000005e6c18a410000000378ab63c100000002152e2401000000016374180100000000b1ba0c0100000004dc1da70100000002152e24010000000378ab63c1000000016374180100000006f15a7101000000058de2af810000000378ab63c100000002c6e8300100000002152e2401000000016374180100000001637b6b01000000000000000,0x7c726000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,39],⟨[0,1,2],[]⟩⟩,[(373,.height 6),(14041,.height 7),(23431,.vote 3 4),(43596,.vote 4 5),(5719,.vote 5 6),(4805,.nested 4 5),(2402,.successor 5),(5633,.slope 6 7)],0x10000000aadd43ac10000000c4a3031c10000000a46b5ea0100000007750da6c1000000063fc15a81000000043c48e78100000002e4a20d010000000238cccb0100000007ed7c08e100000005e9fa6e2100000003908a88e100000002e4b0b301000000018d062f0100000000e130ed0100000004b2bb2b810000000203712001000000035b2edde10000000157aa8401000000055eb337c1000000035b2edde100000002037fc6010000000157aa84010000000157ae2d81000000000000000,0x7c7260000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,47],⟨[0,1,2],[]⟩⟩,[(281,.height 6),(13739,.height 7),(25957,.vote 3 4),(48127,.vote 4 5),(3164,.vote 5 6),(4006,.nested 4 5),(4726,.slope 6 7)],0x10000000a3acb60810000000aad68328100000008ffa37201000000071890488100000005a419f10100000004f82eb60100000003a05f9301000000024890700100000008a9c1f8c100000006896066410000000413058cc100000004bee7a001000000032dca1401000000019cac8801000000045d66b00100000002205de90100000003ead305c10000000203ba5e0100000002cc4af8c1000000011e80ba01000000011e880d01000000000000000,0x3e38c00000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,15,53],⟨[0,1,2],[]⟩⟩,[(1517,.height 6),(9263,.height 7),(26473,.vote 3 4),(48451,.vote 4 5),(10424,.vote 5 6),(3873,.slope 6 7)],0x100000008adba350100000008adba350100000007794f21010000000644e40d01000000051078f90100000003dc0de5010000000341d85b0100000002a7a2d1010000000644e40d01000000051078f90100000002a7a2d10100000002a7a2d101000000020d6d4701000000017337bd0100000003030bb20100000001cea09e0100000001cea09e0100000001346b14010000000268d6280100000001cea09e0100000001346b1401000000000000000,0x78cc00000700000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,55],⟨[0,1,2],[]⟩⟩,[(1578,.height 6),(9015,.height 7),(26510,.vote 3 4),(48690,.vote 4 5),(10488,.vote 5 6),(3719,.slope 6 7)],0x10000000893a285010000000893a28501000000076491120100000006357f9f0100000005066e2c01000000046ee91c01000000033fd7a90100000002a84b460100000006357f9f0100000005066e2c0100000002a84b4601000000033fd7a9010000000210c63601000000017939d30100000002f599500100000001c68f300100000001c68f3001000000012f0a200100000001c6a52901000000012f18c601000000000000000,0x78cc00040e00080000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,63],⟨[0,1,2],[]⟩⟩,[(803,.height 6),(9301,.height 7),(27236,.vote 3 4),(51581,.vote 4 5),(7485,.vote 5 6),(3594,.slope 6 7)],0x10000000802183801000000080218380100000006e104500100000005bff06801000000049edc8001000000049edc8001000000037dc89801000000025cb4b00100000005bff06801000000049edc8001000000025cb4b001000000037dc89801000000025cb4b001000000013ba0c801000000033064950100000001e9d5f30100000001e9d5f30100000001468ea20100000000fb992e01000000000000000,0x3c66018100e000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,15,79],⟨[0,1,2],[]⟩⟩,[(11481,.height 7),(16733,.vote 3 4),(26876,.vote 4 5),(21640,.vote 5 6),(2513,.wait 1 2 1),(2748,.successor 3),(4253,.nested 4 5),(8913,.both 5 6),(4842,.successor 6)],0x10000000a192a72410000000d37f663110000000b6fa9edc1000000077ac55a4100000007df2616a1000000057ebdeef100000004e6914f71000000044e920de1000000074713f4d10000000616d87e510000000428829ed1000000031e624f9100000002864039d100000001ee30c6a1000000064f702471000000035706358100000003571b2a61000000017be2fa01000000039076bcc1000000013021fda1000000013032c181000000000000000,0xd4a4a40200000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,95],⟨[0,1,2],[]⟩⟩,[(10113,.height 7),(14397,.vote 3 4),(37583,.vote 4 5),(24009,.vote 5 6),(1965,.both 1 2),(144,.successor 2),(2109,.successor 3),(5894,.both 5 6),(3785,.successor 6)],0x10000000a1eb974410000000bf1139c810000000a8b1a848100000007c34f6b2100000007bf34dac1000000065d6b5fe100000005a85331a100000004f34c214100000004f3596301000000043e4777e100000002d43273b1000000038942130100000002d43027e1000000021f2607c100000005a840486100000003892bcc31000000021f22f801000000016a175001000000016a0bb9c1000000000000000,0x24920c000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,111],⟨[0,1,2],[]⟩⟩,[(16762,.height 7),(18699,.vote 3 4),(50171,.vote 4 5),(9578,.nested 4 5),(4789,.successor 5)],0x10000000f858bc8810000001285c08cc10000000f78714a810000000bc66aac810000000ab45fa50100000008074d3a0100000006b0c05b01000000055a337c010000000f9eea2b010000000c9b3a0b4100000008eba0278100000006b0c05b01000000055a337c010000000403a69d01000000095dd2c6010000000403a69d0100000006b0b7334100000002ad19be0100000002ad126b01000000000000000,0x11348d2218000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,127],⟨[0,1,2],[]⟩⟩,[(15285,.height 7),(17621,.vote 3 4),(67093,.vote 4 5)],0x10000000ed8f181010000000f5fc427010000000daa7578010000000bf526c9010000000a3fd81a010000000a3fd81a01000000088a896b0100000006d53abc010000000bf526c9010000000a3fd81a0100000006d53abc01000000088a896b0100000006d53abc01000000051fec0d01000000088a896b01000000051fec0d01000000051fec0d01000000036a9d5e01000000000000000,0x18202000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,21,3],⟨[0,1,2],[]⟩⟩,[(3847,.height 5),(12072,.height 7),(30293,.vote 3 4),(43037,.vote 6 7),(3584,.both 3 4),(1660,.successor 4),(5507,.wait 6 7 7)],0x10000000c7f2e7fa10000000ccb85d6810000000b0f7c978100000008d6013461000000079d592bc100000009a72a31f1000000089e3cf5c1000000061b57b2210000000a06bc1bc1000000088ca34f61000000053f2eb821000000073a9be3f1000000061b5f75a100000004068c04810000000658d204a100000004f43b8ae1000000030dabd9110000000419c05bf1000000030db39c91000000019535bd41000000055fbcac0100000004baa5a281000000034bc51e0100000002ddb7f40100000003de9bbe0100000002265159010000000302673901000000014a285f010000000226591c8100000000dc208a010000000226591c8100000000dc208a0100000000dc26c001000000000000000,0x180000e060f84e0704000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,21,5],⟨[0,1,2],[]⟩⟩,[(22354,.height 7),(20604,.vote 3 4),(17289,.vote 6 7),(7024,.wait 1 2 1),(7273,.both 3 4),(3637,.successor 4),(7273,.both 5 6),(14546,.nested 6 7)],0x10000000dc82b34c100000015a493e76100000010944e24710000000a3c641c210000000b0d8572410000001220a392210000000d16acdf5100000008b9c9eed1000000106e94b9310000000c3765b5b100000006fb161d710000000ceaa9e23100000008b9c9eed1000000053c474fa10000000c050306c100000007da6c67e1000000045ce98b4100000007ae696ac1000000045ce98b4100000001bec700010000000dca146761000000099932247100000005d13072410000000c04eb122100000007da57df51000000045cd86ed1000000097378b931000000061bad35b1000000029e249d7100000007ae54e231000000045cd86ed100000001beb94fa100000007ae5fdeb1000000045ce1969100000001bec0a2a10000000437282b5100000001bec0a2a1000000000000000,0x1002420800,5⟩,
  ⟨⟨[0,0,1,3,5,5,21,7],⟨[0,1,2],[]⟩⟩,[(3109,.height 5),(4450,.height 6),(8342,.height 7),(31923,.vote 3 4),(1524,.vote 5 6),(46415,.vote 6 7),(2896,.both 3 4),(1342,.successor 4)],0x10000000cbbc63f010000000d155c1d010000000b47b6c901000000095c23ae0100000008148c52010000000a311a8c0100000008f9d8ca0100000006a768ff810000000a89a2420100000008f541c00100000005b424b80100000007a3587c810000000665ff3281000000046c81e00100000006710498a100000004e1aeb60100000003330a1281000000046e7600810000000333076f8100000001dd55440100000003d261b901000000026e996e010000000361d8fe0100000001fe13d581000000026e975201000000010acf8e0100000001bcaa088100000000b1d7580100000001bcbc580100000000b1e5fe0100000000b1e3e201000000000000000,0x600021c260f8ce0f02060c000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,21,11],⟨[0,1,2],[]⟩⟩,[(353,.height 5),(353,.height 6),(3798,.height 7),(44255,.vote 0 1),(29268,.vote 3 4),(748,.vote 5 6),(21224,.vote 6 7)],0x1000000043dae92010000000436f2f00100000003bb23618100000003455d3c0100000002c480f40100000003312a560100000002ba6781010000000243a4ac0100000003a1e3c201000000032b20ed01000000023d9b430100000002a02b3201000000023381d00100000001c6d86e0100000001ef3e3a0100000001787b65010000000101b8900100000001b2a588010000000145fc260100000000d952c401000000005ae50b010000000046b22501000000003c98b201000000001e4c5901000000001432e601000000001432e601000000000000000,0x2808080000e16f09c1b85bc3383e19c0e0c000000000040000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,3,5,5,21,15],⟨[0,1,2],[]⟩⟩,[(4314,.height 5),(4314,.height 6),(188555,.height 7),(2450759,.vote 0 1),(1384642,.vote 3 4),(10769,.vote 4 5),(49694,.vote 5 6),(906953,.vote 6 7)],0x1000000c0f4e09601000000c0f4e09601000000aaeb6d290100000094e1f9bc010000007ed8864f0100000093eb2060010000007e5d19a10100000068cf12e201000000ab795c9c0100000095eb55dd010000006acf485f010000007f6675c2010000006a53dbb101000000554141a001000000572ef4580100000041a0ed99010000002c12e6da01000000544a6844010000003f37ce33010000002a2534220100000004d23ecc0100000002e48c14010000000172460a0100000000f6d95c0100000000f6d95c01000000000000000,0x50037f80fffffffffffa01ffffffffffffffe03ffffffffffffffffc3c3fffffffffffffff01ffffffffffffffffffc03fffff8ffffffffffe01e038771b83e1671b82e3707060001ffffffffffc1803ffffffffffffff01ffffffffffffffff870ffffffffffffffe03ffffffffffffffffff00fffffc7fffffffffc030031907fbd800000ffffffffffffffffbffffffffffcffffffffff3ffffffff9fffffff9ffffff9fffff3e030ffffffffffffff80fffffffffffffffffffffe0000807fffffefffffffffcffffffff9ffffffe7fffff9ffffcfffdbe000003ffffffffffffffffffefffffffffffffffffffbffffffffffffffffffefffffffffffffffffff7ffffffffffffffffff7fffffffffffffffffeffffffffffffffffffbffffffffffffffffe7fffffffffffffffcfffffffffffffff9ffffffffffffff3ffffffffffffcffffffffffff9fffffffffff3ffffffffff3fffffffffcff7e063f03ff7e01fff7fffffff9ffffffe7fffff9ffffdfee00fff7ffffbfe001800000,96⟩,
  ⟨⟨[0,0,1,3,5,5,21,21],⟨[0,1,2],[]⟩⟩,[(5717,.height 5),(14807,.height 7),(43731,.vote 3 4),(83,.vote 5 6),(25370,.vote 6 7),(203,.successor 1),(5514,.both 3 4),(4574,.nested 6 7)],0x10000000eba04b5010000000ed51ba9c10000000caf0196710000000b21eecd81000000098016a1a10000000e09c2a7610000000ca03c6b6100000008ed4377410000000b67e8644100000009aeda3c41000000063cd30bc10000000a5329fe2100000008e9a6661100000005da3b5d01000000084a334b210000000743a1b3610000000474d53901000000057b56f9210000000474c805510000000249897601000000070ac9e26100000005c3a0096100000003356bd04100000004427256010000000331cebf11000000014728710100000004426759810000000331c597510000000147211e0100000001eaac65210000000147168e41000000000000000,0x311140c420380000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,21,23],⟨[0,1,2],[]⟩⟩,[(4135,.height 5),(4135,.height 6),(10980,.height 7),(45248,.vote 3 4),(2904,.vote 5 6),(28745,.vote 6 7),(3852,.both 3 4)],0x10000000ee48bd1010000000ee48c69810000000ce7ef7ba10000000b86ce770100000009d65dcac10000000d9e8c45a10000000c02354f4100000008eed821010000000beb2158810000000a3aafc78100000006b9660e810000000a16aa3aa100000008723a10e100000005d52afa010000000883ae3241000000067440504100000004391bea8100000005d95d50a100000004391e2661000000027447d801000000049f0aade100000002c5d1de01000000024f8674e100000000ec9b4a01000000024f8674e100000000ec9b4a0100000000ec9d1381000000000000000,0x1888a0604180000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,21,31],⟨[0,1,2],[]⟩⟩,[(1024,.height 5),(1024,.height 6),(4182,.height 7),(48738,.vote 0 1),(35239,.vote 3 4),(9792,.vote 6 7)],0x1000000056d54f2010000000559ccf20100000004b6351001000000042d734c01000000037b356a0100000003d8052e01000000035de96a0100000002c8f78801000000046cf7100100000003d8052e0100000002ae216a0100000003087b4c010000000290d56a0100000002192f8801000000028e5f880100000001f96da60100000001647bc40100000001de9788010000000166f1a60100000000ef4bc40100000000927c0001000000003a980001000000003a980001000000000000000,0xc00140c14462883800000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,3,5,5,21,37],⟨[0,1,2],[]⟩⟩,[(9930,.height 6),(13358,.height 7),(27917,.vote 3 4),(28628,.vote 4 5),(633,.both 1 2),(9250,.both 3 4),(6856,.nested 4 5),(3428,.successor 5)],0x100000010004a582100000013f9be6a6100000010a578e3c10000000ac6655c4100000009fce399410000000f2a9bf5810000000c351620110000000765ff48010000000f2aa2e7510000000c35118c310000000765fd25210000000c35061f3100000009fce2aee1000000058c7f7601000000099e2778e10000000765fc88e100000003544c7a010000000765f5f391000000058c7d2c11000000023832fc0100000009fcd8fc6100000007c4acf3c100000003544aa5410000000765f5f391000000058c7d2c11000000023832fc010000000354449c410000000238312741000000000000000,0x442c440c000,6⟩,
  ⟨⟨[0,0,1,3,5,5,21,39],⟨[0,1,2],[]⟩⟩,[(9575,.height 6),(12881,.height 7),(29146,.vote 3 4),(29562,.vote 4 5),(8919,.both 3 4),(6611,.nested 4 5),(3306,.successor 5)],0x10000000faec52c51000000131db1db61000000100d5a3b210000000a845120f100000009a1a583e10000000e743fa3410000000bc57ba83100000007225a63010000000ed5b232210000000bc561e4e100000007224e5d310000000c68939c6100000009a17296110000000559b6f901000000093db5f3710000000722506c110000000335e2d50100000007580b67810000000559aeab310000000223e2ca01000000077d9bce210000000335d886e10000000559aeab310000000223e2ca010000000223dc2561000000000000000,0x8588c0c000,7⟩,
  ⟨⟨[0,0,1,3,5,5,21,47],⟨[0,1,2],[]⟩⟩,[(9688,.height 6),(9688,.height 7),(49302,.vote 3 4),(31323,.vote 4 5)],0x1000000103da37801000000103da378010000000e134968010000000be8ef580100000009be95480100000009be95480100000008a96840010000000737d6e0010000000be8ef580100000009be9548010000000737d6e00100000008a96840010000000737d6e0010000000569e128010000000569e128010000000454b42001000000033f8718010000000454b42001000000033f871801000000022a5a1001000000033f871801000000022a5a1001000000000000000,0x201030000,6⟩,
  ⟨⟨[0,0,1,3,5,5,21,53],⟨[0,1,2],[]⟩⟩,[(11605,.height 6),(11605,.height 7),(38204,.vote 3 4),(27037,.vote 4 5),(740,.both 1 2),(10810,.both 3 4)],0x10000000fca3ac76100000011bf9e6e410000000efa1ebdc10000000a93e8f6a1000000096f1b1d4100000011b98316a10000000e4434a15100000008a57a64010000000f279350410000000c62139fc100000006d70fff410000000e442366610000000bac27cf61000000067c1bcb010000000b3d73eae100000008a5702c6100000003e410ad0100000008a56b6cc1000000067c13475100000002980b1e0100000008a56b6cc1000000067c13475100000002980b1e0100000003e40455a10000000298044e41000000000000000,0x10841405070000,7⟩,
  ⟨⟨[0,0,1,3,5,5,21,55],⟨[0,1,2],[]⟩⟩,[(11177,.height 6),(11177,.height 7),(39211,.vote 3 4),(28023,.vote 4 5),(10412,.both 3 4)],0x10000000f80a9e04100000010ec3ceb810000000e6caf55810000000a55c484c10000000915ffca8100000010df3887010000000dbd8fe2e10000000853d7f4010000000e6caf55810000000bed21bf8100000006967234810000000e7c24e0e10000000b3e035541000000063ee1f7010000000ac98507c10000000853de264100000003bf5461010000000892ac9821000000063ee720e1000000027f8d9601000000063ee720e1000000027f8d9601000000027f91b781000000000000000,0x2010a05070000,7⟩,
  ⟨⟨[0,0,1,3,5,5,21,63],⟨[0,1,2],[]⟩⟩,[(10117,.height 6),(10117,.height 7),(54142,.vote 3 4),(25624,.vote 4 5)],0x100000010f5bed10100000010f5bed1010000000eb2d893010000000c6ff255010000000a2d0c17010000000a2d0c1701000000090b98f8010000000789aa24010000000eb2d893010000000c6ff2550100000007ea25d901000000090b98f8010000000789aa240100000005a73f9b0100000005a73f9b010000000485cc7c010000000364595d010000000485cc7c010000000364595d010000000242e63e010000000242e63e01000000000000000,0x80080c000,6⟩,
  ⟨⟨[0,0,1,3,5,5,21,85],⟨[0,1,2],[]⟩⟩,[(35475,.height 7),(28097,.vote 3 4),(954,.wait 1 2 1),(14190,.both 3 4),(7095,.successor 4),(14190,.both 5 6)],0x100000018968e62610000001b3b2ba50100000016b0f3e821000000110563e1e10000000fe1ada2a100000019875a13a100000014fd2256c10000000e2ddc114100000013495864210000000fe1ada2a10000000912675d21000000119586d2c10000000e2ddc1141000000075e95cbc10000001861e70711000000161bc163410000000e2aea91f100000010710c66610000000e2aea91f100000007ede552010000000b597e0261000000088317d6e10000000367a322c1000000051b7c52e10000000367a322c1000000000000000,0x100001000,5⟩,
  ⟨⟨[0,0,1,3,5,5,21,87],⟨[0,1,2],[]⟩⟩,[(35405,.height 7),(29191,.vote 3 4),(14162,.both 3 4),(7081,.successor 4),(14162,.both 5 6)],0x100000018c9b243a10000001ae7e462c100000016a57d8be1000000113345ce210000000fd9a7e1610000001934eef82100000014f28821410000000e26b276c10000001304030d610000000fd9a7e161000000090dd236e100000011510da2c10000000e26b276c1000000075adccc410000001d03f3c97100000016109664c10000000e23c2741100000013901a2c710000000e23c2741100000007e9e3ee01000000087ecb15210000000365ead5410000000365ead541000000000000000,0x200002000,5⟩,
  ⟨⟨[0,0,1,3,5,5,21,95],⟨[0,1,2],[]⟩⟩,[(20127,.height 7),(54078,.vote 3 4),(25650,.vote 5 6),(145,.both 5 6)],0x100000011f196809100000011ef5497410000000fb16a04510000000fb307efa10000000d737f71710000000fb48e39b10000000d76a3a6c10000000b38b913e10000000fa647d7d10000000d6a974dd100000008f33639d10000000b33a8e47100000008f5be518100000006b7d3bea1000000091a129ee100000006d5c8001100000004917d614100000008ff5a340100000006bf83a701000000047fad1a010000000008e823a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,21,117],⟨[0,1,2],[]⟩⟩,[(28737,.height 7),(71103,.vote 3 4),(6,.successor 1),(154,.both 3 4)],0x100000019a36d47c100000019a951c1210000001672309a710000001336c73781000000100555f9a10000000cf8b66f210000000cf4099ec10000000cd8b04c0100000016748205c1000000133dd21cc10000000cd0863e4100000009bdf67c2100000009b94ea8a100000009a284390100000009bdf67c2100000009b94ea8a100000009a28439010000000683368921000000067e93b281000000066c582601000000000db6a32100000000091dc641000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,3,5,5,21,119],⟨[0,1,2],[]⟩⟩,[(28659,.height 7),(71192,.vote 3 4),(148,.both 3 4)],0x1000000199272938100000019979d944100000016635514e10000001329f1a9010000000ffa8c884100000010229682010000000ceb0915810000000ccfc324010000001664fb908100000013310ac7810000000cc7ea84810000000cea41e6e100000009b28ca441000000099bd25b010000000cea41e6e100000009b28ca441000000099bd25b0100000009b1ed4bc1000000067a1033010000000667e192010000000009175081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,21,127],⟨[0,1,2],[]⟩⟩,[(37502,.height 7),(62498,.vote 3 4)],0x1000000218786d001000000218786d0010000001d5695f6010000001925a51c0100000014f4b442010000001925a51c0100000014f4b4420100000010c3c368010000001d5695f6010000001925a51c0100000010c3c3680100000014f4b4420100000010c3c368010000000c92d28e0100000014f4b4420100000010c3c368010000000c92d28e0100000010c3c368010000000c92d28e010000000861e1b401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,23,3],⟨[0,1,2],[]⟩⟩,[(18229,.height 7),(30182,.vote 3 4),(24901,.vote 6 7),(5919,.both 3 4),(2945,.successor 4),(5513,.both 5 6),(11875,.nested 6 7),(436,.slope 5 6)],0x10000000f08b844010000000f35b0a4210000000d7e4d09010000000a32e1992100000008ea0cb4610000000c441aaf410000000a87c26c3100000006facab8310000000b4ff0f87100000009f14983b100000005ae720071000000086168e0210000000719f734e10000000442ca83210000000664204f81000000038cf63141000000038cf347f1000000016b942c0100000008a49d7e0100000007cffc5901000000053a5aff2100000004a7503061000000064505e831000000036dd84a3100000004f8c2e9b100000002217f9271000000038d04c6e1000000016ba22b21000000038cf70b41000000016b972ea1000000016b94da61000000000000000,0x821004100000,5⟩,
  ⟨⟨[0,0,1,3,5,5,23,5],⟨[0,1,2],[]⟩⟩,[(21780,.height 7),(27226,.vote 3 4),(19104,.vote 6 7),(7087,.both 3 4),(3543,.successor 4),(7087,.both 5 6),(14173,.nested 6 7)],0x1000000107caa7441000000132261fe61000000102721cb910000000b809931e10000000ac4c5fc010000000faddca4910000000cc0bc76f100000008807458510000000e55ffbcd10000000be6e3bf1100000006cd0f2ed10000000ad1c95eb100000008807458510000000519d61be100000007a6e54c2100000004404109f100000004404109f100000001b346aa010000000b7ba40161000000095a07239100000005aaf1fe0100000009ba65519100000007a6e878f1000000044043af510000000788e514d100000005f36c6c11000000028cde85d100000005b7f560b1000000044043af5100000001b348c7e10000000440516af100000001b353c46100000001b353c461000000000000000,0x20004841000,5⟩,
  ⟨⟨[0,0,1,3,5,5,23,7],⟨[0,1,2],[]⟩⟩,[(15868,.height 7),(29277,.vote 3 4),(34395,.vote 6 7),(4547,.both 3 4),(2273,.successor 4),(4547,.both 5 6),(9094,.nested 6 7)],0x10000000c7ba146410000000d96ade0a10000000c0e9084d100000008dc884b61000000082dd5f2c10000000af83c1b310000000973bf9e710000000683537df10000000a620bb411000000091e29e291000000056bf8a7d100000007b41d0f910000000683537df1000000041e8e5fe1000000058b54d4a10000000341a52b110000000341a52b1100000001839c840100000006001e74d100000003a30066c100000004e8ea127100000002ba4c33f100000003d186149100000001a2f15dd100000002ba4c33f100000001175557e100000002ba430c3100000001174e04e100000001174e04e1000000000000000,0x1000c10783030400000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,23,11],⟨[0,1,2],[]⟩⟩,[(408,.height 5),(408,.height 6),(3726,.height 7),(44883,.vote 0 1),(28859,.vote 3 4),(637,.vote 5 6),(21077,.vote 6 7)],0x1000000043bed5a010000000434252a0100000003b808b40100000003425c310100000002c06997010000000336afe90100000002b4bd4f01000000023e76fd01000000039ada0001000000032493ae010000000238070a0100000002a2a11401000000022c5ac20100000001c1c0b801000000017a2b86010000000103e53401000000013fce1e0100000000d534140100000000690e88010000000051b5f801000000004609b001000000002304d80100000000175890010000000017589001000000000000000,0x10300004e16f09c1b85bc2707c27038300000000008000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,23,15],⟨[0,1,2],[]⟩⟩,[(185,.height 5),(185,.height 6),(3865,.height 7),(49052,.vote 0 1),(27774,.vote 3 4),(734,.vote 5 6),(18204,.vote 6 7)],0x100000004085076010000000408507601000000038f2665010000000315fc5401000000029cd243010000000310b1590100000002978748010000000223a83201000000039462ba01000000032083a4010000000238c5780100000002a759930100000002337a7d0100000001c4e66201000000016633380100000000f2542201000000014bbc510100000000dd28360100000000250cdd01000000001fc1e201000000000fe0f101000000000a95f601000000000a95f601000000000000000,0x201807ff887fffe0ffe08e1dc260f859c260b84c0c180007400407fc000101f7fffffffffcfffffffff3fffffbf9ffffefbb80060000feffffe7f7f7a000000000000,36⟩,
  ⟨⟨[0,0,1,3,5,5,23,21],⟨[0,1,2],[]⟩⟩,[(88,.height 5),(12794,.height 7),(32144,.vote 3 4),(17605,.vote 5 6),(37216,.vote 6 7),(82,.both 3 4),(71,.nested 6 7)],0x10000000cde2444c10000000cde2466810000000b6e7b56f10000000b69197f2100000009fb0fa3c10000000a1bc36b6100000008ab63340100000008973d5f010000000b691a170100000009fb100901000000071e4b5a810000000734f110e100000005c438904100000005b51c308100000002eeadbdd100000002e216320100000002e216fc8100000002d8041201000000001f9ebf0100000000194945d1000000000f31290100000000115b59d1000000000ca4e2310000000005140c81000000000c97269100000000050910010000000005097541000000000000000,0x10088880080000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,3,5,5,23,23],⟨[0,1,2],[]⟩⟩,[(68,.height 5),(13284,.height 7),(42526,.vote 3 4),(8121,.vote 5 6),(35882,.vote 6 7),(64,.both 3 4),(55,.nested 6 7)],0x10000000d5c4ef3410000000d5c5263410000000bdf020f410000000b4b76650100000009cf6ca10100000009e2cb390100000008c053818100000008b293a9810000000bdadba3410000000a5eccb7410000000766250f410000000777072b4100000005f9aaa88100000005eddf7081000000030691ce0100000002fcc05e0100000002fcd4fe0100000002f4f82e0100000000139cd341000000000bc241010000000009d4dba10000000003ef14810000000009c720010000000003e418010000000003ee6801000000000000000,0x803031b08000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,23,31],⟨[0,1,2],[]⟩⟩,[(1076,.height 5),(1076,.height 6),(2960,.height 7),(56366,.vote 0 1),(30850,.vote 3 4),(1074,.vote 4 5),(6597,.vote 6 7)],0x1000000048e35ce01000000048a346a0100000003fbf466010000000369b2fe0100000002d7719601000000031e08e00100000002960a6c0100000002415abc01000000035e32a80100000002eaba1c010000000203c90401000000025878b40100000001e500280100000001905078010000000192dec4010000000120ad5e0100000000fe0f100100000000a95f60010000000099ec4c01000000003d91b801000000003d91b801000000000000000,0x380034461a2306000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,23,37],⟨[0,1,2],[]⟩⟩,[(9584,.height 6),(12893,.height 7),(28559,.vote 3 4),(30110,.vote 4 5),(8928,.both 3 4),(6617,.nested 4 5),(3309,.successor 5)],0x10000000fb2798bc100000013223a84c100000010112820010000000a86c831c100000009a3ea7e810000000ed9733b010000000bc85cde01000000072411d7010000000e778736810000000bc82465c10000000723f77cc10000000c6ba33b4100000009a3d26201000000055b00900100000007241669010000000336a89601000000055b045f01000000022466a001000000097e321cc1000000077f5a5b01000000033691ff810000000759e01901000000055b045f01000000022466a001000000022469ac01000000000000000,0x8c2c448000,6⟩,
  ⟨⟨[0,0,1,3,5,5,23,39],⟨[0,1,2],[]⟩⟩,[(9206,.height 6),(12384,.height 7),(28682,.vote 3 4),(31619,.vote 4 5),(8575,.both 3 4),(6356,.nested 4 5),(3178,.successor 5)],0x10000000f13e2c4910000001260dab0210000000f6ec641210000000a1c6ea43100000009427caa610000000e434357c10000000b5130d4f100000006dbe7b8010000000e434ee0e10000000b513a71e100000006dbec34710000000c347b20610000000942689d910000000524edca0100000006dbd7839100000003162846010000000524e048f1000000020ec584010000000733b0312100000003162c1e610000000524e048f1000000020ec58401000000020ebab661000000000000000,0x230b1110000,6⟩,
  ⟨⟨[0,0,1,3,5,5,23,47],⟨[0,1,2],[]⟩⟩,[(9232,.height 6),(9232,.height 7),(47669,.vote 3 4),(33867,.vote 4 5)],0x10000000f79f1d0010000000f79f1d0010000000d69af70010000000b596d100100000009492ab0010000000a514be001000000084109800100000006e0dd40010000000b596d100100000009492ab00100000006e0dd400100000008f11fa00100000006e0dd40010000000528a5f001000000042084c00100000003186390010000000318639001000000021042600100000003186390010000000210426001000000000000000,0x288900000,6⟩,
  ⟨⟨[0,0,1,3,5,5,23,53],⟨[0,1,2],[]⟩⟩,[(10379,.height 6),(10670,.height 7),(37102,.vote 3 4),(32180,.vote 4 5),(9669,.both 3 4)],0x10000000eb036da310000001001d810610000000da7a0956100000009d31daa1100000008a1dd2b21000000104eeb59910000000cf4671ca100000007da2a0d010000000d9b238fe10000000b40ec14e1000000063b28aaa10000000d9094c7710000000a898b653100000005e18ab38100000007da38ce310000000393d03e0100000005e196ff2100000002628ad40100000007f605739100000005ccc6a0a10000000251e422010000000251edf821000000000000000,0x308850060000,6⟩,
  ⟨⟨[0,0,1,3,5,5,23,55],⟨[0,1,2],[]⟩⟩,[(9904,.height 6),(10474,.height 7),(37113,.vote 3 4),(33283,.vote 4 5),(9226,.both 3 4)],0x10000000e4f6f5a610000000f91987ec10000000d4a9390c1000000099a983a21000000086eef2c410000000fca5816310000000c8ec48c51000000079cd55e010000000d321d5bc10000000aeb186dc1000000060f7409410000000d62b5f4410000000a27226a6100000005b18c5301000000079cd7ce610000000382fd9a0100000005b18e5b51000000025753bc010000000588c958510000000236b620010000000236b7c041000000000000000,0x6110a00c0000,6⟩,
  ⟨⟨[0,0,1,3,5,5,23,63],⟨[0,1,2],[]⟩⟩,[(9177,.height 6),(9177,.height 7),(44623,.vote 3 4),(37024,.vote 4 5)],0x10000000f625755010000000f625755010000000d553a9f010000000b481de901000000093b0133010000000a418f8e01000000083472d80100000006d65fb4010000000d553a9f010000000b481de901000000072de47d0100000008e37c6a0100000006d65fb4010000000520c7c701000000041a396c010000000313ab11010000000313ab1101000000020d1cb601000000020d1cb601000000000000000,0x8288900000,6⟩,
  ⟨⟨[0,0,1,3,5,5,23,87],⟨[0,1,2],[]⟩⟩,[(31656,.height 7),(36687,.vote 3 4),(12663,.both 3 4),(6331,.successor 4),(12663,.both 5 6)],0x10000001629a4f031000000180e6ac721000000143f7cea910000000f60df40710000000e2bddbdd1000000164b908d8100000012babd67e10000000ca716e82100000011006441d10000000e2bddbdd100000008184d37110000000f4662ffc10000000ca716e821000000069377bb6100000013ba9324210000000ca4834fb10000000ca4834fb100000007135ef00100000007989947710000000309d6e9610000000309d6e961000000000000000,0x1001010000,5⟩,
  ⟨⟨[0,0,1,3,5,5,23,95],⟨[0,1,2],[]⟩⟩,[(19334,.height 7),(55723,.vote 3 4),(24823,.vote 5 6),(119,.both 5 6)],0x1000000113e6fc3f1000000113c957ac10000000f1502cb610000000f16567e610000000ced701c110000000f1502cb610000000cf0041d710000000ac8716e210000000f0bdfafb10000000ce620d2b1000000089aa318b10000000ac235c801000000089cb6fab10000000675244b61000000068db98d710000000460eb76c1000000067b73560100000004524ce40100000000074f4961000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,3,5,5,23,119],⟨[0,1,2],[]⟩⟩,[(27568,.height 7),(72311,.vote 3 4),(121,.both 3 4)],0x1000000189b1f8661000000189f592b51000000158a5765510000001271291fc10000000f60266e110000000f810de7210000000c693475e10000000c52e84001000000158bb0cde10000001276f6bde10000000c4c7e10a10000000c68b22f410000000950c30791000000093e2e30010000000950c30791000000093e2e30010000000638519941000000062974200100000000076ebca1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,23,127],⟨[0,1,2],[]⟩⟩,[(34643,.height 7),(65357,.vote 3 4)],0x10000001ef92748010000001ef92748010000001b1a025f01000000173add7601000000135bb88d01000000173add7601000000135bb88d010000000f7c93a4010000001b1a025f01000000173add76010000000f7c93a401000000135bb88d010000000f7c93a4010000000b9d6ebb010000000f7c93a4010000000b9d6ebb010000000b9d6ebb0100000007be49d201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,3],⟨[0,1,2],[]⟩⟩,[(14760,.height 7),(35331,.vote 3 4),(35517,.vote 6 7),(3919,.wait 5 6 5),(8970,.nested 6 7),(1504,.slope 5 6)],0x10000000ca14510010000000bb5a8ed610000000aad3c4ad100000009c67c434100000007ea8ea1e100000009180f747100000007ea8ea1e1000000060cf71311000000088ebe140100000007c3c46881000000052d2ed38100000005f8287f01000000052d2ed38100000003e1e40901000000033c4f28d1000000014b4e740100000006ce6406010000000580027ad1000000053ee9ad410000000408a345e10000000408a345e100000002d0b2f111000000033c31d28100000001f0eab18100000001f0eab181000000014b472101000000014b574641000000000000000,0x70006060000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,5],⟨[0,1,2],[]⟩⟩,[(15930,.height 7),(42009,.vote 3 4),(26545,.vote 6 7),(4411,.wait 5 6 5),(9676,.nested 6 7),(1429,.slope 5 6)],0x10000000d01fe0b810000000d47d16ee10000000b8878db910000000a0d15be4100000008965ea1e10000000a75a9eb3100000008965ea1e1000000069720a29100000009c92b3e010000000863489701000000059783490100000006fd65f00100000005978349010000000431a0a201000000037e9fc6910000000165db540100000006fd7674e100000005f10b8b910000000464cca5e100000005912a45310000000464cca5e100000003187c50910000000431bdee01000000037ec8f1010000000218def70100000002cbd3f4010000000218def7010000000165e9fa010000000165d7b141000000000000000,0x1800180c2041000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,7],⟨[0,1,2],[]⟩⟩,[(11256,.height 7),(38727,.vote 3 4),(3076,.vote 5 6),(41786,.vote 6 7),(1927,.wait 5 6 5),(3228,.nested 6 7)],0x10000000a547dc5810000000a385b0b61000000092e1572510000000871ed6841000000074c26846100000008475ef731000000074c268461000000062df4d2510000000869260e01000000077555100100000005315880010000000625297e010000000531588001000000040f5a380100000002bc94388100000001cb5da80100000002009ed25100000001a6288c4100000001a6288c410000000169d91841000000012d8d440100000000b4ee5c0100000000b4ee5c0100000000789ee80100000000789b4841000000000000000,0xe001e21e1381c01000000040000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,3],⟨[0,1,2],[]⟩⟩,[(15051,.height 8),(18436,.vote 3 4),(21085,.vote 6 7),(23044,.vote 7 8),(3529,.wait 5 6 5),(7664,.nested 6 7),(10096,.nested 7 8),(1096,.slope 5 6)],0x100000010413c13810000000f2bc39ba10000000e23ff1eb10000000d61f3c0c10000000b3dc7dea10000000be489c3510000000abddfbaa1000000091bce82310000000c15ae6c010000000b339a7201000000084e992e0100000008c30ac00100000007e0f6c60100000006a54758010000000589c807b10000000352a3ac010000000777bab2e100000006127ef51100000004ad9197a100000003b1175c0100000002c4d1850100000002c4e43331000000011b8702010000000a29d58881000000089a5c14b100000008661437c100000006cfabd6a1000000064fc3b2a1000000053b75fb310000000637bae901000000046e40a70100000004009e3f010000000352b2520100000002c4f682b1000000011b95a8010000000485886bc1000000037ceadea100000002767fd73100000001a94a8301000000011b870201000000011b95f3c1000000000000000,0x10d5000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,11,5],⟨[0,1,2],[]⟩⟩,[(11139,.height 8),(36605,.vote 3 4),(20041,.vote 6 7),(15413,.vote 7 8),(3198,.wait 5 6 5),(5356,.nested 6 7),(8248,.both 7 8)],0x10000000b193bc4010000000aede8764100000009d09b4861000000097076488100000008140bbec100000008b7d3ae610000000792301a4100000006a523f22100000008ba95db8100000007c60c170100000005dcf88e01000000066233c581000000056daa010100000004b0c7830100000003e8b091e10000000258656d010000000544f77421000000044ca2b3e100000003848d8341000000029b04f68100000001f44423c100000001f455f1e100000000c81ced0100000006a1495ec100000005e80aa76100000004f3980ac1000000052ade82010000000471bc664100000003e8beb4a100000004d2053a81000000044189ec8100000003209350810000000341c0118100000002b144c381000000025870bc0100000001f468416100000000c82b9301000000029b1551c100000001f451c521000000012c26610100000000c819960100000000c827d481000000000000000,0x50008d5010000000003000203a88040020040000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,7],⟨[0,1,2],[]⟩⟩,[(9804,.height 8),(35810,.vote 3 4),(717,.vote 5 6),(23967,.vote 6 7),(14914,.vote 7 8),(2814,.wait 5 6 5),(4714,.nested 6 7),(7259,.both 7 8)],0x100000009c4cba8c1000000097b0df4e100000008a38e12610000000863640fa10000000730bb146100000007996c461100000006be70a4b100000005f80bb821000000079061ecb100000006d7a95fa100000005292951c1000000057feb35f100000004c732a8e10000000420edf6610000000370bc11210000000210773fa100000004a36371c100000003c8ce567100000003376a7391000000024b2e2f5100000001b862b49100000001b858b17100000000b027bfe10000000532c7530100000004701c14e100000003fdd1a531000000038f80989100000003bef6803100000002c09e3231000000025ea78951000000021076b6c100000001b858b17100000000b027bfe1000000025fa4d54100000001d71d38e100000001083ad28100000000b027370100000000b01f3481000000000000000,0x7a303000000007500001cd48882000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,11],⟨[0,1,2],[]⟩⟩,[(7226,.height 8),(36359,.vote 3 4),(1462,.vote 5 6),(27206,.vote 6 7),(18864,.vote 7 8),(1817,.wait 5 6 5),(3043,.nested 6 7),(4024,.nested 7 8)],0x100000007aab4f981000000076e7ab22100000006bfb8789100000006d3356b4100000005d6ccd9e10000000609e535610000000560db5ea100000004f882a85100000006184b6cc1000000057d8ab9c100000004480953c1000000047db1e64100000003e2f13341000000037abc908100000002e652d03100000001e0230a010000000365d4f94100000002c839bc31000000028f6257f100000001d36d4141000000017320d9a100000001732d62b100000000b7384c01000000039ab8154100000002f9eba9e100000002773d9e5100000001c6c449c1000000015513ac81000000011c4612310000000071b2720100000001f5e0f761000000018dedc50100000001551660c100000000aa862cc10000000071aec8810000000071b8cfc1000000000000000,0xf730600000000001da110200000079960c0803800003c0000200000000000000000000000000a0000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,11,15],⟨[0,1,2],[]⟩⟩,[(6710,.height 8),(33839,.vote 3 4),(2091,.vote 5 6),(28515,.vote 6 7),(22195,.vote 7 8),(1266,.wait 5 6 5),(2120,.nested 6 7),(3265,.both 7 8)],0x10000000731dec071000000070e692ae10000000663a9ddf10000000648c711e1000000057d097ba100000005d8b4cd3100000005399d828100000004c7e436a100000005f22bc1c100000005566ab5c1000000041ee89dc10000000480df668100000003e51e5a81000000036642702100000002d53f257100000001f4f614e100000002fc4f84d1000000025831cf6100000002309917610000000198d6c1a1000000016a8fc001000000016a9d7f6100000000d2db29a1000000022a972d3100000001db5e9461000000013ce98c1100000000edb0f34100000000c61b3d61000000004f3fc1a1000000011538078100000000ed9f4f810000000076ca2801000000004f317001000000004f3c6f81000000000000000,0x1d7980c00000000000732d18808000001f6ac1c0800ed00000768000008008000000000000000000000000000002c000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,21],⟨[0,1,2],[]⟩⟩,[(11500,.height 8),(39459,.vote 3 4),(23622,.vote 6 7),(8103,.vote 7 8),(3402,.both 5 6),(5443,.nested 6 7),(8472,.both 7 8)],0x10000000b32eb11210000000ad81f4b8100000009c5a6c51100000009af53ae410000000834b766a10000000905ad4ce100000007d9e0656100000006efeb99c100000008a41035e100000007bc60afe100000005ed01a3e10000000698a508e1000000059f24c76100000004e58b15c10000000414a3ca110000000272bd730100000005a5794c41000000049356cf2100000003ac3c410100000002a94d54d1000000020a509131000000020a55251100000000d0e4ef01000000054825a92100000004964ca9610000000414ca55410000000355114ce100000002c40382e10000000272dc48c1000000020a67749100000000d0f39501000000020a6960c100000000d0f51ec100000000d0f8c841000000000000000,0xf661000075000ed6208000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,23],⟨[0,1,2],[]⟩⟩,[(10612,.height 8),(39417,.vote 3 4),(26024,.vote 6 7),(7968,.vote 7 8),(3139,.both 5 6),(5022,.nested 6 7),(7817,.both 7 8)],0x10000000a559e32210000000a01d79f5100000009048f699100000008efee8fc10000000792901661000000082e6a9c61000000073ebfc9e10000000666d95c3100000007f95c381100000007238e55110000000577f28f1100000005f57934c100000005301b72110000000484d2ef0100000003c40c3bf100000002426be7e10000000535d8fbf10000000438e1d3e100000003639e36110000000274b6cc6100000001e1fe7da100000001e207a56100000000c0cea2a1000000043b853f6100000003c4062301000000028d4838e1000000024267072100000001e207a56100000000c0cea2a100000001e2018c7100000000c0c9c1e100000000c0d114e1000000000000000,0x3b58c0000768003dd6180c000e00400000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,31],⟨[0,1,2],[]⟩⟩,[(8279,.height 8),(36935,.vote 3 4),(1665,.vote 5 6),(28972,.vote 6 7),(14947,.vote 7 8),(1807,.both 5 6),(2892,.nested 6 7),(4501,.both 7 8)],0x1000000089dddd921000000086da24111000000079dbe80d100000007836c16c1000000067c3535e100000006fc4130f10000000635db881100000005a96496b10000000703ec38d1000000064ac1e0d100000004d86d30d100000005554aaab1000000049c2052b1000000040e603301000000036143e7710000000245371261000000045374a4d10000000383bd750100000002c6449e910000000243417ae100000001b0b42e2100000001b0a1dea100000000eb1bd8210000000272832241000000014d0caaa100000001157e4b21000000006eff6221000000014d1b0d21000000006f0de661000000006eff4061000000000000000,0x3dd61800001da0000007bac3000e0003800100000000000001000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,11,37],⟨[0,1,2],[]⟩⟩,[(4945,.height 7),(2747,.height 8),(25855,.vote 3 4),(26976,.vote 4 5),(16554,.vote 5 6),(16240,.vote 6 7),(4486,.vote 7 8),(2198,.nested 6 7)],0x100000009fa5f114100000009f282bd01000000091670d901000000084a179d81000000075e4d110100000006f80ff88100000006339fe2810000000586b7f801000000071cbed7010000000653113381000000049aed6b8100000005578dfe81000000047b7c1a8100000003af22df01000000022625670100000001d78dc601000000044c681a0100000003af352e810000000274cf5781000000020c0049810000000188ff4cc100000000ebc6e301000000009d2f4201000000041d36cd81000000038fbc8a810000000274c8048100000002e2d0f681000000025556b38100000001d7951901000000009d2f420100000000ebd1df81000000009d369501000000000000000,0x803d98080034c40100f74e3204800d3000400000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,39],⟨[0,1,2],[]⟩⟩,[(4643,.height 7),(2579,.height 8),(25023,.vote 3 4),(25266,.vote 4 5),(17594,.vote 5 6),(18018,.vote 6 7),(4813,.vote 7 8),(2064,.nested 6 7)],0x1000000095e47f6010000000956e65001000000088846ce0100000007c86a980100000006eb07ca0100000006a1374e0100000005d297cc010000000530422e0100000006bebde60100000005f01e64010000000452df60010000000503f84a01000000043558c80100000003757c92010000000204801f0100000001bab6f60100000004093ad6010000000375a13101000000024e6de70100000001ec0297010000000171001c8100000000dd5b7b01000000009392520100000003580bf301000000024e5f41010000000230d8a90100000001bac59c01000000009392520100000000dd7174010000000093a0f801000000000000000,0x3b7805001d984000ed3a3582040000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,47],⟨[0,1,2],[]⟩⟩,[(2308,.height 7),(3033,.height 8),(22038,.vote 3 4),(30784,.vote 4 5),(19074,.vote 5 6),(15736,.vote 6 7),(4381,.vote 7 8),(1549,.nested 6 7),(1097,.both 7 8)],0x100000007107d0ae10000000709cb9de10000000670fcf6e100000005e59129f1000000053f5fa8e100000004fa22da41000000046154334100000003f2fca6c1000000051985a7010000000480b70001000000034f19b20100000003c8858c41000000032fb6e54100000002a699a4a100000001861194f100000001559989e10000000309d0d251000000029b079d9100000001bd7534110000000178359bb1000000011abb62a100000000a8799c5100000000736478a100000001bb3a0bd1000000014c6c3ac1000000006ed098a100000000a6308e41000000006ecb0981000000000000000,0x3b4e0ecc00000769c1a600000f69c0ed3a1886980003a60000200000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,53],⟨[0,1,2],[]⟩⟩,[(8393,.height 8),(34117,.vote 3 4),(7216,.vote 5 6),(31414,.vote 6 7),(12188,.vote 7 8),(2155,.nested 6 7),(4517,.both 7 8)],0x10000000979bf2bb100000009692376d1000000087d2a3901000000086400df91000000075af7254100000007e78905a1000000072400b7e100000006aab9a8310000000870b57161000000078095466100000005a054f061000000067b20e5f100000005818117e100000004a0cad92100000002ce1de131000000027bb81e61000000044f724bd100000003937c029100000002d785b95100000002a01d74f100000001eda6cec100000001562da71100000000f0c89e2100000002b7fe6d710000000236c2ee7100000001ce70fec1000000009a26e221000000009a233a81000000000000000,0x1da70c0000766000003b4e18019000d40000400000000000280000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,11,55],⟨[0,1,2],[]⟩⟩,[(8302,.height 8),(34120,.vote 3 4),(6974,.vote 5 6),(31875,.vote 6 7),(12483,.vote 7 8),(2018,.nested 6 7),(4229,.both 7 8)],0x1000000096ad85db1000000095b4b41510000000871a8de610000000853a27e11000000074ec9298100000007db4f8321000000071b5223e100000006a030b9d10000000865ff09210000000778795f21000000059d6e0b21000000066530f91100000005808fe82100000004a1794fa100000002dfd734310000000285fd74610000000448b9b491000000038c06d21100000002cf53ef9100000002a1c8fe5100000001edfab4e100000001667b3a1100000000fad8482100000002129aebb100000001b0f0774100000000904ce421000000009056af01000000000000000,0x1da70c0000766000003b4e0600640035000010000000000000a00000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,63],⟨[0,1,2],[]⟩⟩,[(7122,.height 8),(33837,.vote 3 4),(6256,.vote 5 6),(33080,.vote 6 7),(15699,.vote 7 8),(1294,.nested 6 7),(2712,.both 7 8)],0x1000000083fe94e810000000835f06a81000000076cab8d810000000759012881000000067e48bc8100000006fc3c4f81000000065b619e8100000005e2540001000000076530e28100000006996dcc810000000501e7a08100000005afc00a8100000004e3fcf481000000042ce3280100000002d91a5c81000000026c0a690100000003c07f710100000003140cb681000000026799fc0100000002641f7a0100000001bd60b3010000000180375d810000000107bf83010000000115a49f01000000005c8b6301000000005c8dd901000000000000000,0x769c30000000ed3800000f69c0c0069800000e980000200000000000000000a0000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,95],⟨[0,1,2],[]⟩⟩,[(2588,.height 8),(35053,.vote 0 1),(22402,.vote 3 4),(10232,.vote 4 5),(8731,.vote 5 6),(13555,.vote 6 7),(6732,.vote 7 8),(350,.wait 5 6 5),(357,.both 7 8)],0x100000003a6af529100000003a9b0f481000000035eb56c410000000312992a9100000002c8be5bc100000002af1593f1000000026f0df9f1000000023146ed21000000029aae1591000000025aa67b9100000001da97479100000002191e837100000001d916e9710000000199cf7e810000000159f781e100000001183fec6100000001ee2d3fd100000001af495f11000000012dbfcc9100000000e207151100000000ac363a1100000000acf8c12100000000812908210000000036cb26c10000000015eddc210000000015e7dc81000000000000000,0x6060400000000ccb040000041ccb0400000000010000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,127],⟨[0,1,2],[]⟩⟩,[(281,.height 7),(2822,.height 8),(39539,.vote 0 1),(26106,.vote 3 4),(1008,.vote 4 5),(1910,.vote 5 6),(18742,.vote 6 7),(9593,.vote 7 8)],0x10000000413f56b010000000413f56b0100000003bb2e5e0100000003626751010000000309a044010000000337e7308100000002ecc9740100000002af5508010000000367b24c01000000030eeb3f01000000025d5d250100000002b6243201000000025d5d2501000000020496180100000001a3c4f001000000015307fe010000000237e9be0100000001e72ccc010000000193b0ba010000000142f3c80100000000f236d60100000000f236d60100000000a179e4010000000010143601000000000000000,0xd3060000000000034c0028000000dd310205000000150000000000300000000010000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,139],⟨[0,1,2],[]⟩⟩,[(3754,.height 5),(33784,.height 8),(17416,.vote 6 7),(15015,.gap 5 7),(15015,.nested 6 7),(15015,.successor 7)],0x10000001e6a470c610000001bf7cbb7010000001a384e866100000022f5b926810000001caac63241000000192bd14f410000001712d50c410000001712d24d210000001393daab0100000011d45d7a6100000012e0d8dcc100000010c7e043410000000eaee400410000000eaee22b810000000dfbe71401000000064af4c9010000001caac017c10000001712cbe48100000012e0d8dcc10000000dfbe05d410000000a7ce8bb210000000a7ced4f010000000431f88601000000122dd70e810000000dfbe05d410000000a7ce8bb21000000064aef4ac10000000431f4dc810000000431f88601000000000000000,0x1000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,11,143],⟨[0,1,2],[]⟩⟩,[(3744,.height 5),(33699,.height 8),(17626,.vote 6 7),(14977,.gap 5 7),(14977,.nested 6 7),(14977,.successor 7)],0x10000001e56ab36410000001be5ca57010000001a276a7d4100000022df2175810000001c984234c1000000191b9c23c10000001703f81dc10000001703ec36e1000000138748e50100000011c8e9f5a100000012d4b3bb4100000010bd1ab1c10000000ea576abc10000000ea5712d810000000df2da2f010000000646ec12010000001d4ab83dc10000001703d8fd0100000012d49dc2410000000df2dc03c10000000a762662610000000a7621ce81000000042f480c010000000df2c60ac10000000a761412e10000000646db9741000000042f3d0f81000000042f396601000000000000000,0x1000000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,159],⟨[0,1,2],[]⟩⟩,[(3693,.height 5),(33235,.height 8),(18758,.vote 6 7),(14771,.gap 5 7),(14771,.nested 6 7),(14771,.successor 7)],0x10000001debbfb0e10000001b83728f0100000019cb3af0e1000000226449b4810000001c3384694100000018c31aab4100000016b2d84b4100000016b2d58c210000001342690f01000000118a3170e100000012924fe1c10000001082112b410000000e71cecb410000000e71ccf6810000000dc1ba80010000000630c720010000001e6fc9a5a1000000183f045a6100000012924fe1c10000000e71ca37610000000a51474c210000000a514be001000000042084c0010000000a51474c210000000420811681000000042084c001000000000000000,0x8000000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,175],⟨[0,1,2],[]⟩⟩,[(42416,.height 8),(21227,.vote 6 7),(24238,.nested 6 7),(12119,.successor 7)],0x1000000294f0e5b0100000027f4542601000000238d7aa34100000028a1b4ea0100000021dc158a8100000022896efb810000001dcbe6eb810000001b16762b010000002491864b01000000202aacc8410000001e7947af810000001f26a120810000001a6919108100000017b3a850010000000d8b376c010000000a28699101000000241dfca8010000001d585d48810000001692bcb0810000001692bf218100000010ee0e6ec10000000a2869910100000006c59bb6010000000a28748d8100000006c5a30901000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,191],⟨[0,1,2],[]⟩⟩,[(42191,.height 8),(21645,.vote 6 7),(24109,.nested 6 7),(12055,.successor 7)],0x1000000291702360100000027be1df981000000235d3eeba1000000286a96ce8100000021ae2856c1000000225a93be410000001da37ba1410000001af1b9df01000000245fe7a8010000001fff089a210000001e4ff205410000001efc5d6cc10000001a45454fc10000001793838d810000000d78dcef810000000a1aa69e01000000245fc635810000001da35f10c1000000167401de4100000017936900a100000010d701dbe10000000a1a97f80100000006bc65500100000006bc68f981000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,223],⟨[0,1,2],[]⟩⟩,[(33450,.height 8),(16375,.vote 6 7),(16725,.gap 5 7),(16725,.nested 6 7),(16725,.successor 7)],0x10000001b91f6fd41000000198b954d0100000017d4f3df4100000021555bcb810000001b4236bac100000016e5b317c100000015073188c100000015baa21e6100000012118f11010000001096bdd52100000012396f32410000000f6bacdbc10000000d8d2b4cc10000000e04cbb0810000000c760a6401000000059b84ad010000001dac48be21000000179923ad6100000011e9aeefc10000000e7c6c14410000000a47c89281000000095887cb0100000003bd031e0100000003bd031e01000000000000000,0x400000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,11,255],⟨[0,1,2],[]⟩⟩,[(33265,.height 8),(66735,.vote 6 7)],0x10000002175793b010000002175793b010000001dbdc118010000001dbdc118010000001a0608f5010000001dbdc118010000001a0608f501000000164e50d2010000001dbdc118010000001a0608f501000000164e50d2010000001a0608f501000000164e50d201000000129698af010000000edee08c010000000b27286901000000164e50d201000000129698af010000000edee08c010000000edee08c010000000b272869010000000b27286901000000076f704601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,3],⟨[0,1,2],[]⟩⟩,[(14965,.height 8),(19729,.vote 3 4),(20566,.vote 6 7),(22527,.vote 7 8),(3807,.wait 5 6 5),(7607,.nested 6 7),(10032,.nested 7 8),(769,.slope 5 6)],0x1000000101adfa7c10000000f1b0eb8e10000000e13ff88b10000000cf35e53410000000b401689a10000000be31964010000000ac121ed61000000092844b0710000000c087123c10000000b26f6f8c10000000844fe12c100000008b9a6934100000007d82c6841000000069d98ca810000000583597ad1000000034ece3a01000000061070dd5100000004bf3128a100000003acde6d4100000002c1a7472100000002c1ad9fd1000000011a44be010000000a0a6592c10000000890a7d2b100000007fd28fc4100000006d70391a100000006580ef561000000054c5417710000000630c1a1c100000004690d79c100000003fc3bcf41000000034eca908100000002c1ad9fd1000000011a44be0100000003883557a1000000028aa83c7100000001a7619ec1000000011a411481000000011a462841000000000000000,0x469000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,15,5],⟨[0,1,2],[]⟩⟩,[(13851,.height 8),(31543,.vote 3 4),(19636,.vote 6 7),(14446,.vote 7 8),(3798,.wait 5 6 5),(7029,.nested 6 7),(9280,.nested 7 8),(417,.slope 5 6)],0x10000000e5056b3c10000000e9b0cb5410000000d0bf900c10000000b885527810000000a7ae557810000000ba48892510000000a059636c100000008916cc4810000000babdfa1410000000a55cf454100000007a9ae8d41000000089b31f1c100000007452195c1000000062157b581000000051bcaa9210000000310aa0601000000059e9ca6a1000000047b3693810000000367e012c1000000028de798e1000000028de7a42100000001058e020100000008fc7faa4100000007f032f6c10000000664ad4f81000000070b89895100000005ef5e2ec100000004fdfbbd81000000069019974100000005bcd03c4100000004163d86410000000484f9e9c100000003b1b08ec10000000310adaf81000000028de7a42100000001058e02010000000354034981000000027018b88100000001885a8141000000010591ab81000000010591b481000000000000000,0x20ea000000100400000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,7],⟨[0,1,2],[]⟩⟩,[(12340,.height 8),(35560,.vote 3 4),(19666,.vote 6 7),(14169,.vote 7 8),(3534,.wait 5 6 5),(6256,.nested 6 7),(8265,.nested 7 8),(210,.slope 5 6)],0x10000000cc26b82010000000c7be665c10000000ba1f1eda10000000a4f569e41000000095fa2674100000009e254287100000008f739e34100000007af18766100000009f1d69e810000000937054d4100000006d4ebffc100000007363f2901000000067b6dd7c10000000577204501000000048deb730100000002bb88cf810000000502a90221000000040a633ac1000000030959770100000002470144810000000246f7ea2100000000e92c620100000007141403a100000005baf0df410000000552885b41000000047efd1f61000000051dbd944100000003a4d0a8c1000000034b5280c100000002bb9b1f010000000246fc7e0100000000e9300b8100000002ff60bcc100000002380502a1000000015dd88c0100000000e93b080100000000e9338c81000000000000000,0x41c800000010000c000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,11],⟨[0,1,2],[]⟩⟩,[(7352,.height 8),(35598,.vote 3 4),(1603,.vote 5 6),(27019,.vote 6 7),(19759,.vote 7 8),(1773,.wait 5 6 5),(2969,.nested 6 7),(3927,.nested 7 8)],0x100000007d2d356c1000000079f2265a100000006ebff1df100000006d0fb518100000005fc8b95610000000635bfce61000000058974b161000000051d8d311100000006489fdc8100000005a9020b810000000469c6698100000004a6be528100000004072081810000000398d5a48100000002ff66e89100000001f6f41a8100000002cc6867710000000294f43cb100000001d93fbbc1000000017f9c0a61000000017faf66f100000000c3fae601000000035f12468100000002ec9ffd61000000026f9f0c1100000001bbd84481000000014ce4f281000000011573a991000000006efe4e8100000001843ca881000000014cc87dc100000000a65c8041000000006ee85581000000006ef7d2c1000000000000000,0x1ee60600000000000734200000000f3d68e301c001c000000000000000000000000000028000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,15,15],⟨[0,1,2],[]⟩⟩,[(7367,.height 8),(35214,.vote 3 4),(1640,.vote 5 6),(27396,.vote 6 7),(19810,.vote 7 8),(1753,.wait 5 6 5),(2937,.nested 6 7),(3883,.nested 7 8)],0x100000007d1bed70100000007a7e3e42100000006f3f92eb100000006a0787b0100000006032f15e1000000063e1f7ce100000005915ce6e10000000524ab87d1000000065270118100000005b1d1e781000000047095938100000004afa42781000000040f05fd81000000039f2f9e810000000304a1d95100000001fc63b48100000002cba142310000000294bf937100000001d9c391c100000001826626e100000001825729b100000000c75b280100000002e5c275e1000000026aec7bd100000001b6d6878100000001491e268100000001123df551000000006dad648100000001801fc98100000001493e1ac100000000a4a50c41000000006dc35d81000000006db75fc1000000000000000,0x3da6060000000000039a1000001e7ad18c06000000000000000000000000001400000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,21],⟨[0,1,2],[]⟩⟩,[(11560,.height 8),(39071,.vote 3 4),(21911,.vote 6 7),(10053,.vote 7 8),(3419,.both 5 6),(5471,.nested 6 7),(8515,.both 7 8)],0x10000000b2efbd7710000000ae6bde57100000009d2d40041000000094a3f2a21000000083fbd53c10000000911ce56f100000007e46eb18100000006f93ce79100000008afca131100000007c6df9c1100000005f50aae1100000006a199a00100000005a6c7479100000004ec2f10c1000000041a20c6a10000000276161ca1000000049988a08100000003b12f2fb100000002acfeff71000000020d222f91000000020d1473f100000000d20c40e1000000054f052861000000049c3dae01000000041a1204810000000359689c8100000002c79c648100000002760a4e21000000020d02247100000000d1fd9ae1000000020d18015100000000d20f186100000000d2041be1000000000000000,0x7508000350007b4408018010000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,23],⟨[0,1,2],[]⟩⟩,[(10552,.height 8),(45352,.vote 3 4),(20314,.vote 6 7),(7896,.vote 7 8),(3121,.both 5 6),(4993,.nested 6 7),(7772,.both 7 8)],0x10000000a35600b5100000009f36ee18100000008f79429d1000000087aee7e610000000787a7d2b10000000822a4b4710000000734536cf1000000065da3797100000007ede9729100000007194f2d9100000005701aa39100000005ecf018510000000528adba11000000047e5a0aa100000003beaa72a1000000023f38ba810000000432c65591000000035eb54c6100000002712f91f100000001df48e0c100000001df569c6100000000bfc2758100000004354996f100000003be7ade310000000289851ed1000000023f12aa2100000001df444ce100000000bfb3cf8100000001df39577100000000bfab0b2100000000bfb607a1000000000000000,0x8840000751001ed6301d4003b401000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,31],⟨[0,1,2],[]⟩⟩,[(8425,.height 8),(35903,.vote 3 4),(2018,.vote 5 6),(28850,.vote 6 7),(16279,.vote 7 8),(1675,.both 5 6),(2679,.nested 6 7),(4170,.both 7 8)],0x100000008dfd29d7100000008bc6f54e100000007e63facf1000000078e146d2100000006bc7dd17100000007454ed361000000067b51f19100000005ea684fd10000000757ac22f100000006968da8f1000000051450b4f1000000059d92b83100000004dc743e3100000004438e89a1000000038db479c10000000270e00ac10000000390a0274100000002c7eaf61100000002641decf100000001c6c900c100000001c6dfe421000000010502c6410000000258de99f100000001348636e100000001012d8a210000000066da7e41000000013485fea10000000066d13a610000000066e389e1000000000000000,0xf758c00000ed000001eeb218300c0000000000000000800000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,15,37],⟨[0,1,2],[]⟩⟩,[(5213,.height 7),(2896,.height 8),(24750,.vote 3 4),(37657,.vote 4 5),(16991,.vote 5 6),(10175,.vote 6 7),(2317,.nested 6 7)],0x10000000973703881000000098402c641000000089c02af4100000007a3700a8100000006cc02814100000005c2dd4ec1000000052db827c100000004dadd37c100000005e9889981000000052db9122100000004198696c100000004b5928e7100000003f2db4c01000000033c91f3e100000002285e4001000000019e46b00100000003e25011410000000296e0a7c1000000022864f6c1000000019e4b43e100000000f890d00100000000a5b5e00100000004564c734100000003c1274c410000000296dcfe41000000030add09c10000000275b7e2c100000001f125498100000000a5b5e00100000000f8964e4100000000a5b98981000000000000000,0x30174f30082cc6030dd9c4fc000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,39],⟨[0,1,2],[]⟩⟩,[(4845,.height 7),(2692,.height 8),(23778,.vote 3 4),(39350,.vote 4 5),(17767,.vote 5 6),(9414,.vote 6 7),(2153,.nested 6 7)],0x100000008c8bfee8100000008d82631410000000800838e4100000007197aa88100000006513e484100000005a7d3ebc100000004d03148c100000004832c7cc100000005a7d12ca100000004d02e89a100000003cf7df3c1000000048331fb0100000003ab8f58010000000302223c610000000201755001000000018117fc01000000039c131c4100000002680ae8c10000000201612bc100000001810a406100000000e70e6401000000009a099801000000037d519341000000026815e5410000000249495fc100000001ce11cb81000000009a09980100000000e6fde9410000000099fe9b81000000000000000,0x1b02e9e50020b30c061bb399e60000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,47],⟨[0,1,2],[]⟩⟩,[(2047,.height 7),(3207,.height 8),(20752,.vote 3 4),(34926,.vote 4 5),(19776,.vote 5 6),(13279,.vote 6 7),(3190,.vote 7 8),(1528,.nested 6 7),(1297,.both 7 8)],0x100000006e575a49100000006f31db561000000065ccc436100000005b8d2c0910000000530295f6100000004e926d4810000000452d5628100000003e83659c10000000509eb63c1000000047399f1c10000000346f70dc100000003bc83f0810000000326327e8100000002a04354210000000181527e710000000152dbe0e10000000292794ed100000001b7e446d100000001747c5c7100000001180bd30100000000a6a9fcd10000000072bef1a100000001b55ac0110000000148067f41000000006d5dfda100000000a3efc601000000006d4a8401000000000000000,0x41fe703ac188804003b4e06b40083dd1c0ed3a1c41a60001a60000800000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,53],⟨[0,1,2],[]⟩⟩,[(4393,.height 7),(4632,.height 8),(42104,.vote 3 4),(6751,.vote 5 6),(27879,.vote 6 7),(12288,.vote 7 8),(1953,.nested 6 7)],0x100000009e06103c100000009dbb8ff8100000008dbd7eea1000000087c848d0100000007884786c1000000083d190bf10000000767af690100000006cd0942e100000008d4dbe84100000007d2a6d54100000005ce3caf4100000006b481a8c100000005b24c95c100000004be0f8f8100000003223b1801000000029db5500100000003b5289e8100000002eaca96c100000002c4491b2100000001f9eb1361000000018d91580100000001090b900100000002905368c10000000212a41dc100000001a2ecdf81000000008b9e3001000000008bb07f81000000000000000,0x32100001d32108000ed3860074c00000769c08012002401800000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,15,55],⟨[0,1,2],[]⟩⟩,[(4028,.height 7),(4921,.height 8),(41425,.vote 3 4),(6687,.vote 5 6),(28157,.vote 6 7),(12992,.vote 7 8),(1790,.nested 6 7)],0x100000009e265fb8100000009de21740100000008e03b48c10000000883c6760100000007908b9d810000000846137a610000000772abe90100000006d8b2cbc100000008d9d47d8100000007d9cc0e8100000005d9bb308100000006c028728100000005c020038100000004cce52b010000000340039b0100000002b339200100000003b3418f0100000002e673238100000002ccd278410000000200040cc100000001a65f7101000000011994f60100000001e696a681000000018026490100000000800f3401000000008007e101000000000000000,0x32100001d30200003b4e060074c00001d9800002000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,63],⟨[0,1,2],[]⟩⟩,[(2211,.height 7),(5732,.height 8),(35090,.vote 3 4),(6188,.vote 5 6),(31840,.vote 6 7),(17956,.vote 7 8),(983,.nested 6 7)],0x10000000926c7964100000009246f9c8100000008425b54610000000800e97c010000000724b1244100000007cd08ff510000000714495001000000067f5ec101000000083ed75dc1000000075b9718c10000000595168ec1000000066a46f941000000058706b44100000004aace5c81000000037a3c640100000002d63df8010000000362e77d81000000029bc16f41000000029bc16f4100000001d49b610100000001ebfb44010000000147fcd80100000000d2d7d481000000004644480100000000464f4481000000000000000,0x69840000034c000003b4e04006a0000034c000010000000000000080000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,95],⟨[0,1,2],[3]⟩⟩,[(52549,.vote 3 4),(1844,.vote 5 6),(18829,.vote 6 7),(1832,.vote 7 8),(5211,.wait 5 6 5),(4168,.nested 6 7),(9868,.late 3 8),(5699,.late 3 9)],0x10000000de626a3810000000c2cd615010000000c1b4628110000000c34a4e8510000000aa310a5f100000009a0a331010000000a56ebb241000000091839b2e1000000098566e061000000094c66530100000006fbd31b0100000006f933fc6100000006c0336f0100000005b5b9a901000000060a38d3e1000000037df0e08100000005184cc2410000000475475c41000000028c1ceb0100000001e9178501000000032f4e1c910000000146197201000000032f606c1100000001462818010000000146250b41000000000000000,0x400000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,95],⟨[0,1,2,3],[5]⟩⟩,[(27811,.vote 3 4),(4032,.vote 5 6),(34637,.vote 6 7),(13744,.vote 7 8),(3882,.wait 5 6 5),(3882,.wait 7 8 7),(12012,.late 5 9)],0x10000000c80c0cc410000000b5d2599010000000ad19f00c10000000a476e5ec10000000b065c59c10000000a1dc273c10000000954697e010000000a283b1dc1000000093fa137c1000000076e6d6bc10000000842315c410000000759977641000000067b688b0100000006ea6b79c100000004955ec981000000043b3f7f8100000003c1b63781000000025535be0100000001dbac7601000000037535bce100000001d133cc01000000025f69fbc100000000f2f7318100000000f2f73181000000000000000,0x20000004000000000800000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,95],⟨[0,1,2,3,5],[7]⟩⟩,[(29071,.vote 3 4),(3633,.vote 5 6),(35748,.vote 6 7),(14351,.vote 7 8),(3376,.wait 5 6 5),(3376,.wait 7 8 7),(10445,.late 7 9)],0x100000009e1955e010000000968439c2100000008f01a8901000000085500a84100000008cbdd2101000000081ccc48010000000834613821000000080ab001010000000676323301000000068dc4b6210000000664137f0100000005a2e3f201000000060378150100000003fc47700100000003add46e0100000003442c1701000000020737ec01000000019d8f95010000000301bc0a8100000001947dce0100000002103d920100000000d34bd40100000000d34bd401000000000000000,0x80000000000000802000000008000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,95],⟨[0,1,2,3,5,7],[11]⟩⟩,[(885,.height 7),(40182,.vote 3 4),(2930,.vote 4 5),(31645,.vote 6 7),(12771,.vote 7 8),(2593,.wait 5 6 5),(1783,.wait 7 8 7),(7212,.late 11 9)],0x100000007d476246100000006f88c4e61000000065249b9e100000005ec3f0c2100000005e641a05100000006286d02e100000005c262552100000004f64cf9a100000004e3ea20a1000000047ddf72e100000004540b8881000000049e479d01000000030f88a6410000000339051151000000027fdbbca1000000018ebda301000000013d9a2701000000024f2cc2b10000000136a65e010000000195a7b20100000000a23bea4100000000a24a3dc1000000000000000,0x1020030080008000048000002000000001c000000001480000000002,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,95],⟨[0,1,2,3,5,7,11],[]⟩⟩,[(1552,.height 7),(2971,.height 8),(51322,.vote 1 2),(8170,.vote 3 4),(4975,.vote 5 6),(21652,.vote 6 7),(7940,.vote 7 8),(1419,.wait 5 6 5)],0x100000003c1a72341000000041a75834100000003c1a723410000000368d8c34100000003c1a5a4010000000368d7440100000002b73a8401000000031008e40100000002b73a8401000000025e6c2401000000028707141100000001accf6401000000018bd41041000000015f6ce04100000000da35d10100000000adcea101000000014384799100000000aa00820100000000de05cf110000000058ce60010000000058cfdf41000000000000000,0x80000c3040c28202,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,15,127],⟨[0,1,2],[3]⟩⟩,[(57832,.vote 3 4),(23096,.vote 6 7),(9536,.late 3 8),(9536,.late 3 9)],0x1000000132ee3800100000011d8ddd2a1000000110d3c00010000000eeb9480010000000cc9ed00010000000da1c5e2010000000cc9ed00010000000aa84580010000000fe81290010000000eeb9480010000000aa84580010000000ba4c390010000000aa845800100000008869e0001000000071ad90001000000055422c001000000055422c00100000004434f000100000004434f000100000003327b400100000003327b40010000000221a780010000000221a78001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,127],⟨[0,1,2,3],[5]⟩⟩,[(30620,.vote 3 4),(37957,.vote 6 7),(11047,.vote 7 8),(6586,.wait 7 8 7),(13790,.late 5 9)],0x10000000f16fa1fc10000000d8c7125c10000000b1c430dc10000000a775f31c10000000bde8eda410000000a5405e04100000008db298f010000000e48de73c10000000cbe5579c100000009a94385c10000000b10732e410000000985ea3441000000080d0de30100000005a2be498100000004d4a29d8100000004068a5c0100000003386eb00100000003386eb001000000026a530401000000026a530401000000019c375801000000019c33ed81000000000000000,0x200001000000020000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,127],⟨[0,1,2,3,5],[7]⟩⟩,[(28860,.vote 3 4),(2386,.vote 5 6),(40599,.vote 6 7),(12325,.vote 7 8),(5116,.wait 7 8 7),(10713,.late 7 9)],0x10000000b1fc948c1000000096e7092a100000008ee574081000000094bc44bd100000008d2e1bf8100000007ae1c25010000000a743fa02100000009e66b8d8100000007816ad78100000007f3c969210000000765f5568100000006412fbc010000000460db2c0100000003c0b985010000000364ebd90100000002e6ebfd010000000280869c0100000001e064f50100000001e064f5010000000140434e01000000014032e901000000000000000,0xa800000000008c00000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,127],⟨[0,1,2,3,5,7],[11]⟩⟩,[(41806,.vote 3 4),(2906,.vote 4 5),(31688,.vote 6 7),(7762,.vote 7 8),(5119,.wait 7 8 7),(10719,.late 11 9)],0x10000000947a3ee810000000822b471a10000000842c14771000000076276ecc100000006e24b54810000000a235be1b1000000094311870100000007827cd1a100000007a289a77100000006c23f4cc1000000064213b4810000000461791a4100000003c1417a4100000003743a4e010000000280de80010000000280de800100000001e0a6e00100000001e0a6e00100000001406f4001000000014062fa41000000000000000,0x800000000000800000002000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,127],⟨[0,1,2,3,5,7,11],[]⟩⟩,[(2367,.height 7),(2367,.height 8),(54331,.vote 1 2),(5276,.vote 3 4),(6352,.vote 5 6),(22957,.vote 6 7),(6350,.vote 7 8)],0x1000000043b86d00100000004c2f7aa01000000043b86d00100000003b415f60100000004c2f7aa01000000043b86d001000000032ca51c0100000003b415f601000000032ca51c0100000002a534420100000001da0afb010000000196528e010000000196528e0100000001529a2101000000010ee1b40100000000cb29470100000000cb294701000000008770da01000000008770da01000000000000000,0x1a6000698008002,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,143],⟨[0,1,2],[]⟩⟩,[(61,.height 5),(33932,.height 8),(15201,.vote 6 7),(16935,.gap 5 7),(16935,.nested 6 7),(16935,.successor 7)],0x10000001c026e7e4100000019f2ec61010000001835e253410000001d1a63ce010000001bab7c31410000001742c11d41000000155c775e41000000160f7beba10000001259d40b0100000010d87b0e61000000127ea824c10000000fa9a8c7410000000dc35f08410000000e3ab9d7810000000ca9d5ab0100000005b2dd3d01000000178c5e5441000000127e922bc10000000e5f8df1410000000aa9d3c121000000097f5e6b8100000003cc937e010000000e5f77f8410000000aa9c171a10000000718edaac100000004bb491c8100000003cc84d801000000000000000,0x400000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,159],⟨[0,1,2],[]⟩⟩,[(271,.height 5),(33310,.height 8),(23034,.vote 6 7),(16519,.gap 5 7),(13433,.nested 6 7),(13433,.successor 7)],0x10000001b8dea9cc1000000195d806d0100000017cd2805c10000001bddfad40100000019fd9f06c100000016dcf934c100000014fc943fc100000014fc93556100000011dbfb3f01000000104ba76ba1000000113bdca5410000000f5b7406c10000000d7b0f11c10000000d7b10e6810000000cf843cb0100000005f97969010000001778c3a31100000011ec5bc0410000000e57cdfea10000000a3eb7b5e10000000a3ea0d28100000004715efe010000000961eb0d6100000003c0cd938100000003c0bb4401000000000000000,0x400000000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,175],⟨[0,1,2],[]⟩⟩,[(38975,.height 8),(27618,.vote 6 7),(22271,.nested 6 7),(11136,.successor 7)],0x10000002555e8574100000024b69bb38100000020ab2c9861000000219a1f8e010000001f1cf00c410000001fbc39a2c10000001b612435c100000018e3f4b401000000219a1d1d010000001d8eae01e10000001c007175c10000001c9fbb0c410000001844a59f4100000015c7761d810000000c71fe038100000009557f6d010000001af6cc16c100000014bdd8adc100000014bdd775410000000f8e620d21000000095570c7010000000638f5da0100000009556b48c10000000638f23081000000000000000,0x40000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,191],⟨[0,1,2],[]⟩⟩,[(38595,.height 8),(28323,.vote 6 7),(22054,.nested 6 7),(11027,.successor 7)],0x100000024f8adc381000000245aefaf0100000020599880410000002146359f010000001ecf39a3810000001f6cfb61810000001b1cc5288100000018a5c92d010000002146359f010000001d44de70410000001bba7f93810000001c5841518100000018080b188100000015910f1d010000000c52e84001000000093e2e30010000001b1cbc5e81000000148a22c3810000001591099ec10000000f67992841000000093e2e3001000000062974200100000006296ccd01000000000000000,0x40000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,15,223],⟨[0,1,2],[]⟩⟩,[(24185,.height 8),(32312,.vote 6 7),(4334,.wait 1 2 1),(4740,.successor 3),(13815,.wait 5 6 5),(14844,.nested 6 7),(5770,.successor 7)],0x100000015107e9da100000014a25f810100000012f202fbc10000001141cfac410000001141ce8d6100000012f20ed3410000001141b260410000000eb950b5510000000de11790410000000c30c2cb810000000a8080d6010000000c30c6e2810000000a8072300100000008d02c91010000000bc0380f61000000056f840701000000118a5a61310000000dd936c36100000009d2445801000000073bcc0f01000000095df497d1000000041db6fa010000000360a64c41000000000000000,0x800000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,15,255],⟨[0,1,2],[]⟩⟩,[(30597,.height 8),(69403,.vote 6 7)],0x10000001ec67c17010000001ec67c17010000001b5b18f8010000001b5b18f80100000017efb5d9010000001b5b18f80100000017efb5d901000000148452ba010000001b5b18f80100000017efb5d901000000148452ba0100000017efb5d901000000148452ba010000001118ef9b010000000dad8c7c010000000a42295d010000001118ef9b010000000dad8c7c010000000dad8c7c010000000a42295d010000000a42295d0100000006d6c63e01000000000000000,0x400000000000000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,21],⟨[0,1,2],[]⟩⟩,[(4157,.height 7),(53856,.vote 0 1),(30590,.vote 3 4),(941,.vote 5 6),(9874,.vote 6 7),(218,.both 5 6),(362,.nested 6 7)],0x100000004088cab21000000040527cf0100000003911cb171000000032465406100000002adebd481000000032d147d2100000002b3198381000000023993e50100000003805f9aa1000000030fad81a1000000022e494fa100000002a6bfef21000000023376fea100000001c0a3694100000000f3eef68100000000d926d20100000000361a9a61000000002f6512e1000000002a0f9cc1000000001b4b7921000000001495f1a1000000000e55c541000000000d641241000000000000000,0x238003479c2c261070883000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,23],⟨[0,1,2],[]⟩⟩,[(4108,.height 7),(58375,.vote 0 1),(29547,.vote 3 4),(5728,.vote 6 7),(208,.both 5 6),(1384,.nested 6 7),(649,.slope 5 6)],0x1000000036f4002010000000370ffe60100000002fb0809010000000284303a01000000020f184f01000000028ef65a010000000222e4ab0100000001a376990100000002d446b501000000027743ac0100000001bd3d9a01000000022426d10100000001d109f601000000016a90b80100000000ffb1a801000000009bde5801000000006b4f27010000000039d04101000000004b5e1a010000000032d408010000000031e9a801000000000000000,0xf070186c50786c470600038000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,3],⟨[0,1,2],[]⟩⟩,[(16701,.height 8),(29674,.vote 3 4),(9340,.vote 6 7),(16280,.vote 7 8),(3367,.both 3 4),(5199,.both 5 6),(8318,.nested 6 7),(11120,.nested 7 8)],0x1000000106efd71310000000fa9675da10000000e6ba9edd10000000d2a7f13e10000000b6f7bf3c10000000ed0cd89610000000d3106f5c10000000a9a9400310000000c62f147d10000000b696771d1000000081bdc3b110000000aeff8bb61000000099d2ecf11000000077c2d6761000000063cd1467100000003be197001000000059d0ac1a1000000031e577c31000000031e60a3f1000000013f58ee010000000992945431000000082eed47d10000000758364cf1000000063cdfa3d10000000833a33dc1000000063cdcbf3100000005cc5742d100000003be24fa11000000053f778e1100000003be229d61000000031e72f371000000013f679401000000031e59cd31000000013f537561000000013f5ac861000000000000000,0x1400000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,5],⟨[0,1,2],[]⟩⟩,[(6043,.height 5),(14746,.height 8),(37844,.vote 3 4),(9440,.vote 6 7),(13170,.vote 7 8),(5218,.both 3 4),(4835,.nested 6 7),(8703,.nested 7 8)],0x100000011dee59bc10000001267b92fc1000000101616fff10000000dd623f1c10000000c61df35a100000012000f24d10000000f1a8cd1a10000000b7b5183e10000000ea00bbe010000000cbbe924c100000008c7bfebc10000000d8b5a61610000000b1ce703c1000000081ad4018100000006c0f845a1000000040d648281000000061416c3c100000003608300a100000003607545010000000159c882010000000af9ea64c100000009552c75f100000006c125ce810000000bec08dbd100000009b36ac9a100000006c113bce100000007df21340100000006a7e2dbc1000000040d8224c100000008243859610000000662a93cc1000000040d7a7b8100000003608300a10000000159d37e8100000003608300a10000000159d37e810000000159c88201000000000000000,0xa000000010000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,7],⟨[0,1,2],[]⟩⟩,[(962,.height 5),(14870,.height 8),(36889,.vote 3 4),(8962,.vote 6 7),(14333,.vote 7 8),(3355,.both 3 4),(3898,.both 5 6),(7007,.nested 6 7),(9723,.nested 7 8)],0x10000000e9f98e4210000000e9541aca10000000d5fa0a3b10000000b9bd89a410000000a8bac2d910000000de31c5f810000000c4b9d079100000009c75031810000000b89d7e5810000000a9579e9c1000000077a582d810000000a4797d55100000008fa4b318100000006e7116dc100000005c083dc71000000037386dc81000000052d4a6c8100000002e04d66f100000002e03fab510000000126838201000000079f0f19b100000005c090a72100000007b18eff9100000005c083ea8100000005682a20c100000003738be68100000004f37eea81000000037386e7c100000002e03b177100000001267fd88100000002e0444d4100000001268736c100000001267c3a41000000000000000,0xa00000005000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,11],⟨[0,1,2],[]⟩⟩,[(9356,.height 8),(39165,.vote 3 4),(404,.vote 5 6),(16577,.vote 6 7),(22085,.vote 7 8),(2619,.both 5 6),(4191,.nested 6 7),(5602,.nested 7 8)],0x100000009718fd071000000092e132901000000084bc97c41000000083d2ddda1000000070ef0cb110000000791a2e1c100000006b17277910000000625964fd1000000076ea8a9b100000006ade966b1000000052c6ae0b1000000059d0700b100000004dc47bdb1000000046715e26100000003ab33ba11000000024e7c8d0100000003363c666100000001d5a7907100000001d599d4d100000000d6ce3c0100000004768dcfa100000003b3b7db110000000335c47dd1000000023c990eb100000001e2ab2e61000000019230241100000000a0e0150100000001a394495100000000a0eb046100000000a0e007e1000000000000000,0x5c8000000b20001790004001002000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,31,15],⟨[0,1,2],[]⟩⟩,[(8934,.height 8),(45293,.vote 3 4),(338,.vote 5 6),(14388,.vote 6 7),(18438,.vote 7 8),(2661,.both 5 6),(4258,.nested 6 7),(5691,.nested 7 8)],0x100000008d6c1f411000000089fc2c5c100000007ca35951100000007783de62100000006a6f05b71000000071be5b6810000000647f5c83100000005c92d865100000006e989b5d1000000063610e2d100000004cf1f3cd100000005312eff51000000047db62c510000000416ff022100000003687e284100000002168a0a81000000030f4324e100000001b44fdd6100000001b446b5a100000000b990e20100000003c0acd371000000033fb26f510000000245a425d100000001ea4c5c21000000019893f34100000000a368468100000001a72dbf1100000000a37bcf2100000000a3747c21000000000000000,0x600000019000017210059000b5400100000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,21],⟨[0,1,2],[]⟩⟩,[(5832,.height 5),(14230,.height 8),(51629,.vote 3 4),(5926,.vote 6 7),(4376,.vote 7 8),(4944,.both 3 4),(4666,.nested 6 7),(8398,.nested 7 8)],0x10000001019ce5301000000100fccb9010000000e0f6818810000000cd26d68010000000b2c4b5f010000001113cbe3810000000e4167f7610000000ac523a3010000000ca56633010000000b0e46910100000007b67149010000000cba9db1810000000a645f6e010000000782dd6b01000000068483484100000003e919bd0100000005ddbc948100000003424f5fc10000000342463801000000014db5b0010000000b77c355a10000000955e53401000000068483484100000007d32453810000000623c0e80100000003e919bd0100000003423d1041000000014dae5d0100000003424f5fc1000000014dbd0301000000014db5b001000000000000000,0x8020c1110000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,23],⟨[0,1,2],[]⟩⟩,[(5476,.height 5),(13361,.height 8),(56006,.vote 3 4),(5997,.vote 6 7),(4910,.vote 7 8),(1983,.both 3 4),(4381,.nested 6 7),(7885,.nested 7 8)],0x10000000fefa648810000000fafce4aa10000000dda72f5210000000d1d37a2e10000000b3f30c3110000000e95f8fa210000000cbd63a0810000000a2f5d5a010000000c68e31a610000000aeaa0376100000007dd6c68a10000000aab954831000000093127d82100000007200612c1000000061ea47c6100000003abf98b8100000005820c4a41000000030f5dafe1000000030f591c01000000013956d80100000008055f75f1000000061e9b54a100000005206891e100000003abf23881000000030f4b606100000001394bdb81000000030f5dafe100000001395a8181000000013956d801000000000000000,0x20c1110000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,31],⟨[0,1,2],[]⟩⟩,[(11440,.height 8),(49779,.vote 3 4),(13254,.vote 6 7),(8651,.vote 7 8),(3561,.both 5 6),(5698,.nested 6 7),(7617,.nested 7 8)],0x10000000aa07d07d10000000a690c53010000000950f1895100000009249f6d2100000007e4cf5b7100000008f4e8bf3100000007e4cf5b71000000074370da11000000083f853211000000075e19ad11000000059b42a311000000067cae2811000000059b42a3110000000520909aa10000000445c494a1000000029046978100000003d863ab610000000222e6b7810000000222dd8fc100000000dac0fa010000000445cd6f1100000002904daca10000000222e223a100000000dac4a3810000000222e1d65100000000dac465a100000000dabd12a1000000000000000,0x200040035106006a00800000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,37],⟨[0,1,2],[]⟩⟩,[(4240,.height 7),(7689,.height 8),(47517,.vote 3 4),(19011,.vote 6 7),(19658,.vote 7 8),(1885,.nested 6 7)],0x10000000cdfe7d4c10000000cdfe7d4c10000000b8a9d39c10000000a35529ec100000008e00803c10000000a35529ec100000008e00803c1000000079838f2810000000c03ebe9c10000000aaea14ec100000008040c18c1000000095956b3c100000008040c18c100000006bc3d078100000004d2aca90100000003f6b0be0100000003e50434c100000002c59e99010000000293f3c10100000001b7f7d601000000036c14bbc100000002f2c60bc1000000020028abc10000000279775bc1000000020028abc100000001945585810000000086c112010000000086d36181000000000000000,0x2c8000000005480000dc98000a90035260008020300000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,31,39],⟨[0,1,2],[]⟩⟩,[(3457,.height 7),(6972,.height 8),(42433,.vote 3 4),(4204,.vote 5 6),(20568,.vote 6 7),(20829,.vote 7 8),(1536,.nested 6 7)],0x10000000bbf6be7010000000bbf6be7010000000a950ba00100000009d7f5dd0100000008ad95960100000009bca33c0100000008ad95960100000007c4d711010000000a950ba001000000096aab59010000000715eacb0100000008404b12010000000715eacb0100000005f6870401000000045345ea01000000038bcd7601000000036911dc01000000026aaae8010000000256695c01000000018ef0e80100000002676f450100000001a19f9f0100000001a19f9f010000000149b44c01000000006deba601000000006ddd0001000000000000000,0xa400000000b200000b4c000b20016cc00020120300000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,47],⟨[0,1,2],[]⟩⟩,[(799,.height 7),(1983,.height 8),(50722,.vote 0 1),(26117,.vote 3 4),(3332,.vote 4 5),(1975,.vote 5 6),(7315,.vote 6 7),(7402,.vote 7 8),(355,.nested 6 7)],0x100000003beb16a4100000003beb16a41000000036f197041000000031f81764100000002cfe97c4100000002b552ff51000000027338d9010000000241268ca100000002dc717e41000000028cd9844100000001eda99041000000023d418a4100000001eda9904100000001a09b9c81000000013513890100000000fc579c0100000000e9ae634100000000a440570100000000aa33c701000000007177da010000000060861541000000004c340e81000000001967e8010000000019643e81000000000000000,0x1fe906400f00005e1c007c000033204001d98001200c9a604005d98002ecc00400000000003fe81c001f8001fe000001a0000000ff0000000000000fe800000000000000000000,15⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,53],⟨[0,1,2],[]⟩⟩,[(8996,.height 7),(6252,.height 8),(57184,.vote 3 4),(16412,.vote 6 7),(7157,.vote 7 8),(3998,.nested 6 7)],0x10000000ef26ea6810000000ef26ea6810000000d3e2ef6810000000b89ef468100000009d5af96810000000b89ef468100000009d5af9681000000083e0875010000000e3f8fa2810000000c8b4ff2810000000922d092810000000ad71042810000000922d09281000000078b297101000000049c57f80100000003e978f401000000043cccbd810000000324a07f4100000002189d0c010000000165be08010000000540182281000000043eb776810000000359ef5901000000011dfce401000000011df59101000000000000000,0x2805480152c0a902b3000300000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,55],⟨[0,1,2],[]⟩⟩,[(8140,.height 7),(6512,.height 8),(56032,.vote 3 4),(17066,.vote 6 7),(8633,.vote 7 8),(3618,.nested 6 7)],0x10000000e935c45810000000e935c45810000000cf029d1810000000b4cf75d8100000009a9c4e9810000000b4cf75d8100000009a9c4e98100000008207337010000000dd90cf5810000000c35da818100000008ef7599810000000a92a80d8100000008ef759981000000076623e70100000004a64ccc0100000003ebfd7c01000000042f4e268100000003153fbac1000000022eedf00100000001749ea00100000003d74a698100000003084807010000000102c03c010000000102c78f01000000000000000,0x4802a400a9601520566000c00000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,63],⟨[0,1,2],[]⟩⟩,[(3841,.height 7),(7954,.height 8),(50326,.vote 3 4),(20306,.vote 6 7),(15866,.vote 7 8),(1707,.nested 6 7)],0x10000000ce0e484410000000ce0e484410000000b8f6f5b410000000a3dfa324100000008ec8509410000000a3dfa324100000008ec85094100000007a7457c810000000bfd53ae410000000aabde85410000000808f43341000000095a695c410000000808f4334100000006c3b4a68100000004ebeff20100000004085f1c0100000003dbeec44100000002bb51e10100000002aab2820100000001c721ac01000000016e4fa281000000007a1bc401000000007a181a81000000000000000,0x9000b200000aa601640150c000010600000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,95],⟨[0,1,2],[]⟩⟩,[(338,.height 7),(2555,.height 8),(63212,.vote 0 1),(32061,.vote 3 4),(223,.vote 4 5),(1296,.vote 7 8),(315,.both 5 6)],0x100000002bf198ae100000002c1bfd6a1000000026e514cb100000002198f9ce100000001c77438d1000000021ae2c2c100000001c77438d10000000174af41d1000000026100cf4100000002173ef9410000000183bb4d4100000001cd7d23410000000183bb4d41000000013aa30a310000000136ea353100000001068ab18100000000faf88a9100000000ca9906e100000000b8e591c1000000009232c20100000000305cb8d10000000013572c0100000000135967e1000000000000000,0x1e02000070040300602020430000880000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,31,127],⟨[0,1,2],[]⟩⟩,[(399,.height 7),(2534,.height 8),(64423,.vote 0 1),(31460,.vote 3 4),(1186,.vote 7 8)],0x100000002eba5d0e100000002eba5d0e10000000297bbe1e10000000243d1f2e100000001efe803e1000000024517116100000001efe803e10000000199c51f81000000029da91b010000000249bf2c0100000001a1eb4e0100000001f5d53d0100000001a1eb4e01000000014e015f01000000014e015f010000000104ae9e810000000121fe480100000000d97eb60100000000d97eb6010000000090ff24010000000016d4ba01000000000000000,0x3000008003000c0000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,159],⟨[0,1,2],[]⟩⟩,[(21219,.height 8),(26528,.vote 3 4),(18303,.vote 6 7),(10134,.wait 5 6 5),(16975,.nested 6 7),(6841,.successor 7)],0x1000000124a27a84100000011b630dd010000000fda7afe610000001042a78b810000000dfec51fc10000000f3bea16c10000000dfec51fc10000000dfec0ccc10000000cc1a678410000000b84818141000000090a3793410000000a475c8a41000000090a379341000000090a35be8100000008bfe080c10000000415a58c010000000c40e1ae81000000071d3ce0a1000000071d3991210000000336b73c010000000631ac5bc1000000027a464481000000027a439e81000000000000000,0x2000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,191],⟨[0,1,2],[]⟩⟩,[(25528,.height 8),(36340,.vote 3 4),(8956,.vote 6 7),(7294,.both 3 4),(14588,.nested 6 7),(7294,.successor 7)],0x10000001839e09e210000001938933541000000165e368d4100000012667a2561000000106c22ebc1000000174a93416100000013aede53c1000000104d7d1601000000172ee56741000000145488bf410000000e62751dc10000001540e5736100000011a53085c10000000e43cf48010000000826b73801000000061d096a010000000d95f201010000000a30775581000000061d096a0100000004135b9c0100000004136a4201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,223],⟨[0,1,2],[]⟩⟩,[(6419,.height 5),(14127,.height 8),(52519,.vote 3 4),(19571,.vote 6 7),(3681,.wait 5 6 5),(3681,.nested 6 7)],0x10000001060f88a410000000fb0caf3610000000df08269710000000e722c61a10000000c3039df810000000d5b16a9810000000c3039df810000000a976a36910000000b0567a9c100000009da8adfc10000000784d14bc100000008afae15c10000000784d14bc10000000674489e810000000854c5fda100000003e9e6d1010000000987f0a26100000004f12ff08100000006dd8bd83100000003285a7a010000000255aeffc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,31,255],⟨[0,1,2],[]⟩⟩,[(21249,.height 8),(37499,.vote 3 4),(41252,.vote 6 7)],0x100000017bf633e0100000017bf633e01000000155f72eb0100000012ff829801000000109f92450100000012ff829801000000109f9245010000000e3fa1f201000000155f72eb0100000012ff8298010000000e3fa1f201000000109f9245010000000e3fa1f2010000000bdfb19f01000000097fc14c01000000071fd0f901000000097fc14c01000000071fd0f901000000071fd0f90100000004bfe0a601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,37],⟨[0,1,2],[]⟩⟩,[(493,.height 6),(14829,.height 7),(30197,.vote 3 4),(47313,.vote 4 5),(7168,.slope 6 7)],0x10000000b67e71e010000000b67e71e0100000009b189700100000007fb2bc2010000000644ce1401000000048e70660100000003b3418f0100000002d812b801000000048e7066010000000345aa238100000001fce3e10100000002d812b80100000001fce3e1010000000121b50a0100000002918c850100000001b65dae010000000523190a010000000447ea330100000002918c8501000000036cbb5c0100000002918c850100000001b65dae01000000000000000,0x1c001800000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,39],⟨[0,1,2],[]⟩⟩,[(14714,.height 7),(29778,.vote 3 4),(48150,.vote 4 5),(7357,.slope 6 7)],0x10000000ab04f9b010000000ab04f9b01000000090b570d0100000007665e7f0100000005c165f10100000004eee9aa010000000349f11c01000000027774d5010000000485ab868100000002e0b2f88100000001a4f88e010000000349f11c0100000001a4f88e0100000000d27c4701000000027774d50100000001a4f88e01000000041c6d6301000000027774d501000000027774d50100000001a4f88e01000000000000000,0x1c001800000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,47],⟨[0,1,2],[]⟩⟩,[(13274,.height 7),(30620,.vote 3 4),(50366,.vote 4 5),(5741,.slope 6 7)],0x100000009f16c6b0100000009f16c6b010000000875a6bd0100000006f9e10f01000000057e1b6101000000057e1b6101000000040255b301000000028690050100000004a6960a01000000032ad05c0100000001af0aae01000000040255b3010000000286900501000000010aca5701000000028690050100000001af0aae0100000001ecc10501000000014880ae01000000000000000,0x380030000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,53],⟨[0,1,2],[]⟩⟩,[(130,.height 6),(12908,.height 7),(37144,.vote 3 4),(43429,.vote 4 5),(6389,.slope 6 7)],0x1000000098b3a4f01000000098b3a4f01000000081635250100000006a12ffb01000000052c2ad10100000003b725a70100000002fca312010000000242207d0100000006a12ffb01000000052c2ad1010000000242207d010000000242207d0100000001879de80100000000cd1b5301000000022f87bf010000000175052a0100000002ea0a5401000000022f87bf010000000175052a01000000000000000,0x4002620500c0000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,55],⟨[0,1,2],[]⟩⟩,[(12598,.height 7),(37247,.vote 3 4),(43882,.vote 4 5),(6274,.slope 6 7)],0x10000000928f39e010000000928f39e0100000007c0851c010000000658169a0100000004efa81801000000043ab9bc0100000002d24b3a01000000021ecb14010000000658169a0100000004efa81801000000021ecb140100000002d24b3a010000000169dcb80100000000b65c9201000000021ecb14010000000169dcb801000000021a8072010000000167004c01000000000000000,0x10009c40a0180000000,7⟩,
  ⟨⟨[0,0,1,3,5,5,31,63],⟨[0,1,2],[]⟩⟩,[(41,.height 6),(10686,.height 7),(34606,.vote 3 4),(51253,.vote 4 5),(3414,.vote 6 7)],0x10000000abe9664010000000abe966401000000098baf7f010000000858c89a010000000725e1b5010000000725e1b50100000005f2fad00100000004c013eb010000000858c89a010000000725e1b50100000004c013eb0100000005f2fad00100000004c013eb01000000038d2d060100000003952fce0100000002637534010000000002589601000000000000000,0xa214002000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,95],⟨[0,1,2],[]⟩⟩,[(2661,.height 7),(45724,.vote 0 1),(24699,.vote 3 4),(14770,.vote 4 5),(12146,.vote 5 6)],0x100000002f951760100000002f951760100000002ad2fb70100000002610df8010000000214ec39010000000214ec390100000001c8ca7a01000000017ca8bb010000000214ec390100000001c8ca7a01000000013086fc01000000017ca8bb01000000013086fc0100000000e4653d010000000098437e010000000098437e010000000000000001000000000000000,0x2441a88420000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,127],⟨[0,1,2],[]⟩⟩,[(6526,.height 7),(29037,.vote 0 1),(32732,.vote 3 4),(31705,.vote 4 5)],0x1000000069064aa01000000069064aa0100000005d5aed001000000051af8f6010000000460431c010000000460431c0100000003a58d420100000002ead76801000000051af8f6010000000460431c0100000002ead7680100000003a58d420100000002ead768010000000230218e010000000230218e0100000001756bb401000000000000000,0x20800300000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,37],⟨[0,1,2],[]⟩⟩,[(33278,.height 6),(17682,.vote 3 5),(1751,.successor 2),(17515,.gap 3 5),(14012,.nested 4 5),(15763,.successor 5)],0x100000014aee79b010000001a2a046201000000150ace37810000000cda877d010000000ca8761b01000000119dd49a010000000db3a48b0100000005df446d010000001588309b01000000119df9390100000009c98a75010000000d0cb89c0100000009c98a750100000003ea3762010000000d0cb89c0100000009c98a750100000003ea37620100000005df53130100000003ea376201000000000000000,0x820,4⟩,
  ⟨⟨[0,0,1,3,5,5,39],⟨[0,1,2],[]⟩⟩,[(32753,.height 6),(18981,.vote 3 5),(1724,.successor 2),(17238,.gap 3 5),(13791,.nested 4 5),(15514,.successor 5)],0x1000000145b7dd88100000019c04a57c100000014b5c962a10000000ca6b3aa810000000c75578ec10000001156ad45010000000d7c4f810100000005c793f90100000016a3184fc10000001156cc65c100000009a20a75210000000d7c61d08100000009a1fcb98100000003da6c6a0100000009a1f825a100000003da68c08100000003da5dc401000000000000000,0x2040,4⟩,
  ⟨⟨[0,0,1,3,5,5,47],⟨[0,1,2],[]⟩⟩,[(26435,.height 6),(18012,.vote 3 4),(32894,.vote 4 5),(15106,.nested 4 5),(7553,.successor 5)],0x10000001591621f010000001907f9e50100000014f4e208c10000001075ba99810000000ec58e9d010000000a8d177e010000000870df98010000000654a7b201000000146dd7b8c10000001014d378810000000a8d20a5c10000000870df98010000000654a7b20100000004386fcc010000000438771f01000000000000000,0x8400,4⟩,
  ⟨⟨[0,0,1,3,5,5,53],⟨[0,1,2],[]⟩⟩,[(28799,.height 6),(6249,.vote 3 4),(24884,.vote 4 5),(6261,.successor 2),(17530,.gap 3 5),(5008,.nested 4 5),(11269,.successor 5)],0x10000001397583901000000158cc47b0100000011a1b8b2010000000bc132010100000009cba1200100000010faa824010000000d0f95080100000005e09caa010000001497385f8100000010170d8a010000000746cfe2010000000d0f95080100000009cbafc60100000003eb131c0100000005e09caa0100000003eb131c01000000000000000,0x2040,5⟩,
  ⟨⟨[0,0,1,3,5,5,55],⟨[0,1,2],[]⟩⟩,[(28706,.height 6),(6396,.vote 3 4),(24958,.vote 4 5),(6240,.successor 2),(17473,.gap 3 5),(4992,.nested 4 5),(11233,.successor 5)],0x1000000138726b701000000157b2c16010000001193549d010000000bb7866b0100000009c3a5ab01000000112f41f6010000000d04c6eb0100000005dbc6df0100000014da3be401000000101341dc010000000740c679010000000dab58850100000009c3885f0100000003e7d0260100000003e7d02601000000000000000,0x4080,5⟩,
  ⟨⟨[0,0,1,3,5,5,63],⟨[0,1,2],[]⟩⟩,[(22341,.height 6),(18480,.vote 3 4),(18756,.vote 3 5),(40423,.vote 4 5)],0x1000000138afc290100000013f972f801000000117a4499010000000efb163a010000000c7be7db010000000efb163a010000000c7be7db01000000077d8b1d010000000efb163a010000000c7be7db01000000077d8b1d0100000009fcb97c01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,7,3],⟨[0,1,2],[]⟩⟩,[(5445,.height 6),(55024,.vote 0 1),(14500,.vote 3 4),(9071,.vote 4 5),(8066,.vote 5 6),(1547,.both 3 4),(2882,.both 4 5),(3465,.nested 5 6)],0x10000000459927f910000000482630ca100000003ff63486100000002e9eef43100000002710046a1000000025c5312710000000208d566c10000000141a3fec100000001f1f1c5210000000104641f610000000104674a5100000000714be801000000025bbceb91000000023a33a861000000015d654831000000011d1c8ea100000000ed97a2c1000000005f0c2ec1000000011d0f1c21000000005f043121000000005f06b9e1000000000000000,0x30064026019100800,7⟩,
  ⟨⟨[0,0,1,3,5,7,5,3],⟨[0,1,2],[]⟩⟩,[(10781,.height 7),(14088,.vote 3 4),(16121,.vote 4 5),(21503,.vote 5 6),(15058,.vote 6 7),(2741,.both 3 4),(5107,.both 4 5),(6140,.nested 5 6),(8461,.both 6 7)],0x100000009caa0a9f10000000b3e06dee100000009dda9cae100000007329f1cb10000000693c122a100000006a3507e01000000059725548100000003f236f8810000000542f2f3610000000349d196710000000349cae9e100000001f910a36100000006a37edd910000000597541c210000000349f5835100000003ada91c2100000002f5b0453100000001a4f21c010000000349db311100000001a4e8492100000001a4e19c9100000000a855ff21000000062cc7aec10000000693fbcf41000000043d1c20a100000003f26926210000000349f8579100000001f934fb210000000349ed809100000001a4fa98a100000001a4f3ec1100000000a864a52100000003f2693ac100000001f93b36c100000001a4fcbac100000000a86bb0e100000001f926282100000000a863d50100000000a85e7e21000000000000000,0x3940ea0180071c808200000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,5,5],⟨[0,1,2],[]⟩⟩,[(13538,.height 7),(13994,.vote 3 4),(15565,.vote 4 5),(16541,.vote 5 6),(12177,.vote 6 7),(3635,.both 3 4),(6773,.both 4 5),(8142,.nested 5 6),(9635,.nested 6 7)],0x10000000c470197510000000f17fee9010000000d1584fa41000000093111627100000008b9055ac100000008fcd75f01000000076a07c6c1000000053bce762100000006fa8049f1000000045c912661000000045c8237b1000000029dec3e8100000008d071bff1000000076a1e8d81000000045c8ef89100000004eea6354100000003ecdc9c01000000022e479861000000045c98aa91000000022e53e8c1000000022e44fa1100000000df54da010000000a4bac3a0100000008b8dcb841000000053bb1f2c1000000057f83f701000000045c5ecbc1000000029dcfe821000000045c81c731000000022e3d0561000000022e2e16b100000000df428a81000000065f00cac1000000053bd28e41000000029dea534100000002e1bc5781000000022e38718100000000df4ad321000000029df214e100000000df54ad0100000000df48bae1000000000000000,0x3068101802000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,3,5,7,5,7],⟨[0,1,2],[]⟩⟩,[(10381,.height 7),(14161,.vote 3 4),(16839,.vote 4 5),(23137,.vote 5 6),(15529,.vote 6 7),(2437,.both 3 4),(4540,.both 4 5),(5457,.nested 5 6),(7520,.both 6 7)],0x1000000096ff2ba710000000af955682100000009a94ca0610000000713b17a51000000068f4a61a1000000069d33ee51000000059801e961000000040afa3301000000052afe9a91000000035e865381000000035e8c00a1000000021c578a01000000063660e2f100000005312e3631000000032555f20100000003a058aea100000002e5fcc4b100000001af340fc100000003257b76b100000001af43fb8100000001af49a8a100000000c355aa0100000005d8a04e610000000381f3b9a100000002ec56166100000001c0f9350100000002ec67a5b10000000176302a81000000017635d7a10000000095ac36010000000381ef766100000001c0ef17a10000000176278f610000000095a0c90100000001c10d1b610000000095ad85a10000000095b21021000000000000000,0x3940ea003900e39021000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,5,11],⟨[0,1,2],[]⟩⟩,[(7713,.height 7),(19116,.vote 3 4),(18563,.vote 4 5),(27435,.vote 5 6),(18555,.vote 6 7),(1693,.both 4 5),(2709,.nested 5 6),(4216,.both 6 7)],0x10000000852bd678100000008d033de6100000007d74a3e21000000069966018100000005d7396b6100000004c21085d100000003fd26312100000003c56d65a100000003d10f067100000003248631a1000000026513f581000000021b9ff7010000000469f6c44100000003a508568100000002964dd9b100000002a79e38210000000216af15f100000001924ccc0100000002390074510000000192483821000000013503fa8100000000d9d4c90100000002c5287901000000026fe647610000000137ef0aa10000000103f23b210000000067f66501000000013803186100000000680240a10000000067fe9721000000000000000,0x4001894070000730039c000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,5,15],⟨[0,1,2],[]⟩⟩,[(7873,.height 7),(19145,.vote 3 4),(19031,.vote 4 5),(27247,.vote 5 6),(18013,.vote 6 7),(1707,.both 4 5),(2732,.nested 5 6),(4252,.both 6 7)],0x10000000870b48ac100000009011cc821000000080361c96100000006ae3564c100000005f990142100000004e20e22710000000418c082a100000003dddc696100000003e6c723d10000000338d5c8f10000000277c98b41000000022b037c81000000047e5ce40100000003b50fb00100000002a2b1d76100000002ba058ae1000000022525b5d1000000019c7cad310000000245ded271000000019c6a5db1000000013fbbf7c100000000e113f3810000000275404621000000013aa08ee1000000010623e8310000000068db9581000000013aad85a10000000068e963e10000000068dabde1000000000000000,0x40194032000e401c72004100000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,5,21],⟨[0,1,2],[]⟩⟩,[(4712,.height 6),(4877,.height 7),(17971,.vote 3 4),(25133,.vote 4 5),(28707,.vote 5 6),(14068,.vote 6 7),(2438,.both 3 4),(2094,.nested 5 6)],0x100000009af64b3210000000a406f67c1000000091f1d3e41000000078073ef6100000006c7f71fc1000000081f97c71100000006bda59e71000000050692cb010000000378848d91000000024cf6b28100000004301c523100000002c3ee7801000000052f8c3b41000000045920dfc10000000297c85d41000000043a44d6110000000363e4c12100000002180c64c1000000024ceae041000000012158a6c1000000021806c5b10000000117106e0100000003c3560f1100000002ecec1d7100000001c16181010000000176733f310000000095cd9c010000000201ed3b1100000001766a17710000000095c649010000000095c1c9c1000000000000000,0x1280c00d26108d330a064800c0000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,5,23],⟨[0,1,2],[]⟩⟩,[(3357,.height 6),(5756,.height 7),(17747,.vote 3 4),(24740,.vote 4 5),(28773,.vote 5 6),(14201,.vote 6 7),(2338,.both 3 4),(2008,.nested 5 6),(1081,.both 6 7)],0x1000000094d4d2a5100000009e17bce7100000008cc1f8221000000073a04b911000000068dbc730100000007d74560310000000686359ad100000004def6ab210000000355ed4bc10000000236bb7d71000000040f2359e100000002afb233e100000004fb003b11000000042d6fb811000000027ea43b910000000450333de10000000346ef41d10000000207981dc10000000236c1321100000001179549910000000207953dd100000001100d50a100000002ce0700a100000001aeceb9410000000167021051000000008f9792a100000001670c1211000000008f9f9401000000008f9d4741000000000000000,0x1280c00d26108d1984818900180000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,3,5,5,15,15,31,0,0,0,0] [0,0,1,3,5,7,5,23,0,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.all validated4)) (Vetted.join (Vetted.all validated5) (Vetted.join (Vetted.all validated6) (Vetted.all validated7)))) (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.all validated11) (Vetted.join (Vetted.all validated12) (Vetted.all validated13))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated14) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))) (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19)))) (Vetted.join (Vetted.join (Vetted.all validated20) (Vetted.join (Vetted.all validated21) (Vetted.all validated22))) (Vetted.join (Vetted.all validated23) (Vetted.join (Vetted.all validated24) (Vetted.all validated25)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.join (Vetted.all validated27) (Vetted.all validated28))) (Vetted.join (Vetted.all validated29) (Vetted.join (Vetted.all validated30) (Vetted.all validated31)))) (Vetted.join (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34))) (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.join (Vetted.all validated39) (Vetted.all validated40))) (Vetted.join (Vetted.all validated41) (Vetted.join (Vetted.all validated42) (Vetted.all validated43)))) (Vetted.join (Vetted.join (Vetted.all validated44) (Vetted.join (Vetted.all validated45) (Vetted.all validated46))) (Vetted.join (Vetted.all validated47) (Vetted.join (Vetted.all validated48) (Vetted.all validated49)))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,5,15,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,37],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,53],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,55],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,15,127],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,3,5,5,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,23],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,5,5,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,5,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,37],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,53],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,55],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,31,127],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,3,5,5,37],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,53],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,55],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,5,63],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,5,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,7,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,5],false⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,3,5,5,15,15,31,0,0,0,0] [0,0,1,3,5,7,5,23,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,15],⟨[0],[1]⟩⟩,[(13541,.vote 3 4),(23521,.vote 4 5),(17867,.vote 5 6),(9431,.vote 6 7),(3770,.nested 4 5),(7902,.both 5 6),(9627,.nested 6 7),(14340,.late 1 8)],0x100000010469b28410000000f5108b3210000000e933024a10000000ed7ead2210000000dd003f1f10000000ba1e291c10000000a88abae4100000006c1fa91610000000609c93f61000000065204454100000007f3b64fe100000006b4b19c61000000054454fad10000000443ecd0a1000000038bbb7ea10000000329039f41000000054455d72100000002a22f7f7100000002a22a0f41000000010dae16010000000651f356410000000328fa034100000002a221c3d1000000010da773410000000328fcfc81000000010dab1cc1000000010da6c301000000000000000,0x3440040000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,21],⟨[0],[1]⟩⟩,[(31305,.vote 3 4),(25613,.vote 4 5),(19275,.vote 5 6),(3944,.vote 6 7),(22,.both 1 2),(323,.both 3 4),(150,.successor 4),(4718,.both 5 6),(9436,.late 1 7),(5214,.late 1 8)],0x10000001039ad48c10000000f570b09810000000e9672b2910000000ee82ee9010000000d357aade10000000b4ff9e7f100000009d00e9961000000081d4a1da1000000078c675f0100000006cab818410000000639e8f23100000005181c387100000003f64dec8100000005a8e68f9100000004871f424100000003655662c1000000048735e7c100000002d4775f7100000001b2b060e10000000121c3b0010000000487373c1100000003f65395e100000003656d084100000002439b7f9100000001b2b60a410000000121cf02c10000000121cf02c1000000000000000,0x100000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,23],⟨[0],[1]⟩⟩,[(28459,.vote 3 4),(29610,.vote 4 5),(16633,.vote 5 6),(6551,.vote 6 7),(305,.both 3 4),(141,.successor 4),(4458,.both 5 6),(8915,.late 1 7),(4927,.late 1 8)],0x10000000fb0fea0a10000000edc398be10000000e259cfb710000000e6f45ad810000000cd5d740610000000b0c48edd100000009a069a2e1000000088c01ee31000000077cc2dca1000000066af86cc100000005e0a846d100000004d02517d100000003be5b53810000000557d429f100000004474cb6c100000003357eae41000000044758d04100000002ac9e6251000000019ac099a10000000111db6c0100000003be42e2a100000003356628c1000000019aa828c10000000111c7d6410000000111d67c41000000000000000,0x480000400000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,31],⟨[0],[1]⟩⟩,[(25060,.vote 3 4),(33142,.vote 4 5),(20568,.vote 5 6),(8569,.vote 6 7),(3108,.both 5 6),(6216,.late 1 7),(3336,.late 1 8)],0x10000000aee2e42010000000a5b5a940100000009dce5520100000009fd92f84100000008e5c0e70100000007ba53720100000006b61cc48100000005d68583c1000000051e283fc10000000479665f81000000040652f941000000034df5b541000000029c21928100000003a6e1614100000002ee841d41000000023caffa8100000002fb9cca4100000001dd3ffd21000000011e54c80100000000bee33001000000023cbccf8100000000bee99a8100000000bee99a81000000000000000,0x2000004010000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,37],⟨[0],[1]⟩⟩,[(25598,.vote 4 5),(16534,.nested 4 5),(8267,.successor 5),(20667,.late 1 7),(28934,.late 1 8)],0x1000000291cf1fc81000000260ae15721000000237a379b8100000024f4a163010000001f90f93f810000001d9083ac4100000019683312c10000001718e04a0100000014047e1e010000000f65eadc010000001bb77cb3c100000019683312c100000014c9a1a581000000127a4d08010000000f65eadc010000000b8c702501000000102b0aba0100000006eddce3010000000b8c794cc1000000049e934201000000127a545b010000000f65f5d8810000000b8c794cc1000000093d26840100000006eddce301000000049e934201000000049e9a9501000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,39],⟨[0],[1]⟩⟩,[(25122,.vote 4 5),(16640,.nested 4 5),(8320,.successor 5),(20800,.late 1 7),(29119,.late 1 8)],0x100000029954a7fa1000000264944e46100000023b465680100000025c60758010000001fc4bbfb010000001dc0fcbb010000001991d94e0100000018cb81c051000000142558c3010000000f7f2e25010000001fc4d465010000001991f2f08100000014ebbfc70100000014255b34010000000f7f3307010000000b9f647081000000104581a10100000006f93147010000000b9f64708100000004a620da010000000f7f4900010000000b9f76c00100000006f947400100000004a62f800100000004a62f8001000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,47],⟨[0],[1]⟩⟩,[(24789,.vote 4 5),(16713,.nested 4 5),(8357,.successor 5),(20892,.late 1 7),(29249,.late 1 8)],0x100000029c4c12c910000002674f932e100000023dd2951c100000025f127b0210000001fe903b3410000001de2f8fca100000019af103f610000001959adc541000000148c0f32010000000f90e64701000000219f2727010000001b6f315121000000150375b94100000015038634010000001058130c010000000bac9fe4010000001058255b8100000007013b62010000000bac92286100000004ab7328010000000bac92286100000004ab73280100000004ab682b81000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,53],⟨[0],[1]⟩⟩,[(62301,.vote 4 5),(14207,.late 1 7),(20397,.late 1 8),(3095,.slope 6 7)],0x10000001c5c3548010000001a274c4581000000185d2dc60100000018a76e518100000014a026c001000000144da62501000000106f9ee101000000119b660b010000000fac6269010000000c50837501000000119b660b010000000fac6269010000000c508375010000000dbd5ec7010000000bbceeb20100000008cdb3058100000009ab122a0100000005cd0ae60100000005cd0ae60100000003de07440100000007bc0e880100000005cd0ae60100000003de074401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,55],⟨[0],[1]⟩⟩,[(61743,.vote 4 5),(14206,.late 1 7),(20770,.late 1 8),(3282,.slope 6 7)],0x10000001caa41c0010000001a6f46140100000018a03ad00100000018eb47b40100000014d8ea00010000001485865801000000109cda780100000013aa32e2010000000fc18702010000000c6b12c60100000013aa32e2010000000fc18702010000000c6b12c6010000000fb73f2c010000000bce934c0100000008daee790100000009c5adb00100000005dd01d00100000005dd01d00100000003e8abe00100000005dd01d00100000003e8abe001000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,3,5,5,15,63],⟨[0],[1]⟩⟩,[(59798,.vote 4 5),(14204,.late 1 7),(22067,.late 1 8),(3932,.slope 6 7)],0x10000001db9e935010000001b69c93a61000000198999000100000019d76dce01000000159e77bb010000001547fd0f01000000113a445201000000151047c22100000010f4fa87010000000cc791f901000000151047c22100000010f4fa87010000000cc791f90100000011248240810000000d16c98381000000090910c6810000000a223b890100000006148a1f0100000006148a1f01000000040db16a01000000040dc01001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,15,79],⟨[0],[1]⟩⟩,[(4538,.vote 4 5),(11180,.vote 4 6),(13243,.nested 4 5),(27242,.wait 5 6 5),(43796,.late 1 8)],0x100000020185102810000002082838d010000001e3eb3e4810000001bdb21c1810000001a0184a3810000001c6516c6810000001827e7858100000013b1f0cf8100000011d853b1810000000ffeb6938100000013b1e8c28100000011d84ba4810000000ffeae86810000000c4b77f4010000000a71dad60100000008983db8010000001a1ca97be100000010dc96fd6100000010dc8ced2100000009ca06f8010000000a02d2738100000003b33e9f8100000003b3369281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,95],⟨[0],[1]⟩⟩,[(23637,.vote 4 5),(24593,.vote 5 6),(16733,.wait 5 6 5),(35036,.late 1 8)],0x10000001f0ceec1910000001ed11e32110000001d014794910000001b4f7331f10000001943cc04f10000001af5a06791000000173824d7f100000014479638c1000000123bef0bc1000000103047dec10000000e9c563ec10000000cb89415010000000afcb6ee810000000c190008010000000a0d58db010000000801b1ae0100000015f95d94e10000000ee7121e710000000bbf29fc0100000007d4c6a801000000041747d6c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,111],⟨[0],[1]⟩⟩,[(23229,.nested 4 5),(11615,.successor 5),(12252,.late 1 5),(52904,.late 1 8)],0x1000000337aaa6741000000323bf531410000002edd5d12c10000002e24fdfa010000002987b0a5810000002a400fbe4100000024ea6351010000001bafd3a4810000001712865001000000127538fb8100000029878c068100000024ea425b810000001ec32ff9410000001712705701000000127526ac010000000dd7dd01010000001ec34110410000000dd7eba7010000001712629b61000000093a935601000000093a885981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,15,127],⟨[0],[1]⟩⟩,[(35372,.vote 4 5),(6842,.successor 0),(6842,.nested 4 5),(50943,.late 1 8)],0x10000002f296975010000002ed7cadbe100000029ea1bf5810000002b40ac7e0100000025f10ef8010000002621ff0b8100000020a17172010000001f7bd0fd010000001a2c33770100000014dc95f10100000025815b63410000001f558585810000001929afa7c10000001c7774610100000016c5f6b40100000011147907010000001b51d3ec010000000f8cf86b0100000012fdd9ca010000000b62fb5a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,21],⟨[0],[1]⟩⟩,[(59162,.vote 3 4),(15098,.vote 5 6),(2,.successor 1),(52,.both 3 4),(51,.both 5 6),(25634,.late 1 7)],0x100000016e2d6c1010000001558714bb100000014053e34b10000001405be1a4100000011289809e10000000f090973210000000c2d58bbd100000009bb39287100000009b9a86f7100000009b1f56a3100000011257545f10000000e4959d6f10000000891282ff100000005bfce1f2100000005be3eb3e100000005b815e2e1000000000a5b6d510000000007c3fc31000000000321fae10000000004a138410000000003146881000000000000000,0x20c00000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,23],⟨[0],[1]⟩⟩,[(59977,.vote 3 4),(14791,.vote 5 6),(42,.both 3 4),(42,.both 5 6),(25148,.late 1 7)],0x100000016751355c100000014f275688100000013a59d6b2100000013a5d22cc100000010d6b3b9610000000ec06658410000000bf249ba810000000bfc6b5a0100000009886098c10000000981ed762100000010d3f20ce10000000e05a836e10000000868ba1a6100000008713a088100000005a1e9ccc1000000059cc0e44100000000067322a100000000029474410000000002947441000000000000000,0x111800000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,1],⟨[0],[]⟩⟩,[(23216,.height 7),(24703,.vote 3 4),(29441,.vote 6 7),(6147,.wait 5 6 5),(14109,.nested 6 7),(2384,.slope 5 6)],0x1000000168eb50e610000001610bc4e0100000013dd6f97c1000000135636c12100000010cadf44110000000f5f2a6bc10000000c728811a10000000f30005a010000000c728811a10000000982eefdf10000000e3f7256810000000c3663d5c1000000082446d4410000000a2d555501000000082446d441000000061b3853810000000516cf141100000002091b52010000000c153f60610000000ab474a6c10000000a2d2aaf4100000008a671fc11000000083f4accc10000000657361ba1000000081020bb010000000657361ba1000000046c2ab0f1000000061b050e8100000005168436c1000000030d8287410000000412035f01000000030d828741000000020901af81000000020923f141000000000000000,0x60000000000,4⟩,
  ⟨⟨[0,0,1,3,5,5,31,2],⟨[0],[1]⟩⟩,[(38754,.vote 6 7),(7489,.wait 5 6 5),(18845,.nested 6 7),(30974,.late 1 8),(3938,.slope 5 6)],0x100000019804e1ae10000001a3e120991000000181d37f711000000161e3ac8c1000000141f33d5610000001458a84841000000106fcabc6100000012efecd371000000106fcabc610000000c7484b5910000000f09b005010000000d8e29d1010000000ad82116410000000c80955d810000000ad82116410000000822185b8100000006c719d1b100000002b606e6010000000e0af2fe910000000d451c5f110000000aa21bb0610000000adb902341000000084db60a61000000084db60a6100000005ad737691000000056c151f0100000004110fd74100000004110fd74100000002b60a8f8100000002b60dc1c1000000000000000,0x18000000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,3],⟨[0],[1]⟩⟩,[(27062,.vote 6 7),(7961,.wait 5 6 5),(22443,.nested 6 7),(36842,.late 1 8),(5692,.slope 5 6)],0x10000001e48bc41e10000001dc60b77c10000001c7ed263c10000001a400ab0c100000017bf1ed34100000017fc3187410000001352f999e10000001655f083b10000001352f999e10000000e80a4405100000011d9325b010000001017c987010000000cdfd1dbc10000000ed6bcce810000000cdfd1dbc100000009a7da3081000000080bd8b6310000000337eada010000000f9f26fbc10000000c7b68d8410000000cb87b8c4100000009ab390be100000009ab390be10000000674d91f51000000067008f90100000004d406bac100000004d406bac10000000338047c810000000337f5b7c1000000000000000,0x100000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,5],⟨[0],[1]⟩⟩,[(1254,.vote 3 4),(27358,.vote 6 7),(8010,.wait 5 6 5),(21966,.nested 6 7),(36070,.late 1 8),(5343,.slope 5 6)],0x10000001eedbdc3310000001c907b66910000001ab2f464d10000001bbda4e38100000017807f3401000000164de7e88100000012f88b3fc1000000174aae590100000012f88b3fc10000000e4515e7a100000013320cd3810000000ff90f51010000000c9c313c810000000fc33e76010000000c9c313c81000000097524030100000007e19e186100000003270990010000000e778ac2010000000c77ddbc0100000009836e8fc10000000c420ce10100000009836e8fc100000006637dffa100000008296b5b810000000683f2a10100000004ba995481000000064e21c60100000004ba995481000000032710e30100000003270e8381000000000000000,0x200000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,7],⟨[0],[1]⟩⟩,[(28899,.vote 3 4),(22967,.vote 6 7),(12345,.nested 6 7),(8012,.late 1 6),(24067,.late 1 8),(3710,.slope 5 6)],0x10000001c1b6925810000001a9e1a90e100000018f569b2810000001815d55e81000000159d76298100000013248340010000000fe70601c100000012aeed04210000000fe70601c10000000c10470f6100000011a67131010000000fb85270c10000000a7ae375410000000c690235810000000a7ae3754100000007dc2bf781000000068cd87601000000029ebcfc010000000b22823981000000080acf0dc1000000080acf0dc100000005836e9961000000068cbcfec100000003ee0aff4100000003ee0aff41000000029eb1ff81000000029ebcfc01000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,11],⟨[0],[1]⟩⟩,[(44583,.vote 3 4),(18385,.vote 6 7),(5005,.wait 5 6 5),(11394,.nested 6 7),(18751,.late 1 8),(1882,.slope 5 6)],0x100000010d776f921000000100f9ad5e10000000f175cb1810000000e740ee5210000000cc4f957b10000000c6cbd90c10000000a103498a10000000b291a93f100000009520c2d2100000007b21922b10000000a8e0cda81000000093a9e52810000000693c14281000000074431b78100000005f0c32f8100000004eed3b101000000041c63a9f100000001a4f88e0100000006ab579fc100000005214aeea10000000395abbfb1000000027753df8100000001a4e2950100000001a4f0c6c1000000000000000,0x1000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,15],⟨[0],[1]⟩⟩,[(44185,.vote 3 4),(17709,.vote 6 7),(5020,.wait 5 6 5),(11725,.nested 6 7),(19289,.late 1 8),(2072,.slope 5 6)],0x10000001143b68ba10000001068563d610000000f68f8bac10000000edc3373010000000d21080f610000000c18d245010000000a524b54410000000b74843531000000098e9cb98100000007dfd073210000000ada291b41000000097d339c4100000006c3489e41000000077883e1c1000000061b8e62c100000005127601810000000439f55f4100000001b0d0c801000000053fd8fc4100000003a5c67f2100000002893eaa4100000001b0d4718100000001b0c05101000000000000000,0x1000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,21],⟨[0],[1]⟩⟩,[(62209,.vote 3 4),(13948,.nested 6 7),(5976,.late 1 6),(17866,.late 1 8)],0x100000014220c090100000012ec8e364100000011b0e9db01000000113eee2b010000000eea4ae9010000000d87d72a010000000addb724010000000ea877b6c10000000bc67f6d0100000008baf5a8810000000d3edb15010000000b3fb497010000000741679b010000000a6bd8c0010000000808eeb50100000005a604aa0100000002c3ac8d0100000000e03094010000000b97cdb0c10000000925edb101000000068a7c368100000007cb47040100000005d875430100000003e5a382010000000155f31001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,23],⟨[0],[1]⟩⟩,[(55529,.vote 3 4),(10312,.vote 5 6),(15437,.nested 6 7),(184,.late 1 6),(18538,.late 1 8)],0x100000011c9ad93c100000010aba6a1010000000fb3cac5c10000000fb04855c10000000d9b4623c10000000c49689c010000000a31c496010000000ca2a3eea10000000b336690c100000008e77b0ee10000000d8e1cffc10000000b7bbca1c10000000756fbe5c100000009d7c641810000000833cfe14100000005b305858100000000c67f6e0100000000b170ce01000000091f1426c1000000072be10be1000000067835de41000000045023e981000000000a875001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,31],⟨[0],[1]⟩⟩,[(56428,.vote 3 4),(7047,.vote 6 7),(4268,.both 3 4),(10752,.late 1 6),(10752,.late 1 7),(10752,.late 1 8)],0x100000019c126d601000000180c2dccc1000000166a1ea48100000015f46e370100000012e0882fa10000001148463d010000000e308198c10000001409c2abb1000000106a5880c10000000bfefaa781000000100f14ae010000000da7d8ae0100000008b57a4f010000000d76478b410000000a9de95f01000000073082a781000000060216000100000002673c0001000000060216000100000002673c000100000002673c0001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,37],⟨[0],[1]⟩⟩,[(27318,.vote 3 4),(21667,.vote 3 5),(9585,.wait 1 2 1),(20715,.late 1 7),(20715,.late 1 8)],0x1000000239270a0c10000001ebdb3dcc10000001dab719801000000244c436dc10000001d5309c201000000168d421a01000000141064fe010000001bcf2c64c100000014d5f2b9010000000f6f129c0100000019e27f156100000013ad9e20810000000f6f129c0100000015bc5807310000000f6f129c010000000b934df50100000006f1fb930100000004a1526201000000103bde6fc10000000b934df50100000006f1fb93010000000b9a8c0dc100000006f1fb930100000004a1526201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,39],⟨[0],[1]⟩⟩,[(32068,.vote 3 4),(27435,.vote 4 5),(20249,.late 1 7),(20249,.late 1 8)],0x1000000267895cb010000002318e4a0410000002100be6b0100000021f1ed95010000001d6b455f0100000018e49d2901000000145df4f3010000001823812001000000139cd8ea010000000f1630b40100000017c2f31b81000000133c4ae5810000000f1630b401000000139cd8ea010000000f1630b4010000000b50a4870100000006c9fc51010000000486a836010000000b50a4870100000006c9fc510100000006c9fc51010000000486a83601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,47],⟨[0],[1]⟩⟩,[(30448,.vote 3 4),(33314,.vote 4 5),(18119,.late 1 7),(18119,.late 1 8)],0x1000000226c9bd5010000001f99edf3c10000001dba2d91010000001e5fd4cb010000001a530dc101000000164646b70100000012397fad0100000015fc387f6100000011d1d22c010000000d7feccc01000000164646b70100000012397fad010000000d7feccc0100000012397fad010000000e2cb8a3010000000a1ff1990100000006132a8f01000000040cc70a0100000006132a8f01000000040cc70a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,3,5,5,31,53],⟨[0],[1]⟩⟩,[(13332,.vote 3 4),(28889,.both 3 4),(28889,.late 1 7),(28889,.late 1 8)],0x10000002bd52db9c1000000285d0de901000000259ce2d511000000298da7a40100000023189cee0100000018394dc671000000153b883cc10000002d700acb5100000023fd3a8ba1000000158623b40100000024f039d0e10000001e7b2f1ae1000000109e1a69a1000000263b8eb2e10000001d9c6fc61100000010249ac70100000009af90110100000006750ab60100000016d6654e51000000109e1a69a100000006750ab601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,55],⟨[0],[1]⟩⟩,[(15232,.vote 3 4),(28256,.both 3 4),(28256,.late 1 7),(28256,.late 1 8)],0x10000002adf4e6801000000277aa4600100000024c9e7360100000028a49180010000002253bf400100000017b16c9a0100000014c46e88010000002c712ace0100000023335a7c01000000150d678001000000242106b4010000001dd03474010000001040e3bc01000000263426e8010000001cf65696010000000fca0da00100000009793b60010000000650d240010000001040e3bc010000000650d24001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,31,63],⟨[0],[1]⟩⟩,[(31235,.vote 3 4),(22922,.both 3 4),(22922,.late 1 7),(22922,.late 1 8)],0x100000022c773fd810000002006c52a010000001dd80c1ba100000020f874a8010000001bd8d92c0100000013386def6100000010d8d3cb81000000240d73fe210000001c8e3e5e4100000011140648010000001d4f0cc6c1000000182f714ac10000000d2f6bea410000001eedd88221000000176ea2e2410000000ccf04b60100000007af693a01000000051f9b7c01000000051f9b7c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,95],⟨[0],[1]⟩⟩,[(49874,.vote 3 4),(16202,.wait 5 6 5),(33924,.late 1 8)],0x10000001b37f4fac10000001a4688e38100000018856b05010000001798db4c4100000014a05083e10000001546dd90c100000011a7c5bb8100000013a2cd898100000011a7c5bb810000000f9e3d24410000000facc1a0010000000db1b9d20100000009bbaa36010000000bb6b2040100000009bbaa360100000007c0a268010000000e6dfde1e1000000079525980100000003f60be981000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,5,31,127],⟨[0],[1]⟩⟩,[(11061,.height 0),(47764,.vote 3 4),(41175,.late 1 8)],0x1000000296a3c5d01000000296a3cb16100000024d035a80100000024d035a80100000020362ef3010000001b9c283e0100000017022189010000001b9c283e01000000170221890100000012681ad40100000020362ef3010000001b9c283e0100000012681ad401000000170221890100000012681ad4010000000dce141f010000000dce141f0100000009340d6a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,37],⟨[0],[1]⟩⟩,[(8906,.gap 3 5),(20243,.nested 4 5),(14575,.successor 5),(16398,.late 1 4),(39878,.late 1 7)],0x100000026fcd5fe81000000239bcca30100000020b2c4428100000026a5f7d5c10000001f1b707121000000141ea0ca8100000012da4b9dc1000000188236bb0100000012da511c01000000087bd4c5010000001f1b6574a1000000197378d0c10000000e23ad44a100000012da44e7010000000e23b1d88100000005a7d96a0100000012da5561c10000000e23bf942100000005a7e46681000000087bdc180100000005a7e81001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,39],⟨[0],[1]⟩⟩,[(8671,.gap 3 5),(20295,.nested 4 5),(14483,.successor 5),(16698,.late 1 4),(39852,.late 1 7)],0x1000000272907788100000023c3c7e84100000020d71ee68100000026bf6bf2c10000001f2fec952100000014334dc28100000012e6bb35c100000018f327540100000012e6c0b4010000000881705101000000215046d4a100000019844b74c10000000e2d0bf32100000013d8b0bd010000000e2d10870100000005aba036010000000e2d0bf32100000005ab9c8c8100000005aba03601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,47],⟨[0],[1]⟩⟩,[(3362,.vote 4 5),(29735,.nested 4 5),(14867,.successor 5),(52036,.late 1 7)],0x100000028b54c2c41000000273ecc4941000000248de5f2c1000000256290b281000000213b2a79010000001fc47184810000001c71b60ac100000014c4fb7601000000109d953c810000000c762f0301000000213b4b6e810000001bb16715c100000014c50cdb21000000109da78c010000000c763da901000000084ed3c601000000084ed01c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,53],⟨[0],[1]⟩⟩,[(31580,.gap 3 5),(2630,.late 1 4),(65790,.late 1 7)],0x10000002f599500010000002b3de04a8100000027b411f4010000002b86d37a0100000023e1506e0100000018690bdc0100000014964a560100000025f0508a010000001e31b898010000000effc766010000002cff563201000000266de9dc01000000160ecd0e0100000021d25052010000001bf08eb0010000000eb488b4010000000b7844920100000007a5830c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,55],⟨[0],[1]⟩⟩,[(31059,.gap 3 5),(3411,.late 1 4),(65530,.late 1 7)],0x10000002f9546fb810000002b71901ba100000027e0dc04810000002bbb0dd6810000002406a2df810000001878061681000000149dccf1810000002624873d010000001e4f8adf010000000f0746580100000031de3a4c010000002668f4540100000015f87c2a01000000271d9490010000001bf08eb0010000000ea5a81c0100000007b463a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,5,63],⟨[0],[1]⟩⟩,[(36992,.vote 3 4),(13342,.gap 3 5),(49666,.late 1 7)],0x1000000272fa22501000000243433864100000021a2ad7f0100000023206539010000001d937093010000001688c4330100000012798747010000001cbf41ba010000001633d298010000000dab6e7e0100000025c6e312010000001ebc36b20100000010a6ddf2010000001aacf9c60100000013a24d66010000000b19e94c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,1],⟨[0],[]⟩⟩,[(9851,.height 6),(16098,.vote 3 4),(24242,.vote 4 5),(41679,.vote 5 6),(1593,.both 3 4),(2968,.both 4 5),(3568,.nested 5 6)],0x100000009ef7ff5a100000009bc758da100000008bf7d6ff1000000091c902de100000007e93418e10000000652122751000000055c1ea3a10000000558df761100000004567180e10000000330e3430100000003305c6351000000022b3ca141000000022b384b41000000016784220100000002e9eb4ba1000000026daad6f100000002cabd94e1000000024b2390e10000000167c3b0510000000125923da100000001434e3cb100000000f4a258810000000061daff0100000001259293e10000000061dc3fa10000000061da14a1000000000000000,0x18023000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,2],⟨[0],[1]⟩⟩,[(4714,.vote 0 1),(18337,.vote 3 4),(13817,.vote 4 5),(18976,.vote 5 6),(6208,.nested 0 1),(4509,.both 3 4),(8401,.both 4 5),(10099,.nested 5 6),(14940,.late 1 7)],0x10000000bb4959ce10000000e7ea8dae10000000bbe166fb10000000ad1d740c10000000ad1dcbf0100000007c3c87a11000000067dee150100000004de673df10000000568ec6f91000000033ef7e2210000000568f6714100000002b4809bf100000002b477f06100000001150116010000000915a36ce100000006df918cb1000000067dd8670100000003fa44ad11000000033eead30100000002b469b8910000000114f5b621000000033ef744a10000000114ff66c10000000114f87721000000000000000,0x2448800000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,3,5,7,3],⟨[0],[1]⟩⟩,[(18836,.vote 3 4),(15744,.vote 4 5),(18116,.vote 5 6),(5621,.both 3 4),(10472,.both 4 5),(12589,.nested 5 6),(18623,.late 1 7)],0x100000010520db3a10000000f33cb1b010000000ea31be0710000000f376d3b210000000d7ca973e100000009adc3d2d1000000081797ec2100000007cc7b927100000006be58ecc1000000040bcd2a8100000006be53f671000000035f28aae1000000035f2e4ea1000000015944ac01000000089166da71000000081796c3e100000004f55378d1000000040bc9e821000000035f2d3ec1000000015943d281000000040bcb4c610000000159424321000000015946c621000000000000000,0xa090000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,5],⟨[0],[1]⟩⟩,[(16952,.vote 3 4),(25313,.vote 4 5),(19352,.vote 5 6),(4370,.both 3 4),(8141,.both 4 5),(9787,.nested 5 6),(16085,.late 1 7)],0x10000000da9e3ac410000000cb2a441610000000be6e21de10000000dfe33dc210000000bec0144e1000000083c1cfea1000000075e5fe5a100000007b002c321000000062402d91100000003dd2d33a100000005b0ff8d810000000311f683f10000000312022b9100000001685fdc0100000007a8847e21000000064a81d4e100000003254051a10000000376e32f21000000029f133311000000010c6d7ba10000000325396201000000010c655a61000000010c6ead41000000000000000,0x313000440000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,3,5,5,15,15,31,0,0,0,0] [0,0,1,3,5,7,5,23,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated50) (Vetted.all validated51)) (Vetted.join (Vetted.all validated52) (Vetted.join (Vetted.all validated53) (Vetted.all validated54))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H2_R1.H2 := by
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
