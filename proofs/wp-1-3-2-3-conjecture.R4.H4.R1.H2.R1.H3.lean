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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,7,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,31],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,3,5,7,5,23,0,0,0,0,0] [0,0,1,3,5,11,31,63,31,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,3,5,7,5],⟨[],[0]⟩⟩,[(7182,.height 4),(21626,.height 7),(18653,.vote 4 5),(15483,.vote 5 6),(13901,.vote 6 7),(1129,.both 4 5),(8793,.both 5 6),(13233,.nested 6 7)],0x100000019e94e612100000016b11a492100000016b11a4921000000137b45f7710000001659b77a4100000012c2dd09810000000d061e3ad10000000b41b2e9810000000c0828159100000009616fc47100000005a0d7802100000009615d6de100000004b0a5ba9100000004b0b2cfc100000001e04056010000000de895f7410000000b41dbb18100000005a0f1e781000000066767139100000004b0ceed7100000001e056d42100000005a0d7352100000001e0443f4100000001e04eb6a1000000000000000,0xa20,4⟩,
  ⟨⟨[0,0,1,3,5,7,7],⟨[],[0]⟩⟩,[(23312,.height 7),(16287,.vote 4 5),(12673,.vote 5 6),(11824,.vote 6 7),(7036,.both 4 5),(13109,.both 5 6),(15759,.nested 6 7)],0x100000015b6d76381000000131be13381000000131be13381000000108fb6b441000000130c3bf96100000010e1fd60a10000000b3c32f2c10000000a212f2ee100000009c317a9110000000870f5b421000000051092c6a1000000087108fe710000000438832901000000043879cb6100000001b02fa6010000000a213ec8a10000000510a03ce100000004387e952100000001b0337aa10000000510a458c100000001b03947a100000001b031c981000000000000000,0x180,3⟩,
  ⟨⟨[0,0,1,3,5,7,11],⟨[],[0]⟩⟩,[(7962,.height 7),(54644,.vote 1 2),(15116,.vote 4 5),(8925,.vote 5 6),(5590,.vote 6 7),(2711,.both 5 6),(5052,.both 6 7)],0x100000009725f6c4100000007aac8904100000007aac8904100000006c6fd224100000006f3d14121000000061aa577e100000004ff664641000000042701aba100000002d7698c3100000002518121a1000000021e1e95e100000002a4b4ec3100000001badb399100000001046412c100000000bbc23d81000000026e3e6f0100000001f3baf32100000000a69a1ae100000000a686bd61000000000000000,0x41000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,15],⟨[],[0]⟩⟩,[(7178,.height 7),(40704,.vote 1 2),(23238,.vote 4 5),(13410,.vote 5 6),(8473,.vote 6 7),(2444,.both 5 6),(4554,.both 6 7)],0x100000008711c4c0100000006d661d00100000006d661d00100000006090492010000000644954ee10000000580cb9f01000000046e4a160100000003be5b4fc1000000028fd5980100000002171bf9e100000001e8c3e44100000002621c26e1000000018f47efb100000000eacbce2100000000a94c9c4100000001c2757b0100000000962aabc10000000096202381000000000000000,0x92000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,21],⟨[],[0]⟩⟩,[(16244,.height 6),(29706,.height 7),(38361,.vote 4 5),(15132,.both 4 5),(557,.successor 5)],0x100000024255377210000001f1eb3ac810000001ed3fe2e4100000019d12c57010000001a9be1a9a100000015694e38a100000011487bfd010000000e0687d0c100000019fcdc1a2100000014aa5d0d410000000caec2a7810000000e2658e38100000006e3672e810000000caec65a610000000683eb4e010000000c75976c210000000913bcbee100000003a17d380100000003a1802d81000000000000000,0x844000,4⟩,
  ⟨⟨[0,0,1,3,5,7,23],⟨[],[0]⟩⟩,[(15303,.height 6),(29327,.height 7),(40563,.vote 4 5),(14521,.both 4 5),(285,.slope 6 7)],0x1000000230bae4cd10000001e26a1ede10000001de71890710000001908c1c5c100000019a7992f5100000014aab94d5100000010cfb95ac10000000d90d58b110000001a99fb2121000000141c315b710000000c63cd33810000000db2ce63e100000006bade1aa10000000c783514c1000000067dcbec0100000008b5e6fbc1000000037bf3d801000000037bf824a1000000000000000,0x8420000,5⟩,
  ⟨⟨[0,0,1,3,5,7,31],⟨[],[0]⟩⟩,[(4344,.height 6),(10585,.height 7),(50020,.vote 1 2),(31930,.vote 4 5),(3121,.slope 6 7)],0x10000000dc3b517810000000a82d219010000000a910f1e0100000008e5efdb0100000008c2574e810000000717380b8100000006992d330100000004ee0df00100000006992d330100000004ee0df0010000000342eead01000000042bbbd8010000000280a3e8010000000280a3e80100000001ab17f00100000001ab269601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,39],⟨[],[0]⟩⟩,[(22226,.height 4),(38126,.height 7),(3266,.gap 4 6),(23747,.both 5 6),(12634,.successor 6)],0x10000003011080021000000295258c021000000295258c0210000002293a98021000000232fb657410000001f56bd0c4100000015164b002100000012fe465d01000000157a1e994100000012fe3d79b1000000088c04e0e100000019a405bf510000000e3eb054110000000e3ea8ec0100000005b2a9f8010000000e3eb0541100000005b2afe4e100000005b2a9f801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,47],⟨[],[0]⟩⟩,[(62102,.height 7),(4564,.vote 5 6),(31051,.both 5 6),(2282,.slope 2 3)],0x100000032721e12510000002b815d70510000002f3b0b4331000000288b947f310000002659a3b241000000229ffef91100000023365e2dc10000001d4ac8a7a10000001772f7526100000013b94ef5510000000e6418a3e1000000249fc654d10000001aaa0f975100000014d241e6010000000de181440100000007735801e1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,55],⟨[],[0]⟩⟩,[(15138,.height 4),(61621,.height 7),(23241,.gap 4 6)],0x10000003ba811a8810000003313f9f3810000003313f9f3810000002a7fe23e810000002ec9ea6f810000002635d2ba810000001957b2d481000000150da3508100000028a2fc1001000000200ee45b010000000f771cb701000000261e656a0100000014a8f90d010000001bf08eb0010000000dc5fb5e010000000894106201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,63],⟨[],[0]⟩⟩,[(48473,.height 7),(51527,.vote 4 5)],0x100000030c169b3010000002b5696d8010000002b5696d80100000025ebc3fd0100000025ebc3fd010000002080f122010000001b161e470100000015ab4b6c010000001b161e470100000015ab4b6c0100000010407891010000001b161e4701000000104078910100000010407891010000000ad5a5b601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,0],⟨[],[0]⟩⟩,[(45091,.height 7),(12142,.gap 5 6),(42768,.nested 6 7)],0x1000000248a4944010000001e4e525f010000001e4e525f0100000018125b7a010000001c80234781000000167482a70100000011d664950100000010388bc20100000014073d3e010000000f26a903010000000a4614c801000000055e76cb0100000003c09df8010000000084ec520100000021f1abaa010000001bf82aee010000001bf82aee0100000015feaa32010000001a9cc8440100000014a347880100000010052976010000000ea9c6cc0100000012787848010000000dda5a3601000000093c3c2401000000041227fe0100000002b6c55401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,0],⟨[0],[]⟩⟩,[(21262,.height 6),(14817,.vote 4 5),(42658,.vote 5 6),(293,.successor 2),(7975,.both 4 5),(12994,.nested 5 6)],0x1000000119f1ce8e1000000127ae58ee10000000fc6074a610000000ed97bd7110000000d006638910000000e300666a10000000b59a02621000000094e34f0b100000007751f523100000005accee2610000000629008641000000049ec22db100000001d91948010000000b167cc561000000094e2b24e10000000a29f3cae10000000861a22a61000000077516b71100000006888dbc9100000007b82deaa100000005ce544e2100000003c2e918b100000002d6601e3100000001fa9c526100000002c5a71cb100000001d91ba961000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,3,5,11,1],⟨[],[0]⟩⟩,[(6747,.height 5),(34220,.height 7),(31561,.vote 6 7),(304,.successor 3),(8280,.both 5 6),(18889,.nested 6 7)],0x100000023b79201610000001fccb92ee10000001eed7ecf010000001ae938e4c10000001a36dd257100000015cb30314100000015d6c1a481000000114dd29b610000001133acac810000000dc66ba5c10000000a6a93fe810000000b6c2da6010000000891289bc1000000036d3f32010000001133b66a410000000ef67b26410000000dc679a3010000000b83729b410000000ba06f42c100000008bcb49e6100000006ebef168100000005354da8c10000000390159a810000000523e30a81000000036d47b101000000000000000,0x400,3⟩,
  ⟨⟨[0,0,1,3,5,11,2],⟨[],[0]⟩⟩,[(37104,.height 7),(25275,.vote 6 7),(517,.successor 3),(517,.successor 4),(14072,.both 5 6),(22515,.nested 6 7)],0x10000001fa21215810000001b8b4ee4810000001e3430b901000000198b2df4c10000001751a74a0100000014a7023bc100000014a7032581000000104df863a10000000eee4374010000000d0b24dd4100000009c85ec7810000000adea45e010000000826fe7bc10000000342ca0e0100000011290881010000000e216ac3c10000000adea411c10000000adea54a410000000826ff40a100000004e42bba410000000342caab8100000004e43138810000000342ce5501000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,3],⟨[],[0]⟩⟩,[(35099,.height 7),(533,.vote 5 6),(28781,.vote 6 7),(489,.successor 3),(489,.successor 4),(13311,.both 5 6),(21298,.nested 6 7)],0x10000001dec8d71610000001a0e5a3b610000001b789390210000001840b3b2a100000016142e8f91000000139895ff5100000013a7d35d510000000f8350ce310000000e1fccb7310000000c56c3fbb10000000941172f610000000a483d994100000007b633f7f10000000315b316010000000d74c0e5a10000000a577cbd510000000a66ba1b5100000007cd11173100000004a08444b10000000315b1036100000004a07948310000000315a9b061000000000000000,0x800,3⟩,
  ⟨⟨[0,0,1,3,5,11,5],⟨[],[0]⟩⟩,[(17562,.height 7),(25163,.vote 5 6),(49046,.vote 6 7),(65,.successor 2),(129,.successor 4),(2635,.both 5 6),(5400,.wait 6 7 7)],0x100000011b7cee1e10000000fbf7ee0e10000000ff4de0fe10000000e03f707e10000000ddb373cd10000000c1fb6b6d10000000c48a781a10000000a646243a100000009c28680f1000000080714a0f1000000064bb653e100000005abed63d100000004189d49c100000002d4e6060100000002879f24d1000000023691a1d100000001e5b031a10000000143d46ef100000000f2d591f100000000a1ea47e100000000a1dba1e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,7],⟨[],[0]⟩⟩,[(10651,.height 7),(63934,.vote 1 2),(4423,.vote 4 5),(9679,.vote 6 7),(401,.successor 4),(3681,.both 5 6),(7231,.both 6 7)],0x10000000a24cba38100000007c357218100000007c3572181000000069e15e381000000073dc917b10000000616805f910000000561e2db81000000046a80207100000004351dcac1000000038861a9f100000002a64a6ac100000002e97bdb81000000023544d68100000000e21afc6100000003702f6a7100000002353ca98100000001531e330100000000e214720100000000e21c15a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,11],⟨[],[0]⟩⟩,[(16063,.height 7),(59438,.vote 1 2),(8436,.vote 6 7),(296,.gap 3 4),(4025,.both 5 6),(9703,.nested 6 7),(2039,.slope 5 6)],0x10000000d46ef9fe10000000b1dfc0d510000000b1dfc0d5100000009526b2051000000095fe17fc100000007d63708b100000007dd2fabe10000000689cce3b10000000618ad1c9100000005031237910000000443cccb2100000004bd1149c1000000038dcb2e41000000016bec100100000003d613397100000002fbfebbb1000000016bf4ab210000000221e0e751000000016be9aea1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,15],⟨[],[0]⟩⟩,[(900,.height 6),(10121,.height 7),(72814,.vote 1 2),(5559,.vote 6 7),(6609,.both 6 7),(3997,.slope 5 6)],0x1000000083ac4ca8100000005c4245c8100000005c4245c810000000488d4258100000005091a732100000003cdca3c21000000035b69c15100000002ae45aac1000000042461db41000000035b6c8b4100000002ae42e0e10000000304c430b1000000023bd4748100000000e4c0f5a10000000072660ea100000000e4c0f5a100000000e4b5ce01000000000000000,0xa000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,21],⟨[],[0]⟩⟩,[(3915,.height 6),(3915,.height 7),(58621,.vote 1 2),(26667,.vote 4 5),(6882,.vote 5 6)],0x100000008c02e5401000000070025100100000007002510010000000620206e010000000620206e0100000005401bcc010000000460172a010000000380128801000000038012880100000002eaba1c0100000002300b950100000001c0094401000000015006f30100000000e004a20100000001c0094401000000015006f30100000000e004a201000000000000000,0x10000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23],⟨[],[0]⟩⟩,[(4578,.height 6),(4578,.height 7),(66760,.vote 1 2),(21352,.vote 4 5),(2732,.vote 5 6)],0x1000000091a21ac01000000070e389401000000070e3894010000000608440801000000068b3e4e01000000058549c20100000004adcf678100000003b758ec01000000046f23b40100000003692f2801000000028ee35e01000000020be918010000000188eed2010000000105f48c010000000188eed2010000000105f48c01000000000000000,0x500000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31],⟨[],[0]⟩⟩,[(1894,.height 6),(8349,.height 7),(77020,.vote 1 2),(12737,.vote 6 7)],0x10000000a99cb7201000000084faf8001000000084faf8001000000072aa187010000000760d19901000000063bc3a0010000000605938e010000000516b5a7010000000671f3b201000000054ce5b9010000000427d7c00100000003bb779c0100000002cc99b50100000001ddbbce01000000006c602401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,3,5,7,5,23,0,0,0,0,0] [0,0,1,3,5,11,31,63,31,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.split [.reserve,.split [.reserve,.reserve,.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,7,5,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,103],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,119],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,5,127],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,7,7],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,7,11,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,75],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,11,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,7,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,15],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,21],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,15,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,7,21,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,119],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,21,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,7,23,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,119],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,23,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,7,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,31,127],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,7,39],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,55],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,7,63],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,3],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,11,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,21],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,43],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,5,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,7,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,43],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,7,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,11,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,21],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,23],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,43],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,63],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,75],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,107],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,11,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,15,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,21],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,23],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,31],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,43],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,47],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,63],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,15,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,21,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,15],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,43],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,47],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,23,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,43],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,47],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,5],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,15],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.split [.leaf ⟨[0,0,1,3,5,11,31,43,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,43],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,95],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,127],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,171],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,43,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,31,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,43],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,95],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,127],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,47,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,31,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,31],false⟩ [⟨[0,1,2],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,3,5,7,5,23,0,0,0,0,0] [0,0,1,3,5,11,31,63,31,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,3,5,7,5,23],⟨[0,1,2],[]⟩⟩,[(3357,.height 6),(5756,.height 7),(17747,.vote 3 4),(24740,.vote 4 5),(28773,.vote 5 6),(14201,.vote 6 7),(2338,.both 3 4),(2008,.nested 5 6),(1081,.both 6 7)],0x1000000094d4d2a5100000009e17bce7100000008cc1f8221000000073a04b911000000068dbc730100000007d74560310000000686359ad100000004def6ab210000000355ed4bc10000000236bb7d71000000040f2359e100000002afb233e100000004fb003b11000000042d6fb811000000027ea43b910000000450333de10000000346ef41d10000000207981dc10000000236c1321100000001179549910000000207953dd100000001100d50a100000002ce0700a100000001aeceb9410000000167021051000000008f9792a100000001670c1211000000008f9f9401000000008f9d4741000000000000000,0x1280c00d26108d1984818900180000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,5,31],⟨[0,1,2],[]⟩⟩,[(7243,.height 7),(16031,.vote 3 4),(24668,.vote 4 5),(31177,.vote 5 6),(15756,.vote 6 7),(1656,.nested 5 6),(3470,.both 6 7)],0x10000000835f3542100000008828441a100000007a026b541000000069780b22100000005db6b9c810000000540845041000000045e26c3e10000000416b083c10000000322f703d100000002996bab2100000002996bab2100000002435d68410000000468c2bb6100000003c1975261000000027340806100000002ee5f2a81000000024733c18100000001b42a89f10000000223076461000000014b22d661000000014b22d66100000000e67c90c100000001633ad18100000000766446c10000000076724401000000000000000,0x1182039200018803270000200000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,5,39],⟨[0,1,2],[]⟩⟩,[(5307,.height 6),(9574,.height 7),(22215,.vote 3 4),(33064,.vote 4 5),(11418,.vote 5 6),(4944,.both 3 4),(9211,.both 4 5),(4267,.successor 5)],0x10000000c2714e8c10000000e3c1897610000000d0c6d556100000008beca80c1000000084db4cda1000000081b17f841000000078345373100000004bead27e100000008e59e1ea100000005568b48d100000005568b190100000002f72c2501000000084dc04d6100000007b5eaac610000000426dd66a100000003f440914100000003f443713100000001c78102e100000005ee6db1b100000002f73354d100000002f7332d01000000012fab420100000005ee6db1b100000002f73354d100000002f7332d01000000012fab4201000000038f12e5c1000000012fb101e1000000012fb0e201000000000000000,0x800c8e328e195c0000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,5,47],⟨[0,1,2],[]⟩⟩,[(5073,.height 6),(8131,.height 7),(31464,.vote 3 4),(37228,.vote 4 5),(10504,.vote 5 6),(1554,.both 1 2),(4726,.both 4 5),(1320,.successor 5)],0x10000000bb08654010000000d3be90a010000000b887338c1000000090f5ee6c10000000821a0b94100000007183f911100000005f5f027b100000004bace39c100000007e4d2514100000005af7643a1000000047debe2010000000352028a010000000790836c01000000066e315dc10000000429a664410000000320453c11000000028f1995b100000001e51b6ac1000000051e57ca610000000352092631000000024897c3010000000185ba820100000002d5b96b31000000012247860100000001224ccfc1000000000000000,0x3450e19380000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,5,55],⟨[0,1,2],[]⟩⟩,[(38,.height 6),(10968,.height 7),(24589,.vote 3 4),(39585,.vote 4 5),(13560,.vote 5 6),(11223,.vote 6 7),(36,.both 3 4)],0x10000000d6a74bcc10000000d6bb68c810000000c30d432810000000af489464100000009bac1f98100000008a3d086c1000000074d882a810000000746e5db01000000075b7e286100000005c0b76f4100000004efff138100000004e95cc40100000009ccc52f810000000892f92781000000061f13928100000004edabad0100000003b2eb5a4100000003ad641801000000061f61178100000003ab7b82810000000278044501000000027398100100000000057b6e2100000000022ca4010000000002361a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,5,63],⟨[0,1,2],[]⟩⟩,[(42,.height 6),(11704,.height 7),(35270,.vote 3 4),(48463,.vote 4 5),(4521,.vote 6 7)],0x10000000bca17d6010000000bc94ac2010000000a79d64b01000000092c2f410100000007dc20fb0100000007e8918d01000000069bc5df410000000550c00d0100000007dc20fb010000000550c00d010000000550c00d01000000040a28df810000000a76d540010000000927fa9801000000068a454801000000068a454801000000053b6aa00100000003ec8ff801000000068a45480100000003ec8ff80100000003ec8ff801000000029db550010000000002673c01000000000000000,0x8001800000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,5,69],⟨[0,1,2],[]⟩⟩,[(6547,.height 3),(36252,.height 7),(10638,.gap 3 6),(13748,.nested 4 6),(13748,.nested 5 6),(19067,.successor 6)],0x10000001ea7f5260100000025ee6b4f410000001ebaab30010000001516faac01000000152055b1010000001ae355ca01000000152055b1010000000ccdc75401000000152055b1010000000ccdc754010000000ccdc7540100000005c3001901000000219c2b3c810000001ae355ca010000001149004b01000000169115b7410000001149004b01000000099a557f010000001149004b01000000099a557f01000000099a557f0100000003d7556601000000169115b7410000001149004b01000000099a557f010000000d71aae501000000099a557f0100000003d7556601000000099a557f0100000003d755660100000003d7556601000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,3,5,7,5,71],⟨[0,1,2],[]⟩⟩,[(6283,.height 3),(36286,.height 7),(10859,.gap 3 6),(13714,.nested 4 6),(13714,.nested 5 6),(19144,.successor 6)],0x10000001e8669808100000025d66e68f10000001ea73e0b010000001502982a8100000015130444810000001ad2555f410000001512fb1cc10000000cc5afcb810000001512fb1cc10000000cc5afcb810000000cc5a4cf0100000005bf5dec010000002219e4c8810000001ad2363e81000000113e03cb0100000016fd4bbe01000000113df8ce81000000099437f1c1000000113df8ce81000000099437f1c100000009942eca0100000003d4df8401000000113e03cb010000000994411981000000099437f1c100000003d4e6d701000000099437f1c100000003d4e6d70100000003d4df8401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,5,79],⟨[0,1,2],[]⟩⟩,[(35106,.height 7),(2091,.vote 5 6),(17732,.both 4 5),(838,.nested 4 6),(29209,.nested 5 6),(15024,.successor 6)],0x10000001c0bec87a100000020940ceb810000001aeedc9b6100000019cd5be82100000018b04bfbe1000000162722af0100000011f490bb810000000f6e19820100000011f49465010000000ef6791e4100000008fa46278100000006bbb588010000001e55505a0100000018b0275ce100000014331266410000001328ed29810000000ef66289010000000b38cae9810000000ef66807410000000b38cf7d6100000006bba6e201000000047d19ec010000000b38d998e1000000047d220201000000047d25ab81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,5,85],⟨[0,1,2],[]⟩⟩,[(5644,.height 3),(40814,.height 7),(17322,.gap 3 6),(18373,.nested 5 6),(17847,.successor 6)],0x10000001f08ff114100000026800183210000001ecccfa86100000014a6a5f54100000014888eb60100000023eeedd7a10000001c3bbbfce1000000111c79fa4100000014888b0c810000000a444b0481000000111c747c0100000007b337590100000023ef19c9a10000001c3be09be1000000111c8b11410000001e289d47910000001719ab89410000000cd566ed61000000111c85930100000007b345ff010000000cd562598100000005222eaa0100000011f77676a10000000cd5549de1000000052223ad810000000522200401000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,3,5,7,5,87],⟨[0,1,2],[]⟩⟩,[(5420,.height 3),(40833,.height 7),(17497,.gap 3 6),(18334,.nested 5 6),(17916,.successor 6)],0x10000001eebfe2401000000266b253dc10000001ebc1ee44100000014955ff601000000147d71408100000023db7875410000001c2c721bc100000011132e3781000000147d69ed810000000a3eb6cb810000001113233b0100000007af0a030100000023db4c83410000001c2c4d7cc100000011131d20810000001ebbfc1a01000000170cfd13810000000cce56c2c1000000111312240100000007aefb5d010000000cce4d9b01000000051f523e010000000cce56c2c1000000051f599101000000051f523e01000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,3,5,7,5,95],⟨[0,1,2],[]⟩⟩,[(38363,.height 7),(19079,.vote 5 6),(9030,.gap 3 6),(19342,.nested 5 6),(14186,.successor 6)],0x10000001d9739d001000000229aef92c10000001c3126f14100000016c4b81981000000159db46b010000001fe739efc1000000197d714e4100000012e9fec80100000010899945010000000aced68c010000000d54b6c901000000081b20e9010000001fe739efc100000019316931c100000012037090810000001ac80a7c01000000145e41da810000000d829556c10000000d54b6c901000000081b20e9010000000a1fd44d0100000005676b46010000000567729901000000000000000,0x440,4⟩,
  ⟨⟨[0,0,1,3,5,7,5,103],⟨[0,1,2],[]⟩⟩,[(2726,.height 3),(40545,.height 7),(18910,.gap 3 6),(8007,.gap 4 6),(10902,.nested 4 6),(18910,.successor 6)],0x10000001d03ee4b010000002376a7be010000001d03fb1c410000001357f1c1010000001357f56a81000000182e10fb8100000013580b638100000009ac0033810000001a98fbf9c1000000101e929681000000101eb38c010000000741011101000000210b7ca9810000001a98d75ac1000000101e817f8100000014f4a0ba01000000101ea275010000000740f26b0100000015c2e23d810000000c16e035410000000c16fbac8100000004d5f6f2010000000c16f284c100000004d5ef9f0100000004d6059801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,5,111],⟨[0,1,2],[]⟩⟩,[(32189,.height 7),(5922,.vote 4 6),(13590,.vote 5 6),(1598,.gap 3 6),(21737,.both 4 5),(16111,.nested 5 6),(8854,.successor 6)],0x10000001b8e95e0d10000001cf4181af100000019c19eb7b100000017c9ce3c51000000162a8f2d310000001285b4add10000000fda56ffb10000000cb595d66100000015aa8bd0210000001241345fa10000000ae0b4858100000007d2cd490100000017bd1568f100000015aa99a3a10000001162bb1d410000000d4ea355d10000000ae0bc33e100000007d2d36e2100000011cd729af10000000d0a132bc1000000082e4c230100000005373d4a0100000005373872a1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,7,5,119],⟨[0,1,2],[]⟩⟩,[(24358,.height 7),(630,.successor 2),(24670,.gap 3 6),(14286,.both 4 5),(17713,.nested 5 6),(18343,.successor 6)],0x10000000a76cd78c100000015b1aef80100000010e614211100000004e0fa50c1000000077b677b410000000dc8aed2310000000a3b1241d100000002ce0be3410000000c0708ce71000000043e0453c100000006541c890100000000be49610100000019a783fc01000000142fe7f11100000009763c044100000010ee8c17310000000cbdf173d10000000401d5d5410000000e89e800710000000571ce45c10000000833fda80100000001582e5a010000000583a0f401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,7,5,127],⟨[0,1,2],[]⟩⟩,[(23726,.height 7),(3440,.vote 5 6),(23430,.gap 3 6),(15525,.both 4 5),(16939,.nested 5 6),(16939,.successor 6)],0x10000000a31389a110000001477ab97410000000ffca5d1b100000004e39bc611000000077a3821710000000c6278b771000000093ab33241000000026891dba10000000c206a9b21000000049db17d210000000620ba3d0100000000d31d690100000018b6f16df1000000138323ad21000000099668b4710000000f5baeaa710000000b7a33a44100000003cb0ceda10000000e3c9b2e2100000006002c8f210000000783354f0100000001845af201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,3,5,7,7],⟨[0,1,2],[]⟩⟩,[(3778,.height 6),(49913,.vote 0 1),(15183,.vote 3 4),(13655,.vote 4 5),(16564,.vote 5 6),(178,.both 3 4),(331,.both 4 5),(398,.nested 5 6)],0x100000003a042bd2100000003b0588fa100000003471a6c2100000002c7554be10000000264f310e1000000021253809100000001ae87faa1000000018dbac6e100000000f7f58be100000000d7322e4100000000d745da8100000000c167b80100000000417b8c210000000020bbe8e1000000001b510221000000000aeb56e10000000020b98781000000000ae53b21000000000aef1141000000000000000,0x5cd0f3c194000dfccab61c2b24ffe7ffcfffcfffeffffffddcc9a7ff684fffe007feffffffce653fed14000,42⟩,
  ⟨⟨[0,0,1,3,5,7,11,3],⟨[0,1,2],[]⟩⟩,[(7691,.height 7),(36036,.vote 0 1),(11881,.vote 3 4),(11843,.vote 4 5),(9587,.vote 5 6),(11028,.vote 6 7),(156,.successor 3),(2283,.both 4 5),(4254,.both 5 6),(5239,.nested 6 7)],0x1000000087a37fdc10000000855064d4100000007abdd43e1000000066e43e941000000057ad10ae10000000438fbf8b100000003d5f122410000000349bb052100000003d5dae54100000002bd653de10000000231214f2100000001a4e16541000000034d1a1c1100000002bd5c73e1000000015eb93541000000015eacf551000000008c4df80100000005768b29c100000004ee576be100000003f6e50d410000000349992ae100000001eae03e4100000001a4d11d210000000230f561d1000000015ea251e100000000d25e6321000000008c457541000000020bf1f2e100000001a4c8cb21000000008c4632a1000000008c3c65e1000000000000000,0x8808000800000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,11,5],⟨[0,1,2],[]⟩⟩,[(658,.height 4),(2854,.height 7),(45922,.vote 0 1),(17885,.vote 3 4),(10568,.vote 4 5),(9208,.vote 5 6),(11021,.vote 6 7),(613,.both 5 6),(1270,.both 6 7)],0x100000003a6d9aae100000003b026b391000000034a4a5cc100000002dde45ae1000000027969b2e1000000022a8eea0100000001d785e93100000001a09daf2100000001abd4e3410000000157e6c431000000012c4beb5100000000ed7857610000000152e5201100000001052c280100000000a70a75d100000000a70971b1000000005ffa7bc100000001a0450af1000000016a65f20100000000f97fc3e100000000aaa4fb0100000000879938110000000080ae3be1000000009a7a63f10000000067f48ed1000000003c59b5f1000000002d835fe10000000070f5a4410000000025a77c210000000025a6ac01000000000000000,0x78038000401dc984e1e0200000622902500000000000020000003dcccf0f800000e654841010640000000000001b1999e7c00028800c19800000018330000100000,11⟩,
  ⟨⟨[0,0,1,3,5,7,11,7],⟨[0,1,2],[]⟩⟩,[(920,.height 4),(920,.height 5),(2198,.height 7),(49580,.vote 0 1),(18546,.vote 3 4),(12178,.vote 4 5),(7893,.vote 5 6),(6844,.vote 6 7),(920,.both 6 7)],0x100000003d609770100000003d7f8ba81000000036660cc0100000002eefb1301000000027b73e101000000021ef2308100000001c7ac8a01000000018ca86f0100000001b56889c10000000148efa4410000000111642f0100000000d2818d01000000017cedcc410000000125a825c100000000a20cbdc100000000a20cbdc1000000004cff3b0100000001e564a501000000014776f50100000000ba2f3b8100000000a5aabe0100000000d481838100000000887190c10000000050e61b810000000038831701000000009dedb0010000000034a490010000000034a49001000000000000000,0x7b92004400038144c02104800000000e748044001dc8d21924801dc8004000001cc80040000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,3,5,7,11,11],⟨[0,1,2],[]⟩⟩,[(2739,.height 7),(43975,.vote 0 1),(18239,.vote 3 4),(14073,.vote 4 5),(10688,.vote 5 6),(7831,.vote 6 7),(481,.both 4 5),(896,.both 5 6),(1078,.nested 6 7)],0x1000000031e61cbc1000000031e9fe22100000002d22531210000000281a7b9c1000000022d9aafe100000001cb866b51000000018dd19d210000000175dfbda1000000016e3c1531000000013453e1e10000000106d2e18100000000dbb091010000000100a96f4100000000e594b091000000009a1e6141000000009a229941000000005f0b0e0100000000d5f5fac100000000b16e77e10000000058be93a10000000049efc941000000001d9a7501000000006e59614100000000589f18e1000000001d89a9a1000000001d8bc5a1000000000000000,0x7bce10000b33040002e059ae6606014e40040000003df60814c8040009ee44ccccc0413680000000efd82052502a004e6376b60368000000035000000008000000000,13⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,3,5,7,11,15],⟨[0,1,2],[]⟩⟩,[(2349,.height 7),(42737,.vote 0 1),(17290,.vote 3 4),(14744,.vote 4 5),(11570,.vote 5 6),(10260,.vote 6 7),(186,.both 4 5),(346,.both 5 6),(519,.both 6 7)],0x100000002bf3da06100000002c250aa41000000027fd656610000000238d4726100000001f6681da100000001d47ef4210000000197bb0f61000000016727cbe10000000141b6bec100000001059af3210000000119b9b4e100000000e354586100000000df94595100000000a3ecc3610000000081ae7e610000000081bf29e1000000006ae56d61000000004ad2682100000000267783c1000000001f33f2d1000000000d897da1000000002235ef41000000000b648881000000000b6cde41000000000000000,0x1fbfdffeb219080c9301000027fbf21fabe67360fdc87c9e4077ff8800000000fe7fdffbfff6cc87447a6500a800027f9ffbfffacc9a7d5cc99ff7906027e7f3fdfffbc90e000f7e0000007f9ff9ffdffefffdfadaa8f531f49700ba00027fcffcffeffff7cc8747faf433ff7f987fa9293f9fe7fcffdfffddadac8f0001f7f2001000ff3ff3ff9ffeffffbf6db6b1ea63d497805e00009ff9ffbfffde64d3ff6feb7e61cff00bf9fe7fcffdfffeeded663c0007bd0010017f3fe7fe7ff3ffbfffdeddbaeb8f08f820007f7fffb48217bffff5a600000bdffff5100000738000000000,38⟩,
  ⟨⟨[0,0,1,3,5,7,11,21],⟨[0,1,2],[]⟩⟩,[(547,.height 5),(547,.height 6),(2035,.height 7),(45384,.vote 0 1),(17833,.vote 3 4),(14205,.vote 4 5),(11743,.vote 5 6),(7706,.vote 6 7)],0x1000000037ad63301000000037ad63301000000032150b80100000002c7cb3d01000000026e45c201000000025e9f6901000000020519ee0100000001bb3acc01000000018c47c1010000000142689f0100000001520ef80100000001082fd6010000000146c93a0100000000fcea180100000000b30af60100000000aeaa5b010000000074719201000000008cd92101000000006d8c6f01000000005de61601000000002ef30b01000000001f4cb201000000001f4cb201000000000000000,0x383fc1ff873ffc3e7ff87f3ffc3fcfff0fffbe7f0024803fcffcffff1000600446480a38000000fcff9ffcfff3ffe7ffe3c121c000f3fe0000022110100000033ff0090800001a000000000000100000,26⟩,
  ⟨⟨[0,0,1,3,5,7,11,23],⟨[0,1,2],[]⟩⟩,[(698,.height 5),(698,.height 6),(1900,.height 7),(46412,.vote 0 1),(17799,.vote 3 4),(14099,.vote 4 5),(11417,.vote 5 6),(6977,.vote 6 7)],0x10000000395790c010000000395790c0100000003372c6c0100000002d8dfcc01000000027a932c0100000002669ade0100000002084e3e0100000001bdf9ec0100000001821102010000000137bcb001000000014bb4fe01000000010160ac01000000015141e4010000000106ed920100000000b9d2cd0100000000a3140c01000000006cb80801000000008bca22010000000077d1d401000000003be8ea010000000027f09c010000000027f09c01000000000000000,0x12400008c9010c0000012180000442210000001908000300000000010000,8⟩,
  ⟨⟨[0,0,1,3,5,7,11,31],⟨[0,1,2],[3]⟩⟩,[(28934,.vote 0 1),(22066,.vote 3 4),(19467,.vote 4 5),(14629,.vote 5 6),(6001,.vote 6 7),(1513,.both 5 6),(2820,.both 6 7),(4571,.late 3 8)],0x10000000513857a6100000004ca82ba5100000004912d5ec1000000040df77861000000038542602100000002cad1018100000002917ba5f100000002671e366100000001abcd2dd1000000015d6c4d61000000018590a751000000013d1dde2100000001dec4268100000001849064d100000001003d15e1000000009c38364100000000700d98810000000116f56ce1000000005d02ad21000000005cf012a1000000000000000,0x1200092109200080000600004800000000000000000040000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,3,5,7,11,31],⟨[0,1,2,3],[5]⟩⟩,[(48578,.vote 0 1),(14510,.vote 3 4),(13653,.vote 4 5),(10154,.vote 5 6),(4748,.vote 6 7),(16,.successor 4),(1441,.both 5 6),(2685,.both 6 7),(4216,.late 5 8)],0x100000004a75d64b1000000043151088100000003761a4e7100000003391960e100000002c8a13ae100000002537f3eb1000000022f876c810000000181bd92f1000000013a90d451000000015d1c5711000000011c7f6301000000017788dad10000000166cc67a100000000e91ed9f1000000008982bd910000000061fb3721000000010995c721000000005888f4c1000000005883dda1000000000000000,0x8809000020000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,11,31],⟨[0,1,2,3,5],[]⟩⟩,[(1006,.height 5),(1006,.height 6),(1006,.height 7),(64442,.vote 0 1),(15125,.vote 3 4),(8480,.vote 4 5),(6197,.vote 5 6),(2738,.vote 6 7)],0x100000002b2c3f001000000025c6b7201000000020612f40100000001e94aca010000000192f24c01000000015961f8010000000103097a0100000000c979260100000000e641500100000000acb0fc01000000011fd1a40100000000e6415001000000008fe8d2010000000056587e01000000003990540100000000acb0fc0100000000399054010000000039905401000000000000000,0x20104048080000,7⟩,
  ⟨⟨[0,0,1,3,5,7,11,39],⟨[0,1,2],[]⟩⟩,[(2461,.height 6),(3523,.height 7),(32049,.vote 0 1),(25175,.vote 3 4),(23784,.vote 4 5),(9653,.vote 5 6),(2293,.both 4 5),(1062,.successor 5)],0x100000005b34c2441000000060cff20a100000005802d52a1000000045ce3e44100000003d9b6de6100000002c00e4c110000000279a951210000000233406a21000000037bf2f6610000000279bbe33100000001d566040100000001600c830100000002299cac4100000001ecd88d6100000000d333e7210000000160165121000000008cd1ce0100000002335ad451000000016016512100000000d33ab501000000008cd1ce01000000008cd9a621000000000000000,0x3e0721c04871c0ce8f00200000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,11,47],⟨[0,1,2],[]⟩⟩,[(1893,.height 6),(2710,.height 7),(58362,.vote 0 1),(17176,.vote 3 4),(13078,.vote 4 5),(4201,.vote 5 6),(1763,.both 4 5),(817,.successor 5)],0x100000004628f67c100000004a78da261000000043b3c2461000000035b2ca5c100000002f6454ea10000000253cde8a1000000021da2171100000001b14e78e100000002bfff43a100000001e7657f51000000017b1d3901000000010ecbbb0100000001a9e6adc1000000017b2815a100000000a282bde1000000010ec40c91000000006c517e01000000010ec40c91000000006c517e01000000006c4b58e1000000000000000,0x304c80300018a0000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,11,55],⟨[0,1,2],[]⟩⟩,[(2371,.height 6),(2382,.height 7),(42460,.vote 0 1),(22380,.vote 3 4),(22141,.vote 4 5),(8259,.vote 5 6),(6,.slope 6 7)],0x100000004c707b40100000004c707b401000000043f0bb10100000003b70fae01000000032f13ab0100000002eb19530100000002631d5001000000021f1ba5010000000263e3110100000001c4fc5b0100000001c4b7ff010000000153882a810000000197de10010000000153e3b80100000000cbef080100000000cbef08010000000087f4b00100000000cc0501010000000088035601000000000000000,0xe04c00600070000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,11,63],⟨[0,1,2],[]⟩⟩,[(683,.height 6),(3396,.height 7),(60218,.vote 0 1),(17094,.vote 3 4),(15306,.vote 4 5),(1946,.vote 5 6),(1357,.slope 6 7)],0x1000000035837e501000000035837e50100000002e3846801000000026ed0eb0100000001fa1d6e0100000001fa1d6e01000000018569f1010000000110b6740100000001fa1d6e010000000110b674010000000110b67401000000009c02f701000000015e047e010000000123ae690100000000af023f0100000000af023f010000000074ac2a010000000074bad001000000000000000,0xe0400000000e10000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,11,75],⟨[0,1,2],[]⟩⟩,[(12806,.height 7),(17982,.vote 3 4),(23779,.vote 4 5),(18769,.vote 5 6),(3761,.successor 3),(5642,.both 4 5),(10511,.both 5 6),(6750,.successor 6)],0x10000000e2cbb13610000000dc8e689510000000cdc395d810000000a78c2696100000008cc96e4a100000005a9881b81000000056a236fd100000004bcec3d6100000006c4c4f7f100000004832fc3d100000002b511f7310000000207d296610000000827d8665100000006c4b841e1000000036255d6c100000003625dec51000000015a86f001000000050e8a0711000000040fa61181000000015a8a88a1000000015a910041000000000000000,0x36ca490200000,6⟩,
  ⟨⟨[0,0,1,3,5,7,11,79],⟨[0,1,2],[]⟩⟩,[(12687,.height 7),(18027,.vote 3 4),(24109,.vote 4 5),(18876,.vote 5 6),(3697,.successor 3),(5579,.both 4 5),(10395,.both 5 6),(6630,.successor 6)],0x10000000e068384210000000da513f2b10000000cb9bb29a10000000a5d03842100000008b595e801000000059cc7d4d1000000055cc834b100000004b1702c8100000006b36c3a910000000478e9800100000002af5544f10000000203fcc2e1000000085fdce96100000006b67d7e31000000035dacc9b1000000035d99e1d1000000015a95960100000004043535610000000156c171c10000000156b251e1000000000000000,0x6ca490200000,6⟩,
  ⟨⟨[0,0,1,3,5,7,11,95],⟨[0,1,2],[]⟩⟩,[(11454,.height 7),(14432,.vote 3 4),(36290,.vote 4 5),(24473,.vote 5 6),(2389,.successor 3),(6676,.both 5 6),(4287,.successor 6)],0x10000000d658fb9810000000cf8f2b0c10000000c03a28a010000000a4d75678100000008cf746f81000000075daea88100000006685e81c1000000059b4aee8100000004ce464e2100000003342cf42100000003343067410000000267216d8100000007e65d2d01000000066859e841000000040139a1210000000267260701000000019a195a01000000019a14c081000000000000000,0x548c90080000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,11,111],⟨[0,1,2],[]⟩⟩,[(11833,.height 7),(21649,.vote 3 4),(22326,.vote 4 5),(32431,.vote 5 6),(6983,.both 4 5),(2133,.successor 5),(2646,.slope 1 2)],0x10000000ab5cddec10000000d4e2d3ce10000000ba1408ce100000008a81eacc100000008475fd62100000006b9f22e8100000005e37dac3100000004ed7f1f61000000095ce4c221000000067cfa9511000000045613b00100000003408ec401000000067d14d4c1000000061c55fe2100000002c275476100000004cdf8c031000000022b09d80100000001acf05b61000000000000000,0x22080400000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,3,5,7,11,127],⟨[0,1,2],[]⟩⟩,[(11727,.height 7),(15304,.vote 3 4),(33971,.vote 4 5),(38998,.vote 5 6)],0x10000000d1b1f22010000000d1b1f22010000000bcb9c05010000000a7c18e801000000092c95cb01000000092c95cb0100000007dd12ae01000000068d8f910100000007dd12ae01000000053e0c7401000000053e0c740100000003ee89570100000007dd12ae01000000068d8f910100000003ee89570100000003ee895701000000029f063a01000000000000000,0x2000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,15,3],⟨[0,1,2],[]⟩⟩,[(6924,.height 7),(40244,.vote 0 1),(12100,.vote 3 4),(11607,.vote 4 5),(9006,.vote 5 6),(9373,.vote 6 7),(141,.successor 3),(2056,.both 4 5),(3830,.both 5 6),(4717,.nested 6 7)],0x100000007919043c100000007803058e100000006e7eb0f8100000005b9d2e24100000004eec6d84100000003cd1f93410000000373ffb06100000002f5a9e141000000037406406100000002776b255100000001f9264621000000017ad7b741000000027761c0a1000000013bafd071000000013bb8e0c1000000007e491a0100000004dafe34c100000004707d8d81000000038189ed4100000002f5a2704100000001b9ffd561000000017ace934100000001f92a85a1000000013bb4645100000000bd6f8521000000007e458341000000017ad1e681000000007e438cc1000000007e4acd01000000000000000,0x48240004000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,15,5],⟨[0,1,2],[]⟩⟩,[(6677,.height 7),(20292,.vote 3 4),(22096,.vote 4 5),(19639,.vote 5 6),(26777,.vote 6 7),(867,.both 4 5),(1615,.both 5 6),(2037,.nested 6 7)],0x1000000079e110d0100000007ed791631000000072344d2a10000000620016f010000000579fbc101000000050eb02851000000045f1cb93100000003c9e7e10100000003a57b1f8100000002eedaa48100000002eb155071000000024f15a9e100000002138c44310000000173fb5a8100000001740411c1000000010980c001000000023934f63100000001f3c112a10000000153f8c10100000000e8ad285100000000bdda193100000000ad65a10100000000d87796a1000000008dab47710000000053537071000000003c1429e1000000009fbc436100000000353d4d41000000003541a8e1000000000000000,0xfbce671862900038900e2348000000000000000001000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,15,7],⟨[0,1,2],[]⟩⟩,[(3745,.height 7),(48185,.vote 0 1),(18430,.vote 3 4),(10784,.vote 4 5),(8007,.vote 5 6),(5145,.vote 6 7),(1094,.both 4 5),(2039,.both 5 6),(2571,.nested 6 7)],0x100000003dba9af41000000041b1b881100000003c6a3a10100000003055f494100000002b9cae7a1000000020d92f04100000001dab4aa1100000001a45edee100000001daa77841000000015aafb00100000001110f327100000000d22617e1000000015018870100000000a80884e100000000a7f8a73100000000432d44010000000276c14d0100000001ad15d7a100000000ef963c1100000000dad712e100000001111e2cd100000000b2be860100000000691e0871000000004bcb8fe100000000c9b3280100000000433ff32100000000433341c1000000000000000,0x64012012481240000014000010000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,3,5,7,15,11],⟨[0,1,2],[]⟩⟩,[(126926,.height 7),(2180292,.vote 0 1),(909272,.vote 3 4),(613287,.vote 4 5),(570384,.vote 5 6),(560475,.vote 6 7),(7714,.both 4 5),(14372,.both 5 6),(17278,.nested 6 7)],0x100000097d08314010000009810ecd30100000089ffc3ea410000007b71bf80010000006d23abdd4100000066fefdeca100000059dac0b7810000004f13f820c10000004552f1fb21000000386ba201410000003ed88011c100000032de1bcb8100000021c35febc10000001c35d4b3810000001c35caae8100000018821be0010000000d284210010000000b1b3c5d41000000058da480c100000004a0aa4f7100000001d9e40b81000000058d903ac100000001d9dc69c100000001d9d76741000000000000000,0x3efeffd7f7f9fc5926b87824001fbf913e6640fa42278005fff8fc10000001f7fbfefffedb541ebc3339490000feff7fefffdb243a9e93fdfc8104f3f3fdff7fffeea52399c0dffc001800fcffbff7ffbffdfffdeeeebac7af0cce480007f3fe7ff7ff7fffddb54759f49ff7ff91009f3f9ff3ff3ffbffdffff7ddaf79cf39c0efff800f000fcff3ff7ffbffefffbfffdf77bd79e3d7999c80007f9ff3ff3ffbfffeed51a21fe017cfcff3fe7fe7ff7ffff7dbaf3ce660dff0000037cfe7fcffcfff3ffcfff9fff7fffdfdef5fbf3e79ce00379f3f7fffed6401a677ffffdaef400001a677ffffb5dd00000e640000000000,47⟩,
  ⟨⟨[0,0,1,3,5,7,15,15],⟨[0,1,2],[3]⟩⟩,[(29979,.vote 0 1),(20120,.vote 3 4),(15264,.vote 4 5),(12605,.vote 5 6),(9714,.vote 6 7),(1344,.both 4 5),(2504,.both 5 6),(3010,.nested 6 7),(5460,.late 3 8)],0x100000005cefcdb8100000005b157f101000000056e531b0100000004969063810000000420109e0100000002ba24d30100000002a0674101000000029c37390100000002aac76d01000000022cd99d0100000001a4b34c01000000016aec5c0100000001e4d4f18100000001166fcf4100000001166f0101000000008c30ac0100000001ef4dee0100000000f7a5350100000000ce5fef0100000000528b040100000000f7ace20100000000528f2d0100000000528e8801000000000000000,0x22100000000002209000020000008800000000008000,7⟩,
  ⟨⟨[0,0,1,3,5,7,15,15],⟨[0,1,2,3],[5]⟩⟩,[(51260,.vote 0 1),(14868,.vote 3 4),(9853,.vote 4 5),(7398,.vote 5 6),(4778,.vote 6 7),(1407,.both 4 5),(2622,.both 5 6),(3152,.nested 6 7),(4663,.late 5 8)],0x100000005021c73010000000482371e610000000376c70921000000036088bae10000000241a2ddf100000001ecf424810000000206bc5ea10000000224fcbf6100000001b03d0ae10000000121b2f76100000001035d38c100000001b0470a4100000000d828e16100000000d81bc071000000005675ca010000000206b192e100000001035b00a100000000d81691e1000000005671a4c100000001035ca4a1000000005677b72100000000566d3661000000000000000,0x90a00020000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,15,15],⟨[0,1,2,3,5],[]⟩⟩,[(2259,.height 7),(65241,.vote 0 1),(15809,.vote 3 4),(6249,.vote 4 5),(4535,.vote 5 6),(2427,.vote 6 7),(682,.both 4 5),(1270,.both 5 6),(1527,.nested 6 7)],0x1000000022f27df4100000001d050e0c100000001a2d121010000000117d3032100000000eecf8a2100000000fb4afc81000000010a0a65d100000000d17158a1000000008c5d5021000000007da95c4100000000d15c45510000000068acf9010000000068b8f7510000000029e2a80100000000fb468101000000007da304810000000068bab4a10000000029e40c41000000007d9a5c410000000029daec010000000029e48441000000000000000,0x240120000124604651c0a66a70d4e68e1b53c1f8000000,15⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,3,5,7,15,21],⟨[0,1,2],[3]⟩⟩,[(26453,.vote 0 1),(22060,.vote 3 4),(20235,.vote 4 5),(13543,.vote 5 6),(6233,.vote 6 7),(364,.both 3 4),(1858,.both 5 6),(3462,.both 6 7),(5794,.late 3 8)],0x100000006416c4de1000000060812cc2100000005bf46388100000004f45b5a610000000468dcee4100000003ef3607a100000003957bb0e100000003126fbe81000000021291d7a100000001a06fc2e1000000021d36e061000000019a27088100000001d976e2810000000147a8fb4100000000bc23ce610000000093ff8dc1000000019f37d0a1000000018f7d40c1000000015671154100000000ab37fe01000000007227ed010000000072213b41000000000000000,0x3800200000081090010080000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,15,21],⟨[0,1,2,3],[5]⟩⟩,[(51080,.vote 0 1),(15147,.vote 3 4),(12686,.vote 4 5),(8505,.vote 5 6),(4590,.vote 6 7),(254,.both 3 4),(119,.successor 4),(1294,.both 5 6),(2410,.both 6 7),(3915,.late 5 8)],0x100000004482ae4e100000003d779984100000003072ef9a100000002e911a80100000002c4dc1101000000024f2cf0a100000001faaff181000000016a8cf441000000011b1402a10000000156c958e100000001025293810000000142e543c100000000d32933c1000000007c2e92e10000000059717c41000000015f16200100000001161fbdc100000000ee5b7cc100000000772da241000000004f6f9b01000000004f7c46c1000000000000000,0xdc010000000080020000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,15,21],⟨[0,1,2,3,5],[]⟩⟩,[(888,.height 5),(888,.height 6),(888,.height 7),(62517,.vote 0 1),(17284,.vote 3 4),(8965,.vote 4 5),(5719,.vote 5 6),(2851,.vote 6 7)],0x10000000261bdc001000000021586080100000001c94e500100000001afe668010000000163aeb0010000000130dee00100000000e4a7280100000000b1d7580100000000cb3f400100000000986f700100000000cb3f4001000000007f078801000000004c37b8010000000032cfd00100000000e4a7280100000000b1d7580100000000986f7001000000004c37b8010000000032cfd0010000000032cfd001000000000000000,0x8f09f873cf5e7cf5f3f0f9f3e79f3fc1021c0f84f867c39f3f1e0000679fc43c004100000,17⟩,
  ⟨⟨[0,0,1,3,5,7,15,23],⟨[0,1,2],[]⟩⟩,[(250,.height 5),(250,.height 6),(2280,.height 7),(48074,.vote 0 1),(18618,.vote 3 4),(12775,.vote 4 5),(9985,.vote 5 6),(7768,.vote 6 7)],0x1000000033ffc4801000000033ffc480100000002f072f40100000002a0e9a0010000000251604c01000000024a393e0100000001faafea0100000001b24da401000000019cd87a010000000154763401000000015b9d420100000001133afc0100000000e774ee01000000009f12a80100000000c3b1a80100000000827670010000000032116201000000002aea54010000000015752a01000000000e4e1c01000000000e4e1c01000000000000000,0xa681800014890b8015250b01804000028e48400054d242d288c061000000a392000014c41a50546000100a300000020000,10⟩,
  ⟨⟨[0,0,1,3,5,7,15,31],⟨[0,1,2],[3]⟩⟩,[(30070,.vote 0 1),(20644,.vote 3 4),(19449,.vote 4 5),(15458,.vote 5 6),(7590,.vote 6 7),(912,.both 5 6),(1699,.both 6 7),(4178,.late 3 8)],0x100000004c41be1d1000000048d36b3810000000457d1bf4100000003d50ab5d10000000364eaa94100000002deada90100000002a948b4c10000000267086a6100000001f6291ce1000000019e35cb5100000001b6619ec1000000016200eca10000000164660f71000000010045039100000000d858d6710000000094feb8e100000000a80c3fc10000000038037ae10000000038054a01000000000000000,0x8108000952432a48040200101800024800000482000000000000004000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,15,31],⟨[0,1,2,3],[5]⟩⟩,[(49001,.vote 0 1),(15391,.vote 3 4),(14099,.vote 4 5),(10458,.vote 5 6),(4880,.vote 6 7),(975,.both 5 6),(1817,.both 6 7),(3379,.late 5 8)],0x100000003cc0ec9d1000000036d6f200100000002cccc64d100000002a7fc4fa1000000025d1f0ea100000001fe7f64d100000001d6cb7641000000015e18b7d1000000011f30505100000001390c947100000000fdf65241000000011f9d5c4100000000c42366c10000000089e36f5100000000610526a100000000b3bc0261000000003bec0501000000003be3f861000000000000000,0x104804800092100008000600100000000000000000002,7⟩,
  ⟨⟨[0,0,1,3,5,7,15,31],⟨[0,1,2,3,5],[]⟩⟩,[(810,.height 5),(810,.height 6),(810,.height 7),(64312,.vote 0 1),(16005,.vote 3 4),(8473,.vote 4 5),(6616,.vote 5 6),(2165,.vote 6 7)],0x1000000022c2ed00100000001e6a8f60100000001a1231c010000000189f67e01000000014470a401000000011617680100000000d0918e0100000000a238520100000000b964f001000000008b0bb40100000000b964f0010000000073df1601000000004585da01000000002e593c01000000008b0bb401000000002e593c01000000002e593c01000000000000000,0x501204466d47c213020000,11⟩,
  ⟨⟨[0,0,1,3,5,7,15,39],⟨[0,1,2],[]⟩⟩,[(2526,.height 6),(3616,.height 7),(32460,.vote 0 1),(25089,.vote 3 4),(23817,.vote 4 5),(9049,.vote 5 6),(2353,.both 4 5),(1090,.successor 5)],0x100000005d9da8d410000000635e97e2100000005a55f8a21000000047a67d94100000003f3c346e100000002d2b15dd1000000028a6bfda100000002422703a10000000393674ee1000000028a6b977100000001e1cbd801000000016958e20100000001f9e070e100000000d8ce21a1000000016957e281000000009089f401000000024225d111000000016957e28100000000d8ceee01000000009089f40100000000908927a1000000000000000,0xf1c8e21927086743c00000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,3,5,7,15,47],⟨[0,1,2],[]⟩⟩,[(1320,.height 6),(3019,.height 7),(44664,.vote 0 1),(23829,.vote 3 4),(18236,.vote 4 5),(6035,.vote 5 6),(1662,.both 4 5),(770,.successor 5),(464,.slope 6 7)],0x100000003dfc351810000000420cad7c100000003baaeb4c100000002e77bbf8100000002885d054100000001ef38a09100000001bc280bf100000001560b55c1000000027677b8c100000001aa46fc21000000014432628100000000de163f810000000165745d410000000099377dc100000000ff493771000000006623760100000000ff36e7f1000000006614d0010000000066171cc1000000000000000,0xf198e32382c64380100000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,15,55],⟨[0,1,2],[]⟩⟩,[(2293,.height 6),(2293,.height 7),(44333,.vote 0 1),(21610,.vote 3 4),(21637,.vote 4 5),(7833,.vote 5 6)],0x1000000049cdbce01000000049cdbce010000000419a6f001000000039672120100000003133d340100000002d1a2c501000000024e6de701000000020cd37801000000024e6de70100000001b55ae40100000001b55ae4010000000148042b010000000148042b0100000000c4cf4d0100000000c4cf4d01000000008334de0100000000c4cf4d01000000008334de01000000000000000,0x3898018018000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,15,63],⟨[0,1,2],[]⟩⟩,[(440,.height 6),(3402,.height 7),(53795,.vote 0 1),(20631,.vote 3 4),(16726,.vote 4 5),(3525,.vote 5 6),(1481,.slope 6 7)],0x100000003096cff0100000003096cff01000000029b815901000000022d95b30100000001bfaa0d0100000001bfaa0d010000000151be670100000000e3d2c10100000001bfaa0d0100000000e3d2c10100000000e3d2c1010000000075e71b010000000112cd1f0100000000a4e1790100000000a4e17901000000006deba601000000006deba601000000000000000,0xe100300000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,15,79],⟨[0,1,2],[]⟩⟩,[(11151,.height 7),(20383,.vote 3 4),(28840,.vote 4 5),(23347,.vote 5 6),(1509,.successor 3),(4311,.both 4 5),(8032,.both 5 6),(2427,.successor 6)],0x10000000a9d5227c10000000b4bd214e10000000a48d9d4e100000007c8e8efc1000000072e65ea2100000005170303b100000004987236610000000413fb7d6100000005a139e121000000040eea61110000000286cd310100000002025ff601000000065111f62100000003bb0646b100000003baffd4b100000001f330f801000000031a7700210000000108d40d610000000108cee561000000000000000,0x1a5248040000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,15,95],⟨[0,1,2],[]⟩⟩,[(9217,.height 7),(17713,.vote 3 4),(37862,.vote 4 5),(24463,.vote 5 6),(1922,.successor 3),(5372,.both 5 6),(3450,.successor 6)],0x100000009ebdd96010000000a7075de4100000009ab0b9a01000000076e7ca401000000071712d68100000005ed6446810000000527fa024100000004830dbd8100000003ddfec8c100000002940a7ee10000000294013ec100000001ef08a4810000000527f05ec10000000338f6f46100000001eefc4f010000000149fd8a010000000149fb3981000000000000000,0x165415008000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,15,111],⟨[0,1,2],[]⟩⟩,[(10567,.height 7),(21246,.vote 3 4),(30889,.vote 4 5),(28791,.vote 5 6),(5842,.both 4 5),(1117,.successor 5),(1547,.slope 1 2)],0x10000000a010f74810000000b943eb4410000000a2d5bb44100000007fcee8c81000000075fa7a9c100000006264f0cf10000000572d90f910000000491f39f41000000086e0587c100000005f99f35e10000000439777801000000032b199a010000000542ebedc1000000027537e34100000004647b3191000000021cbbbc010000000166da0541000000000000000,0x46080100000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,15,127],⟨[0,1,2],[]⟩⟩,[(9410,.height 7),(19660,.vote 3 4),(35954,.vote 4 5),(34976,.vote 5 6)],0x10000000a8438fc010000000a8438fc0100000009770016010000000869c73001000000075c8e4a01000000075c8e4a01000000064f55640100000005421c7e01000000064f5564010000000434e398010000000434e398010000000327aab20100000005421c7e010000000327aab2010000000327aab201000000021a71cc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,21,3],⟨[0,1,2],[]⟩⟩,[(3494,.height 5),(11894,.height 7),(30234,.vote 3 4),(429,.vote 5 6),(44184,.vote 6 7),(3255,.both 3 4),(1508,.successor 4),(5002,.wait 6 7 7)],0x10000000c490ba1010000000cb6797f610000000ae07fee2100000008cce9628100000007965964710000000a3aeb4fe10000000885bd8911000000062341fa41000000087e0709610000000548eec1210000000610dd48710000000412596f010000000641a010e100000004cf9f185100000003086c6be1000000030870dc9100000001a535e58100000004e1991841000000044ba85821000000030aacbf4100000002a6b7b3f100000003961bd89100000002063b3c8100000002bbca6621000000012be8036100000001f3d68ab100000000c7eda40100000001f3d68ab100000000c7eda40100000000c7f13161000000000000000,0x1800e060f84e070400000000000,8⟩,
  ⟨⟨[0,0,1,3,5,7,21,5],⟨[0,1,2],[]⟩⟩,[(20905,.height 7),(26940,.vote 3 4),(21547,.vote 6 7),(6802,.both 3 4),(3401,.successor 4),(6802,.both 5 6),(13603,.nested 6 7)],0x10000000fd3290581000000128b7cd6010000000f811842610000000b0a5bfe410000000a56137bc10000000f0c96bfe10000000c3d8eb8610000000829059fc10000000b6c93bda100000006872eeea10000000829059fc100000004e56595c100000009565608d1000000075832adc100000004148e419100000004148e419100000001a1d2e4010000000b3347d40100000008f9ccb26100000005709acfc1000000095634a1e10000000758160c6100000004147665c100000005b6319fa100000002729fb4a100000004147665c100000001a1bfcdc1000000057d2883e100000004148d492100000001a1d21d4100000001a1d21d41000000000000000,0x401402000,5⟩,
  ⟨⟨[0,0,1,3,5,7,21,7],⟨[0,1,2],[]⟩⟩,[(2623,.height 5),(3755,.height 6),(8757,.height 7),(31231,.vote 3 4),(2575,.vote 5 6),(47485,.vote 6 7),(2443,.both 3 4),(1132,.successor 4)],0x10000000c78f86a410000000cdf42b2810000000b0ddba1810000000962d78b41000000081d3eb7310000000aa8d40ac100000008d7a74a1100000006ca6dd78100000008e7213fa100000005c5dd67e1000000064270d3a100000004803f9601000000061ec43fc100000004986cb6b1000000032142120100000003213531c100000001f5145e0100000003398a2981000000020d6066c100000002ee6a35d100000001c2448e01000000020d59f6a100000000e12a7ce100000001773114d1000000009616da0100000001773114d1000000009616da0100000000961069e1000000000000000,0xc01070983e170382000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,3,5,7,21,11],⟨[0,1,2],[]⟩⟩,[(1572,.height 5),(1572,.height 6),(1572,.height 7),(61736,.vote 0 1),(24455,.vote 3 4),(1790,.vote 4 5),(7304,.vote 6 7)],0x10000000401ad3e010000000401ad3e01000000037ac03a0100000002f3d33601000000026ce632010000000266a9840100000001eeba640100000001c1c0b801000000021bb410010000000167cd6001000000013ad3b401000000010dda08010000000185c92801000000012bd5d00100000000e0e05c010000000086ed04010000000059f3580100000001b8ff8201000000015f0c2a0100000000e0e05c010000000086ed04010000000059f358010000000059f35801000000000000000,0x8a0c020000000420000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,21,15],⟨[0,1,2],[]⟩⟩,[(1430,.height 5),(1430,.height 6),(1430,.height 7),(63852,.vote 0 1),(23375,.vote 3 4),(1579,.vote 4 5),(6904,.vote 6 7)],0x100000003a39da70100000003a39da7010000000328e0c10100000002ae23db01000000023366f501000000022f23a60100000001c209f601000000019920540100000001eaf3980100000001474d1001000000011e636e0100000000f579cc010000000162937c010000000110c0380100000000cc902a01000000007abce6010000000051d34401000000013ded290100000000cc902a01000000007abce6010000000051d344010000000051d34401000000000000000,0x85060100000000404420c0000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,21,21],⟨[0,1,2],[]⟩⟩,[(3800,.height 5),(7816,.height 7),(41576,.vote 0 1),(29287,.vote 3 4),(10942,.vote 6 7),(3540,.both 3 4),(3040,.nested 6 7)],0x100000007d4c62b0100000007fb7f6fe100000006af294fe100000005c6d264c100000004e735b10100000008a93796f100000007065744c100000004cace800100000004e7387981000000030a35888100000004cad1faa100000002fc01f001000000054e73d6f1000000042641c4c1000000026567400100000002656abaa1000000011148f00100000004ecb84ef100000003d27c74c1000000021f982801000000021f9ba2a100000000d970100100000002ea29b661000000021f9ba2a100000000d970100100000000d972d881000000000000000,0x40430d0620c0000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,21,23],⟨[0,1,2],[]⟩⟩,[(46,.height 5),(46,.height 6),(4075,.height 7),(57874,.vote 0 1),(27089,.vote 3 4),(1727,.vote 5 6),(9099,.vote 6 7),(43,.both 3 4)],0x100000004243af8410000000424b3940100000003ad7b8f01000000035bf137f100000002e60b49e100000002f1357f41000000027a58e51100000002711adb010000000334c4eaa100000002489a1ce100000001dce721a100000001d4fa9801000000016c14cc4100000000f509e63100000000ee700a0100000000ee74bdc100000000e92c6201000000000d2c14510000000007e57c0100000000069782510000000002a1d40100000000069782510000000002a1d4010000000002a42de1000000000000000,0x4040000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,21,31],⟨[0,1,2],[]⟩⟩,[(1805,.height 5),(3013,.height 6),(2409,.height 7),(56095,.vote 0 1),(31776,.vote 3 4),(4299,.vote 6 7),(604,.slope 5 6)],0x1000000054b778301000000053ffad681000000047136b581000000041afa4b01000000034c362a01000000037455290100000002caf0e701000000028604dc01000000033b108401000000022760580100000001e2744d01000000019d8842010000000255530a0100000001cb7af40100000001589c370100000000cec421010000000089d81601000000012d68a5010000000089d816010000000089d81601000000000000000,0x4043108c00000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,21,39],⟨[0,1,2],[]⟩⟩,[(128,.height 6),(12140,.height 7),(35022,.vote 3 4),(45650,.vote 4 5),(6996,.vote 6 7),(64,.both 3 4)],0x10000000c46d640010000000c49125c010000000aea14d8010000000988965001000000082b900001000000072233670100000005d879580100000005ccae20010000000526724401000000051aa70c0100000004a38a28010000000499b624010000000578d66001000000041bd010010000000411fc0c0100000002be84d80100000002b6a80801000000000f74b801000000000797e801000000000e11c20100000000075300010000000003ee6801000000000000000,0x10d30000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,21,47],⟨[0,1,2],[]⟩⟩,[(3044,.height 6),(6035,.height 7),(30721,.vote 0 1),(33233,.vote 3 4),(25471,.vote 4 5),(1496,.slope 6 7)],0x1000000079c196101000000079c196101000000069858cc0100000005949837010000000490d7a2010000000490d04f0100000003f9f588c1000000031a7f1d0100000003baec730100000002b72bde01000000031a7f1d01000000021e60e08100000002894f25010000000207728401000000018595e301000000018595e3010000000103b942010000000185abdc010000000103c7e801000000000000000,0xa94310000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,21,55],⟨[0,1,2],[]⟩⟩,[(4949,.height 6),(4949,.height 7),(50122,.vote 0 1),(27474,.vote 3 4),(7896,.vote 4 5),(4610,.both 3 4)],0x100000006dd4889e1000000077e424ac10000000663132cc1000000049386e6a10000000405ee22410000000778743b810000000615801f9100000003aff264010000000547e40ec100000002eabf044100000004fa5066e100000002c3f5cb0100000004b7b9454100000003afeec3e100000001a8c6ad0100000002c3f2c591000000011b2f1e0100000002c3f2c591000000011b2f1e01000000011b2cb341000000000000000,0x601018000,6⟩,
  ⟨⟨[0,0,1,3,5,7,21,63],⟨[0,1,2],[]⟩⟩,[(4504,.height 6),(4504,.height 7),(44657,.vote 0 1),(31892,.vote 3 4),(14442,.vote 4 5)],0x1000000078ce83801000000078ce83801000000068b2fa80100000005897718010000000487be88010000000487be88010000000406e24001000000035b11e0010000000589771801000000038605f801000000035b11e00100000002844d680100000002844d68010000000203712001000000018294d801000000018294d8010000000101b890010000000101b89001000000000000000,0x1402000,5⟩,
  ⟨⟨[0,0,1,3,5,7,21,85],⟨[0,1,2],[]⟩⟩,[(33874,.height 7),(32251,.vote 3 4),(13550,.both 3 4),(6775,.successor 4),(13550,.both 5 6)],0x100000017b73e38610000001a193d56c100000015aac18b210000001074c9d0e10000000f2a22b8a100000018791b2061000000140a9f54c10000000d8a0082410000000f2a22b8a100000008a98b39210000000d8a00824100000007096902c100000018901f1821000000151c66fa410000000d87434e710000000d87434e710000000792492c010000000aef2944210000000820cfaee100000003405312c100000003405312c1000000000000000,0x200404000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,3,5,7,21,87],⟨[0,1,2],[]⟩⟩,[(33704,.height 7),(32592,.vote 3 4),(13482,.both 3 4),(6741,.successor 4),(13482,.both 5 6)],0x10000001798c60f2100000019f7b58041000000158eeb3d61000000105fa54aa10000000f16a707e10000001859a9f12100000013f0dfae410000000d789b78c10000000f16a707e1000000089e6a25610000000d789b78c100000007005e96410000001b904de081000000150147b4c10000000d75e1e1510000000d75e1e15100000007888ef00100000008165e6aa1000000033c25c441000000033c25c441000000000000000,0x400808000,5⟩,
  ⟨⟨[0,0,1,3,5,7,21,95],⟨[0,1,2],[]⟩⟩,[(20406,.height 7),(56237,.vote 3 4),(23232,.vote 5 6),(125,.both 5 6)],0x100000012334151510000001232b3f1e10000000feb253a710000000fec8a0e210000000da4fb56b10000000fef82a1210000000da7b09f210000000b6186bb610000000d9d4db3910000000914d0bd910000000916ff70e100000006d0d58d210000000935ca5c4100000006eaa81dd1000000049eff4a4100000006d7760601000000048fa404010000000007ada321000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,21,119],⟨[0,1,2],[]⟩⟩,[(27129,.height 7),(72769,.vote 3 4),(102,.both 3 4)],0x1000000183852a441000000183ba5fd9100000015337b429100000012278f5c810000000f22869c610000000f3e4363c10000000c3376cd410000000c20aaec01000000122c73b3410000000c1b4299c100000009282a176100000009188031010000000c3308fb8100000009282a17610000000918803101000000061cdd61810000000610557601000000000643f5c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,7,21,127],⟨[0,1,2],[]⟩⟩,[(25604,.height 7),(74396,.vote 3 4)],0x100000016e44a600100000016e44a60010000001407c11401000000112b37c8010000000e4eae7c01000000112b37c8010000000e4eae7c010000000b72253001000000112b37c8010000000b722530010000000b7225300100000008959be4010000000e4eae7c010000000b7225300100000008959be40100000008959be40100000005b9129801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,7,23,3],⟨[0,1,2],[]⟩⟩,[(17519,.height 7),(30122,.vote 3 4),(26709,.vote 6 7),(5700,.both 3 4),(2850,.successor 4),(5700,.both 5 6),(11400,.nested 6 7)],0x10000000e892930010000000ee77979810000000cfe3cf7c100000009e3aa338100000008a97e39010000000c133daa810000000a41fa1f4100000006d6a71d410000000992e9f5c10000000578860ec100000006d6a71d41000000041a64a281000000062795da81000000036b538ea1000000036b538ea1000000015e21ca0100000008619123010000000785b5cfc1000000051a33f081000000048f18db01000000062794c141000000036b52a44100000004c973b2c1000000020d3195c1000000036b52a441000000015e210e81000000036b52a441000000015e210e81000000015e210e81000000000000000,0x208111000400000,5⟩,
  ⟨⟨[0,0,1,3,5,7,23,5],⟨[0,1,2],[]⟩⟩,[(20430,.height 7),(27922,.vote 3 4),(21736,.vote 6 7),(6647,.both 3 4),(3324,.successor 4),(6647,.both 5 6),(13294,.nested 6 7)],0x10000000f7726b341000000121fb8e2610000000f2701a1910000000aca2e8fe10000000a19fd28c10000000ed30364210000000bf64805b100000007f986c7b10000000b2a3ae551000000066146df9100000007f986c7b100000004c8ebe661000000072d630c2100000003fcc7f7b100000003fcc7f7b100000001985340010000000af242426100000008c5b4a19100000005510368c1000000093de00421000000072d4e45b100000003fcb6a7b10000000595178551000000026476bf9100000003fcb6a7b1000000019845666100000003fcbfcf7100000001984cb96100000001984cb961000000000000000,0x200a1002000,5⟩,
  ⟨⟨[0,0,1,3,5,7,23,7],⟨[0,1,2],[]⟩⟩,[(15110,.height 7),(29901,.vote 3 4),(37384,.vote 6 7),(3912,.both 3 4),(1956,.successor 4),(3912,.both 5 6),(7824,.nested 6 7)],0x10000000c34c6f8010000000d555a43010000000bad47438100000008c3b92f010000000803b8d2010000000ab3b14501000000091c122a81000000066b04be8100000008fc39d781000000057ab82981000000066b04be8100000004321d9d0100000005424285010000000335825f410000000335825f4100000001a0e884010000000529a533810000000320ff46010000000439589e810000000258bf748100000003490c0981000000016872df810000000258bf748100000000f04c95010000000258bf748100000000f04c950100000000f04c9501000000000000000,0x1803020f130304000000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,23,11],⟨[0,1,2],[]⟩⟩,[(1732,.height 5),(1732,.height 6),(1732,.height 7),(59933,.vote 0 1),(24862,.vote 3 4),(2036,.vote 4 5),(7974,.vote 6 7)],0x1000000046be5a001000000046be5a00100000003d73cfc01000000034294580100000002adebb40100000002b5bda801000000022115040100000001ef8778010000000252a29001000000018c6c6001000000015aded4010000000129514801000000014a5a500100000000f7c3bc010000000094a8a40100000000631b180100000001e7b5840100000001849a6c0100000000f7c3bc010000000094a8a40100000000631b180100000000631b1801000000000000000,0x8114180040000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,23,15],⟨[0,1,2],[]⟩⟩,[(1617,.height 5),(1617,.height 6),(1617,.height 7),(61708,.vote 0 1),(23893,.vote 3 4),(1866,.vote 4 5),(7682,.vote 6 7)],0x1000000041fbeff01000000041fbeff010000000394f53601000000030a2b6d01000000027f61a4010000000287adaa0100000001fce3e10100000001cea09e01000000022b27240100000001721a18010000000143d6d501000000011593920100000001346b140100000000e7504f01000000008ac9c901000000005c8686010000000169ce120100000000e7504f01000000008ac9c901000000005c868601000000005c868601000000000000000,0x10114180400000100000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,23,21],⟨[0,1,2],[]⟩⟩,[(3276,.height 5),(7543,.height 7),(45111,.vote 0 1),(28001,.vote 3 4),(8621,.vote 6 7),(3520,.both 3 4),(3425,.nested 6 7),(503,.slope 5 6)],0x10000000715b301c1000000073c33b2410000000606aaf941000000051fa5cfc100000004563942c100000008173c6081000000066be5f6c10000000445a4d6e100000004563528c100000002a5c478c1000000046999eae100000002af75fd8100000003ea2295010000000234d663810000000234d1430100000000eba2440100000004de84728100000003a8ff2ac100000001f88f2ce1000000021c8440e100000000d8317581000000021c91fc8100000000d83c720100000000d8385801000000000000000,0x2021868310600000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,3,5,7,23,23],⟨[0,1,2],[]⟩⟩,[(2699,.height 5),(7358,.height 7),(48419,.vote 0 1),(26659,.vote 3 4),(6374,.vote 6 7),(3410,.both 3 4),(423,.successor 4),(3697,.nested 6 7),(961,.slope 5 6)],0x10000000698688b4100000006d9f3527100000005ae1d827100000004a722848100000003fc3c4921000000070d7c204100000005b9e821a100000003b44dcee1000000040b3bf88100000002684ece0100000003f915def1000000025c34838100000003ae8fb0e1000000020ba38381000000020baf241100000000d17bee010000000369c2c6a100000001c6d95861000000020ba1687100000000d170f181000000020b9cd49100000000d16d480100000000d1769541000000000000000,0x100861a0c0600000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,23,31],⟨[0,1,2],[]⟩⟩,[(1787,.height 5),(3170,.height 6),(2478,.height 7),(55427,.vote 0 1),(32077,.vote 3 4),(4370,.vote 6 7),(691,.slope 5 6)],0x100000005727dbf010000000566acd8010000000491f547010000000435e3f10100000003612c600100000003af38d80100000002da81470100000002939bdd010000000352e59701000000023741490100000001f0548c0100000001a96f220100000001d8a4180100000001627b120100000000d4b03e01000000008dcad401000000013120cb01000000008dd97a01000000008dcad401000000000000000,0x40862118000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,23,39],⟨[0,1,2],[]⟩⟩,[(3937,.height 6),(6869,.height 7),(33627,.vote 0 1),(25453,.vote 3 4),(23283,.vote 4 5),(3667,.both 3 4),(3165,.both 4 5)],0x1000000077a8f472100000008228a3ed100000006ed60bcd10000000500d026410000000449963cd1000000065ffa98e1000000052ad233e1000000035ebec65100000005a8b9531100000003bc41d10100000004f15c6c510000000304e7c501000000035eb453a100000001a5c780210000000304df101100000001890c1e01000000031475a1e10000000151ec93010000000233288a1100000000e146e60100000000e13feee1000000000000000,0x10c0b650820000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,23,47],⟨[0,1,2],[]⟩⟩,[(3169,.height 6),(6108,.height 7),(30442,.vote 0 1),(33314,.vote 3 4),(25497,.vote 4 5),(1470,.slope 6 7)],0x100000007c695d80100000007c695d80100000006bd2b110100000005b3c04a0100000004aa558301000000051bac6781000000041241a081000000032e9e7b0100000003d8227a0100000002ceb7b301000000032e9e7b01000000022e6670810000000212c6e801000000018e152e01000000018e152e010000000109637401000000018e2b27010000000109721a01000000000000000,0x54a31000000,7⟩,
  ⟨⟨[0,0,1,3,5,7,23,55],⟨[0,1,2],[]⟩⟩,[(5035,.height 6),(5035,.height 7),(49896,.vote 0 1),(27447,.vote 3 4),(7898,.vote 4 5),(4690,.both 3 4)],0x100000006fbd42ae1000000079f990ec1000000067f7e2cc100000004a7e4dda10000000417d5564100000007ccfb567100000006308ea31100000003c0599c01000000055f634ac100000002f7ba7441000000051072b5e100000002d043350100000003c05358e100000001b028530100000002d03dfd1100000001201ae20100000002d03dfd1100000001201ae201000000012016b541000000000000000,0x601018000,6⟩,
  ⟨⟨[0,0,1,3,5,7,23,63],⟨[0,1,2],[]⟩⟩,[(4680,.height 6),(4680,.height 7),(43677,.vote 0 1),(32052,.vote 3 4),(14912,.vote 4 5)],0x100000007d870280100000007d870280100000006cca5780100000005c0dac80100000004b5101801000000053af57001000000042f2ac001000000037ca3a00100000005c0dac80100000003a9456801000000037ca3a001000000029d7ab80100000002179560010000000191b008010000000191b00801000000010bcab001000000010bcab001000000000000000,0x280400,5⟩,
  ⟨⟨[0,0,1,3,5,7,23,87],⟨[0,1,2],[]⟩⟩,[(30446,.height 7),(39109,.vote 3 4),(12178,.both 3 4),(6089,.successor 4),(12178,.both 5 6)],0x10000001550efafa100000017752af9410000001379806ce10000000eca9ab7210000000da1609f6100000015cbe5f661000000120372fb410000000c2b532dc10000000da1609f6100000007c9397ee10000000c2b532dc100000006532c0d4100000012f95835c10000000c28ba35910000000c28ba359100000006ce225401000000074e1e992100000002ec0c3d4100000002ec0c3d41000000000000000,0x2008080000,5⟩,
  ⟨⟨[0,0,1,3,5,7,23,95],⟨[0,1,2],[]⟩⟩,[(19694,.height 7),(57067,.vote 3 4),(23134,.vote 5 6),(105,.both 5 6)],0x1000000119219ba110000001191a2f9410000000f5e6855910000000f5f9411a10000000d2c596df10000000f61a1e6e10000000d2e9fc9810000000afc90e1e10000000d25e64b5100000008c5020d5100000008c6d75c410000000694c874a100000006aa7954910000000473cc9941000000069a597e010000000466e6540100000000067322a1000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,23,119],⟨[0,1,2],[]⟩⟩,[(26636,.height 7),(73278,.vote 3 4),(86,.both 3 4)],0x100000017c8e5d64100000017cbb3a41100000014d1a3c01100000011d46976810000000edcfdc0610000000ef4701d610000000bf818a3410000000be83f900100000011d8895b410000000be3b063c100000008fb64916100000008ee2fac0100000008fb64916100000008ee2fac0100000005feb07f8100000005f41fc8010000000005485bc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,7,23,127],⟨[0,1,2],[]⟩⟩,[(30935,.height 7),(69065,.vote 3 4)],0x10000001ba875a8010000001ba875a801000000183366f30100000014be583e01000000114949890100000014be583e0100000011494989010000000dd43ad40100000014be583e010000000dd43ad4010000000dd43ad4010000000a5f2c1f010000000dd43ad4010000000a5f2c1f010000000a5f2c1f0100000006ea1d6a01000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,3,5,7,31,3],⟨[0,1,2],[]⟩⟩,[(13512,.height 7),(12592,.vote 0 1),(32498,.vote 3 4),(28266,.vote 6 7),(4052,.wait 5 6 5),(8198,.nested 6 7),(882,.slope 5 6)],0x10000000b948d51810000000b09905bc100000009cc7e45c1000000090e03c801000000075babb9010000000898bdcf01000000075babb90100000005b13b5901000000072058788100000004c03c338100000004c03c338100000003902e110100000002f82de9c1000000013011cc01000000063c3d3b81000000050c3715c100000004e5c57e0100000003cb76550100000003cb76550100000002b90edb0100000002f81a2e8100000001c80fb58100000001c80fb58100000001300a7901000000013012ef01000000000000000,0x60081800000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,31,5],⟨[0,1,2],[]⟩⟩,[(12710,.height 7),(42179,.vote 3 4),(35139,.vote 6 7),(3428,.wait 5 6 5),(6236,.nested 6 7),(308,.slope 5 6)],0x10000000adc0506010000000b33d00e4100000009a4c5dac100000008848ce501000000074eb79b8100000008ddc1cf01000000074eb79b8100000005cc9fb741000000075533f70100000004fa7ff90100000004fa7ff90100000003cd25fa0100000002f1465fc1000000017271fc0100000004b0cf204100000003dafdeac100000002f761a78100000003cd32dd0100000002f761a781000000022e82c1410000000244a50501000000015c630301000000015c63030100000000e842020100000000e82cb701000000000000000,0x180701c0c1c1000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,3,5,7,31,7],⟨[0,1,2],[]⟩⟩,[(6512,.height 7),(52708,.vote 0 1),(22574,.vote 3 4),(11882,.vote 6 7),(2000,.wait 5 6 5),(3950,.nested 6 7),(375,.slope 5 6)],0x10000000553458f01000000055242480100000004b991a88100000004275f2501000000038eae858100000004275f2501000000038eae858100000002c2402bc1000000036faa1781000000024a702c81000000024a702c8100000001b7d33701000000016e8a3a810000000092994c01000000026f2c788100000001d6e2a18100000001d6e2a1810000000153c0edc1000000016e918d8100000000dbf0ee8100000000dbf0ee810000000092a09f010000000092a21601000000000000000,0x18008100000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,31,11],⟨[0,1,2],[]⟩⟩,[(3231,.height 7),(60724,.vote 0 1),(23944,.vote 3 4),(9935,.vote 6 7),(30,.successor 4),(812,.both 5 6),(1324,.nested 6 7)],0x100000002d2e95dc100000002cc978be100000002710064a10000000251169d8100000001edbe9941000000022d842b8100000001d3a47841000000018d90af4100000001e7da3fc1000000015bb839c1000000014558afc1000000010c2c918100000000c6bf2fe1000000006d1e920100000000d32b9e8100000000a662e341000000007cc44241000000004aebccc10000000031ef6d810000000031e0c781000000000000000,0x6001c182c00000c00038060840000030003003000000300000200,8⟩,
  ⟨⟨[0,0,1,3,5,7,31,15],⟨[0,1,2],[]⟩⟩,[(2938,.height 7),(59716,.vote 0 1),(23501,.vote 3 4),(540,.vote 5 6),(12144,.vote 6 7),(16,.successor 4),(436,.both 5 6),(710,.nested 6 7)],0x100000002b84913c100000002b694bb610000000262fbb3a10000000234bb6f8100000001e720d441000000022bd3298100000001d92481c100000001986beb0100000001f6ed1dc10000000166d859c1000000015adb80c10000000119ba418100000000b50d0101000000007f7cb801000000005da8d741000000005049c7810000000028208dc1000000001ac0d181000000001ac82481000000000000000,0x1c0038382e200000700007087130630000000e00001cc807fff4e002100400fff4e0010000800,29⟩,
  ⟨⟨[0,0,1,3,5,7,31,21],⟨[0,1,2],[]⟩⟩,[(1295,.height 5),(5380,.height 7),(56321,.vote 0 1),(30050,.vote 3 4),(2870,.vote 6 7),(2912,.nested 6 7),(1173,.slope 5 6)],0x100000004ef7e970100000004e3b9e5010000000424c0bc0100000003c9f8fd01000000030affd40100000004087515010000000334a7e4010000000260dab30100000002fbdd5101000000020b2357010000000234cb670100000001a79a620100000001610cdc01000000008d385801000000021a2fe101000000018cfedc0100000000ffcdd70100000000d3be8b01000000008d29b201000000008d385801000000000000000,0x2840610c30000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,31,23],⟨[0,1,2],[]⟩⟩,[(1391,.height 5),(5282,.height 7),(56512,.vote 0 1),(29367,.vote 3 4),(3556,.vote 6 7),(2823,.nested 6 7),(1069,.slope 5 6)],0x100000004eeb4904100000004e2f9a24100000004240f1f4100000003d6c4bec10000000317da3bc100000003eaf5d00100000003403c5e41000000026d20ca0100000002fb923e41000000020a8060410000000232e282c100000001a6288281000000015fd59481000000008cb48201000000019a1b2ec1000000010d59db8100000000d31f3dc1000000008cbf7e81000000008cc32801000000000000000,0x5080c020000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,31,31],⟨[0,1,2],[]⟩⟩,[(739,.height 5),(3125,.height 7),(66953,.vote 0 1),(25053,.vote 3 4),(1744,.vote 6 7),(1696,.nested 6 7),(690,.slope 5 6)],0x100000002db77dc0100000002d4a7798100000002661ab18100000002300b950100000001c17ecd0100000002300b950100000001c17ecd01000000015f137d0100000001ba3a7301000000012ee58101000000012ee5810100000000f55c800100000000cc6b8b010000000051c49e010000000092a7f2010000000051d344010000000051c49e01000000000000000,0x1044300184280c00004000002,8⟩,
  ⟨⟨[0,0,1,3,5,7,31,39],⟨[0,1,2],[]⟩⟩,[(6465,.height 7),(44611,.vote 0 1),(23294,.vote 3 4),(22399,.vote 4 5),(3232,.slope 6 7)],0x100000004b250f80100000004b250f80100000003f959e501000000034062d20100000002876bbf01000000022aec8c010000000171f5790100000001157d99010000000143b5df8100000000b8fe660100000000b8fe6601000000005c86860100000001157d990100000000b8fe660100000001ce576001000000011567a001000000011567a00100000000b8efc001000000000000000,0xe004310000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,31,47],⟨[0,1,2],[]⟩⟩,[(5208,.height 7),(50356,.vote 0 1),(22696,.vote 3 4),(19137,.vote 4 5),(2604,.slope 6 7)],0x100000003c883740100000003c8837401000000033382ec01000000029e826401000000020981dc01000000020981dc01000000017481540100000000df80cc01000000012a011001000000009500880100000000df80cc01000000004a80440100000000df80cc01000000009500880100000000df80cc010000000095008801000000000000000,0x1804200000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,31,55],⟨[0,1,2],[]⟩⟩,[(3364,.height 6),(3364,.height 7),(57092,.vote 0 1),(31331,.vote 3 4),(4848,.vote 4 5)],0x100000005a3ac140100000005a3ac140100000004e32ebc010000000422b164010000000362340c0100000004029c800100000003421f28010000000281a1d0010000000422b1640100000002a1b6b4010000000281a1d00100000001e1395c010000000120bc040100000000c07d58010000000120bc040100000000c07d5801000000000000000,0x20682300000,5⟩,
  ⟨⟨[0,0,1,3,5,7,31,63],⟨[0,1,2],[]⟩⟩,[(2608,.height 6),(2608,.height 7),(62557,.vote 0 1),(27501,.vote 3 4),(4726,.vote 4 5)],0x1000000045f3b7001000000045f3b700100000003ca0050010000000334c53001000000029f8a10010000000325d8e00100000002909dc00100000001f16fc0010000000334c53001000000020a4ef001000000020a4ef001000000017513d00100000000dfd8b00100000000953b200100000000953b2001000000000000000,0x820000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,31,95],⟨[0,1,2],[]⟩⟩,[(5340,.height 7),(62555,.vote 0 1),(28594,.vote 3 4),(961,.vote 4 5),(2550,.wait 5 6 5)],0x1000000042ea654010000000423a183e10000000391b21121000000039434c46100000003024551a100000003596ce74100000002c77d748100000002755b03c10000000227e42e0100000001883f0a0100000001883f0a0100000001386c7801000000024571ea2100000001318ea801000000009f994681000000000000000,0x20200000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,31,127],⟨[0,1,2],[]⟩⟩,[(6203,.height 7),(57710,.vote 0 1),(36087,.vote 3 4)],0x1000000058bc10801000000058bc1080100000004da48e7010000000428d0c601000000037758a5010000000428d0c601000000037758a50100000002c5e084010000000428d0c60100000002c5e0840100000002c5e08401000000021468630100000002146863010000000162f04201000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,39],⟨[0,1,2],[]⟩⟩,[(23487,.height 6),(21023,.vote 3 4),(19843,.vote 4 5),(833,.successor 2),(12160,.gap 3 5),(11327,.both 4 5),(11327,.successor 5)],0x10000000edb04c9c1000000128f4f88e1000000114b3e1be1000000096b6ac9c100000009538ee521000000090f517441000000090f4e0b710000000413acae610000000d96eff3f100000006cb77f9f100000006cb80800100000002b7cd00010000000827595cc100000002b7c62e6100000002b7cd0001000000000000000,0x3080,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,3,5,7,47],⟨[0,1,2],[]⟩⟩,[(16996,.height 6),(29250,.vote 3 4),(32041,.vote 4 5),(5530,.both 1 2),(11060,.both 4 5),(5123,.successor 5)],0x10000000bf10b7781000000113fc2a4c10000000e986267810000000949b28d410000000949b1e48100000006a25e49a1000000054eadd6a100000003fb0161810000000a9d804c4100000006a270992100000003fb11590100000002a760e60100000002a75f9481000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,3,5,7,55],⟨[0,1,2],[]⟩⟩,[(18276,.height 6),(13599,.vote 3 4),(35552,.vote 4 5),(4443,.successor 2),(10957,.both 3 4),(10659,.both 4 5),(6514,.successor 5)],0x10000000dd98b68710000000d5a7292c10000000c890c9dc100000008977897510000000746f6afc10000000ac17c0c610000000995e6836100000004a5eca6e100000009c754e721000000043b663c01000000069297856100000002a106ec0100000002a10be521000000000000000,0x210800,5⟩,
  ⟨⟨[0,0,1,3,5,7,63],⟨[0,1,2],[]⟩⟩,[(17694,.height 6),(35684,.vote 3 4),(46623,.vote 4 5)],0x10000000fd1d5d0010000000fd1d5d0010000000dd79b16010000000bdd605c0100000009e325a20100000009e325a20100000007e8eae80100000005eeb02e0100000009e325a20100000005eeb02e0100000005eeb02e0100000003f4757401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,3],⟨[0,1,2],[]⟩⟩,[(6888,.height 6),(64592,.vote 0 1),(3609,.vote 3 4),(20808,.vote 5 6),(107,.successor 3),(1462,.both 4 5),(2426,.nested 5 6),(107,.slope 2 3)],0x1000000045ced354100000004ec908c11000000043be5cfb10000000392c3f6a1000000035eea04a10000000388de69e100000003051ab961000000025886b8c100000001dfc72be100000001af6746b100000000ff5154010000000184da7d41000000016752a2c1000000012b72caa100000000e09eb2a10000000086cf67610000000059e410c10000000086ae71e10000000059ce17c1000000000000000,0x2004030060e018c08,8⟩,
  ⟨⟨[0,0,1,3,5,11,5,3],⟨[0,1,2],[]⟩⟩,[(1664,.height 4),(8153,.height 7),(17171,.vote 4 5),(33795,.vote 5 6),(34619,.vote 6 7),(59,.successor 3),(1605,.both 5 6),(2935,.both 6 7)],0x10000000928c2c87100000008eccecf31000000081194d181000000082e1754410000000716e99a4100000006a7fb0fb100000005bd08d0a100000004c25e134100000004d241033100000003eaae8c4100000002cd098c410000000403c0f65100000003194ff14100000002e9b37d8100000002e04dd2c10000000224f4ce7100000001f55897a100000001f5598b610000000136eb8b610000000316290f91000000029a70de5100000002b6f36111000000023b3b6cc1000000017cd068d1000000011d9b7121000000013a20842100000000ee03d2e1000000005f327581000000014d404311000000011da40c41000000008ed24311000000005f368621000000005f370001000000000000000,0x7043cf01e90820000040008000000200000000,8⟩,
  ⟨⟨[0,0,1,3,5,11,5,5],⟨[0,1,2],[]⟩⟩,[(8620,.height 7),(18488,.vote 4 5),(34283,.vote 5 6),(30658,.vote 6 7),(50,.both 1 2),(54,.successor 3),(1461,.both 4 5),(2975,.wait 5 6 6),(3411,.nested 6 7)],0x100000008835aa6a100000008a000b5b100000007b14b0dd1000000079489698100000006c27e54a10000000668c8bf91000000057a0e54f1000000048b4aa3a1000000046043a3f100000003bb106b2100000002add550c1000000031eb7ce5100000002f1e7553100000002c4f8e57100000002372bec91000000020a59121100000001dd6f264100000001dd8c7241000000012a0fb60100000002cdb227b10000000274045ad1000000021a3f7ca100000001c089e7910000000166d757f1000000010d1b81a100000000e05153910000000059b5e4c10000000166da94b1000000013a07ba31000000010d1dce6100000000b36839510000000086909c110000000059afb8210000000059be5e21000000000000000,0xf043c3d3107b30c100000200004000000040000000,9⟩,
  ⟨⟨[0,0,1,3,5,11,5,7],⟨[0,1,2],[]⟩⟩,[(891,.height 4),(7534,.height 7),(18422,.vote 4 5),(37238,.vote 5 6),(33453,.vote 6 7),(32,.successor 3),(859,.both 5 6),(1571,.both 6 7)],0x1000000086b7b15b10000000851f08e910000000781f00681000000078a80e3a100000006a0fc27810000000665a32fd1000000058d3278e100000004ac4b40010000000453968eb1000000038389608100000002ea961a81000000034ca6046100000002743268d1000000025a94e881000000029a34dd6100000001db3f22d100000001c1ae48a100000001c1c794e1000000015bd010e10000000164c7ba910000000131bbe40100000000cbda3dd10000000098db0d61000000007f6e29710000000032f5f8c100000000b26ad3f10000000098d9f9c1000000004c734ff10000000032ef1be10000000032fbc201000000000000000,0x1ec38787c01ec60c1000000004000010000000010000000000,9⟩,
  ⟨⟨[0,0,1,3,5,11,5,11],⟨[0,1,2],[]⟩⟩,[(5177,.height 7),(54464,.vote 0 1),(21786,.vote 5 6),(14383,.vote 6 7),(766,.both 4 5),(1427,.both 5 6),(1998,.both 6 7)],0x1000000047a9963c100000004a061b451000000040eb9a3e100000003ef4c0cf1000000038454b82100000003ca1cb2910000000344b5c9c100000002c81f052100000002b570ce910000000238d9316100000001abb0eb210000000293fe7021000000020e9ab9c1000000019207279100000001ef4fdfd1000000018172dfd1000000011c660401000000011c69664100000000be4e8cc1000000010ea6966100000000eb50fe81000000008d335ee1000000009319e4c10000000075a98df1000000002f13d1a100000000759f7271000000002f0bbba1000000002f0d6cc1000000000000000,0x39a621c03c8701e040400000001ed0301c0000600018000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,3,5,11,5,15],⟨[0,1,2],[]⟩⟩,[(4549,.height 7),(56311,.vote 0 1),(21848,.vote 5 6),(14595,.vote 6 7),(493,.both 4 5),(919,.both 5 6),(1286,.both 6 7)],0x100000003f05b1641000000041e51dca100000003967f938100000003712d5681000000031459b4810000000386e77f01000000030e397271000000029b37d0010000000266f15a0100000001f95c4e01000000019e82e2a1000000023428b8e100000001bb79715100000001487693e100000001ca2910a100000001609e05a100000000fcbf64c100000000fcaf620100000000c01e6fc100000000976e3851000000005adc80c1000000004bb21b51000000001e460321000000004bbf3081000000001e507a81000000001e487921000000000000000,0x1ea6a94380790e03c860c4000000000f32c8701e000000f000000001c0000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,11,5,21],⟨[0,1,2],[3]⟩⟩,[(3623,.vote 3 4),(17569,.vote 4 5),(37401,.vote 5 6),(23370,.vote 6 7),(1411,.successor 1),(1436,.both 3 4),(1772,.both 5 6),(3302,.both 6 7),(10115,.late 3 8)],0x10000000a7f7304410000000b0f53a7c100000009d0fdf73100000009039ad2e10000000815428981000000086f421c2100000007388fbf810000000601cfd941000000046219ddc100000003aa2e0421000000039458f4c100000004b7734591000000048120e2e10000000313b2622100000002da3a110100000002a3e20681000000026d6caec100000002039433610000000193baefc10000000220565d2100000001b381786100000001469f0a01000000006ce3154100000000d9ad1d6100000000a349c341000000006cd8df81000000000000000,0x6c3fe0074d20c00000c00000000000000200c00010000000000000000000000,14⟩,
  ⟨⟨[0,0,1,3,5,11,5,21],⟨[0,1,2,3],[5]⟩⟩,[(23896,.vote 4 5),(37634,.vote 5 6),(24421,.vote 6 7),(4,.successor 1),(113,.both 3 4),(1589,.both 5 6),(2960,.both 6 7),(9383,.late 5 8)],0x100000009fb656a8100000008e06d81210000000837f1ead100000007c56b5a4100000007d7e2b24100000006b84e89010000000598b2226100000004345d3ae100000003f2a441610000000359886421000000037d30bf81000000034c6a94c1000000031b8a2af100000002a0d53de100000002700cd651000000023f30304100000002278637a1000000017bf9d40100000001e7fb624100000001866423010000000124c4a661000000006194bc2100000000c33d2de10000000092704cb100000000619b2e21000000000000000,0x88171023383801c00194940e4024100010000000000,8⟩,
  ⟨⟨[0,0,1,3,5,11,5,21],⟨[0,1,2,3,5],[]⟩⟩,[(1804,.height 7),(55365,.vote 0 1),(17200,.vote 3 4),(9201,.vote 4 5),(10836,.vote 5 6),(4399,.vote 6 7),(1,.successor 1),(29,.both 3 4),(407,.both 5 6),(759,.both 6 7)],0x100000001e0ac8b4100000001a57bdd0100000001745b944100000001791930010000000140953f8100000001080dcb0100000000d1ae55c100000000ad0e1bb10000000097053d81000000011526ca8100000000eb860d81000000009840b941000000008a013da1000000007d837251000000006dfc25710000000059c06fd1000000003efccd61000000007d25fa8100000000642070b1000000004b1762e100000000190ba2c1000000003203124100000000258359d10000000019001d61000000000000000,0x1c000fc03c2b67fffc003ffcfc0663fe00d38f001e28001f8400a3f00051f8000380fde3e6400901e0000000038f392086004000000,22⟩,
  ⟨⟨[0,0,1,3,5,11,5,23],⟨[0,1,2],[]⟩⟩,[(2441,.height 7),(44381,.vote 0 1),(18391,.vote 3 4),(11742,.vote 4 5),(13677,.vote 5 6),(8856,.vote 6 7),(12,.both 3 4),(174,.both 5 6),(325,.both 6 7)],0x100000002ede1f5b100000002f222115100000002ab3f05e10000000262283431000000021d5f1801000000021df7142100000001d7718f81000000018f8086e1000000017849a9c10000000138d8a2f100000000ffa12f21000000019509e0710000000153856a7100000000d062a77100000000d65415b100000000952d2681000000008fd257a100000000b5aa3c91000000007a720221000000002ae2881100000000202a8081000000000abd2ae10000000010099ce1000000000ab02ac1000000000000000,0x204072780019caf1f02faf7000000002007b3380008f66bc96756e4bc0c1d4000000007b59c0007b59e4a766b859a9187074c0000003da720026980024000048000180000000,12⟩,
  ⟨⟨[0,0,1,3,5,11,5,31],⟨[0,1,2],[3]⟩⟩,[(15800,.vote 4 5),(37165,.vote 5 6),(39080,.vote 6 7),(31,.both 5 6),(57,.both 6 7),(7867,.late 3 8)],0x100000008c78193c100000007d6061c8100000007e69d524100000007e6a003510000000705ab11a1000000068c6d36a10000000624175141000000054303b041000000053f363cd1000000045f35085100000003801ef04100000003d6b1c941000000038373fdf100000002a337d341000000030a7e8ac100000002a31672e100000001c2f09f61000000029e75215100000001bf21aaa100000000059eb0610000000001db9b010000000001e77a61000000000000000,0xd522008000000000001000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,3,5,11,5,31],⟨[0,1,2,3],[5]⟩⟩,[(40474,.vote 0 1),(10378,.vote 4 5),(25651,.vote 5 6),(11426,.vote 6 7),(1819,.both 5 6),(3389,.both 6 7),(6864,.late 5 8)],0x10000000700df85c100000006318a764100000005c88e43910000000574cf782100000005623566c10000000492e0574100000003ce7ee7410000000283d8d0110000000267f7fe910000000219ed89410000000371460db100000002da72d7d10000000248b9434100000002ba024c4100000002228be24100000001960917c1000000013163619100000000d5181f21000000014f3689e1000000006fbd4b01000000006fbbf3e1000000000000000,0x194109c87038010408842c00000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,11,5,31],⟨[0,1,2,3,5],[]⟩⟩,[(2097,.height 7),(66796,.vote 0 1),(10064,.vote 3 4),(1676,.vote 4 5),(13329,.vote 5 6),(4867,.vote 6 7),(409,.both 5 6),(762,.both 6 7)],0x10000000225c932a100000001f32eb68100000001b8b6780100000001b49b4b910000000176260621000000013a272321000000010787ee9100000000d9b3090100000000b84fd3610000000148aeedb10000000116c97db100000000b2fe9db100000000e32bb31100000000b14643110000000081d7358100000000742fb421000000004f981441000000004b5ee66100000000191faae100000000191f90a1000000000000000,0x400003004080c020818040400007ff7ba70003c080f03803e07007c0e00f00078006800,15⟩,
  ⟨⟨[0,0,1,3,5,11,5,43],⟨[0,1,2],[]⟩⟩,[(3157,.height 7),(46581,.vote 0 1),(11587,.vote 3 4),(8795,.vote 4 5),(19050,.vote 5 6),(10054,.vote 6 7),(388,.both 4 5),(388,.both 6 7)],0x100000003c16209c100000003c7182481000000036b23d701000000030cbcebc100000002b33b3c010000000298f347c10000000248e9a58100000001f9b0e2810000000204175ec1000000019f7be3010000000157fbdf81000000026bbb3881000000021bb19641000000017b9e51c10000000161565d81000000011d37668100000000d9e94ec100000000cfbdf18100000000a013448100000000502731c1000000003b9558410000000017d556810000000017d55681000000000000000,0x1c650700040000000038e58270004000000064a0a002000000000040000,8⟩,
  ⟨⟨[0,0,1,3,5,11,5,47],⟨[0,1,2],[]⟩⟩,[(3052,.height 7),(46982,.vote 0 1),(11505,.vote 3 4),(9134,.vote 4 5),(18778,.vote 5 6),(10135,.vote 6 7),(208,.both 4 5),(208,.both 6 7)],0x100000003af42830100000003b2525201000000035a20dc0100000003009f7b0100000002a9bdf001000000029ba733010000000249d9260100000001f87b120100000001d6488501000000017a537c010000000153ff06010000000283697a0100000002319b6d01000000018dff5301000000017fe8960100000001347df20100000000e983470100000000bd29be0100000000a39c1a01000000001ff10d01000000000cc6d201000000000cc6d201000000000000000,0xc640e00080000000071cb04e20400060000000719413102000c00000000810020000000c0000,9⟩,
  ⟨⟨[0,0,1,3,5,11,5,63],⟨[0,1,2],[3]⟩⟩,[(5401,.vote 3 4),(24159,.vote 4 5),(37706,.vote 5 6),(25945,.vote 6 7),(22,.both 6 7),(6768,.late 3 8)],0x1000000082a0d732100000007e948a861000000078fa2fa8100000006cddd22e1000000060c46aac100000005a43e30c1000000054a9882e10000000488ea5b0100000004880229c100000003c66bb1a100000003058e0b4100000005a00ccde100000005471419e100000003c511bde1000000035d0943e10000000304108fe100000002430f61e100000002430f61e100000001821a0bc1000000000159f3c1000000000000000,0x1190600080000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,5,63],⟨[0,1,2,3],[5]⟩⟩,[(24160,.vote 0 1),(4912,.vote 3 4),(16566,.vote 4 5),(33933,.vote 5 6),(11160,.vote 6 7),(3015,.both 6 7),(6252,.late 5 8)],0x100000007557bfaf1000000069c45e641000000057647b3b10000000529d9bce10000000529d9bce10000000470a3a83100000003b76d938100000002db06ade1000000028e98b7110000000245016a2100000002eb3b08b1000000028e9e89b100000001d5658bb100000001d5658bb10000000178c90cb1000000011c2c8db1000000011c2c8db100000000c5e71f6100000000b9332b61000000000000000,0x18813661c0043120b0000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,11,5,63],⟨[0,1,2,3,5],[]⟩⟩,[(1821,.height 7),(59163,.vote 0 1),(14046,.vote 3 4),(6980,.vote 4 5),(13207,.vote 5 6),(4098,.vote 6 7),(685,.both 6 7)],0x100000001f314eac100000001baa93f1100000001880099a100000001880099a10000000152767111000000011cec48810000000100aea82100000000ce0602b100000000b1d7f761000000010573419100000000e4f2f19100000000a3f2519100000000a3f2519100000000837201910000000062f1b1910000000062f1b1910000000043e22321000000002a13b121000000000000000,0x601207050805018060403801c030201c00700c080e00c080602010001fff73901c010002000000,18⟩,
  ⟨⟨[0,0,1,3,5,11,5,69],⟨[0,1,2],[]⟩⟩,[(2151,.height 4),(36332,.height 7),(8830,.vote 5 6),(13410,.gap 4 6),(2945,.nested 4 6),(19241,.both 5 6),(17091,.successor 6)],0x10000001b658cbc9100000022a84ff9a10000001d997287e1000000174100d5e1000000180ca7f3b100000017cfe19d310000001382e576e10000000f5e5f52e10000000e5610ff410000000e560d115100000006737b01a100000019f66c69b100000017cfef1eb100000013d3e52131000000115c605a510000000e8be0a1c10000000b25997cc10000000ac0895a61000000044cfa9601000000115c72a9d10000000e8bfc19010000000b25b0602100000008c26b2e51000000069bede351000000049de69aa1000000044d0ce581000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,3,5,11,5,71],⟨[0,1,2],[]⟩⟩,[(1653,.height 4),(36466,.height 7),(8631,.vote 5 6),(688,.successor 3),(12927,.gap 4 6),(3859,.nested 4 6),(18715,.both 5 6),(17063,.successor 6)],0x10000001b77c4bbb10000002310a694d10000001da2d736a100000017217a7fa100000017da77c0a100000017b314db9100000013842f4da10000000f2de858a10000000e74f323c10000000e74ee07f10000000681678ae10000001d74d236b100000017da686f91000000138424fe9100000012a3b13f410000000e74cfbd410000000ad796e3510000000ad7acd0a100000004563fa2010000000e74e038010000000ad7a49ef100000006815c2bf100000004563913e100000004564a9e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,5,79],⟨[0,1,2],[]⟩⟩,[(1161,.height 4),(37197,.height 7),(8268,.vote 5 6),(12892,.gap 4 6),(4644,.nested 4 6),(18499,.both 5 6),(17338,.successor 6)],0x10000001bcef768b100000023889c48910000001dfa39c3e100000017ac6f98210000001869e0cd4100000017f540cf1100000013abcd78a10000000f8940b3a10000000ecbc5b1410000000ecbc352b100000006a88ce3e10000001f713b283100000019bc56d1f100000013f96bdc510000001384ca93210000000f3b5c31210000000b18d460910000000b18c7fd8100000004705752010000000b18c2111100000004705294e1000000047048ac01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,5,85],⟨[0,1,2],[]⟩⟩,[(34205,.height 7),(16338,.vote 5 6),(7626,.successor 2),(7626,.gap 4 6),(20916,.wait 5 6 6),(13290,.successor 6)],0x10000001a2362bc410000001c79c931c100000017ccfe6141000000157697574100000013203390c100000019b65034010000001509856381000000105cba93010000000c1d008d4100000009c69defc1000000070324f2010000001914649b010000001687ed5b010000001192655b0100000012b33c3a010000000f955317010000000baffc7c8100000008b783170100000004acc412010000000959a5700100000007033c140100000004acd2b801000000000000000,0x880,4⟩,
  ⟨⟨[0,0,1,3,5,11,5,87],⟨[0,1,2],[]⟩⟩,[(34140,.height 7),(17167,.vote 5 6),(7276,.successor 2),(747,.successor 3),(7276,.gap 4 6),(20335,.both 5 6),(13058,.successor 6)],0x10000001a52b646710000001c8337de6100000017f7a6a831000000159c6fcca100000013415b9f3100000019bffa90510000001534695a21000000107e1e51210000000c2fd09c4100000009d4b3507100000007117602610000001b77827ff1000000169689dd51000000119ad9e9910000001440ac96410000000fb5189c410000000bc7d94bf100000008b1d1920100000004b6525c01000000071180193100000004b65b7a61000000000000000,0x1100,4⟩,
  ⟨⟨[0,0,1,3,5,11,5,95],⟨[0,1,2],[]⟩⟩,[(34229,.height 7),(18731,.vote 5 6),(7139,.successor 2),(7139,.gap 4 6),(19951,.both 5 6),(12812,.successor 6)],0x10000001a667735710000001ca1534a610000001801c4173100000015f0df26a1000000138c291d3100000019d6733d510000001536e40a2100000010c14910210000000c5dde244100000009f9224471000000072e4237610000001c05fd587100000016e76992f100000011d1951a91000000150ce599c1000000106d5951c10000000bf7c142f100000008c6bb930100000004c97d960100000004c9836c61000000000000000,0x4400,4⟩,
  ⟨⟨[0,0,1,3,5,11,5,111],⟨[0,1,2],[]⟩⟩,[(35921,.height 7),(8405,.vote 4 6),(19753,.vote 5 6),(23948,.gap 4 6),(11974,.successor 6)],0x10000001d707a61010000001d707a61010000001ac3595001000000196ccc710100000016bfab600100000012bbe77701000000100ec666010000000d61a555010000001569172e0100000012bbf61d0100000008076333010000001816383f010000001569172e0100000011d79d15010000000d61a555010000000ab484440100000008076333010000000d61b7a481000000055a422201000000055a50c801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,5,127],⟨[0,1,2],[]⟩⟩,[(30299,.height 7),(9408,.vote 4 5),(60292,.vote 5 6)],0x10000001caaa368010000001be0c3b80100000018c131c70100000019ce5c070100000015e4ea660100000017b407870100000014512b060100000010ee4e850100000010ee4e85010000000d8b7204010000000a28958301000000151b0ab60100000011fb78c5010000000f1f31640100000010ee4e85010000000d8b7204010000000a289583010000000a2895830100000006c5b90201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,7,3],⟨[0,1,2],[]⟩⟩,[(9270,.height 7),(43025,.vote 0 1),(3591,.vote 4 5),(16541,.vote 5 6),(12834,.vote 6 7),(298,.successor 3),(2736,.both 4 5),(5374,.both 5 6),(6333,.nested 6 7)],0x1000000088544920100000007842163e1000000072f454941000000076e3df201000000062e909411000000056630a1e100000004ec5fdc0100000003f0505d4100000004224adeb100000003484e705100000001f82ee241000000039c25f8610000000348288de10000000230162d8100000001a41365f100000001a425e90100000000a80e7601000000057243fea1000000048f0b714100000004ca3d990100000003e25df71100000002a02d3f0100000001f824fb41000000022a1f7cb100000001a42a495100000000a811f641000000024c10056100000001f811fb8100000000fc00576100000000a8010ec100000000a80fde01000000000000000,0x1898380002000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,7,5],⟨[0,1,2],[]⟩⟩,[(5286,.height 7),(54696,.vote 0 1),(16552,.vote 5 6),(17343,.vote 6 7),(124,.successor 3),(1136,.both 4 5),(2232,.both 5 6),(2630,.nested 6 7)],0x10000000458b6650100000004ad7e3cc10000000419e56b0100000003bdeb0f810000000370d56ec100000003ac61f581000000032b1488810000000299484901000000028861a281000000022a65ed810000000175bd080100000001e69c6c0100000001b54fa68100000001467cac81000000011533674100000001153273810000000097fa40010000000201981cc100000001b9fc6b01000000015ce98ec1000000014c78f581000000011728a88100000000d159890100000000ae744d810000000045c8880100000000e8a2d30100000000ae743ac10000000068b354810000000045c879010000000045c7b601000000000000000,0xea5423001e8700e00000000000003943003000200000600000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,3,5,11,7,7],⟨[0,1,2],[]⟩⟩,[(5307,.height 7),(62852,.vote 0 1),(3540,.vote 3 4),(11768,.vote 5 6),(8093,.vote 6 7),(171,.successor 3),(1566,.both 4 5),(3077,.both 5 6),(3626,.nested 6 7)],0x100000004000eb351000000049813d0e100000004223f731100000003634f36c10000000331b6f85100000003174c7fb100000002d190e24100000002413747210000000229e5e7e100000001e0fe0ad1000000012099bb21000000026148388100000001b0e00c710000000140b3b64100000000f07cd41100000000f079e871000000006030060100000002a17f5b1100000001e10ee3510000000180e8cd410000000120a7352100000000f085fbd1000000006039af210000000180d4595100000000f07ead810000000090589771000000006033d6e100000000603180c1000000000000000,0x3a8601e8380001da180700060007000,8⟩,
  ⟨⟨[0,0,1,3,5,11,7,11],⟨[0,1,2],[]⟩⟩,[(1383,.height 4),(4671,.height 7),(63171,.vote 0 1),(3546,.vote 3 4),(13311,.vote 5 6),(10229,.vote 6 7),(1288,.both 5 6),(2400,.both 6 7)],0x100000004b8f85cc100000004f00a0c41000000044a9696c100000004133f31010000000375cf684100000003950abe81000000031728ae01000000029185410100000002a9988a410000000223f2aec1000000016738f501000000025d6c8a4100000001bf70f3810000000170042c410000000111f2a3c10000000111f8b801000000008c0a960100000001e314d901000000018baa5b4100000000ed657f01000000010578c84100000000c5d837c1000000004f23c90100000000c5d0e4c1000000004f1ded01000000004f22ca01000000000000000,0xc410e3038100001cd181c00c000e0000,8⟩,
  ⟨⟨[0,0,1,3,5,11,7,15],⟨[0,1,2],[]⟩⟩,[(1073,.height 4),(4526,.height 7),(63169,.vote 0 1),(2726,.vote 3 4),(15302,.vote 5 6),(10344,.vote 6 7),(999,.both 5 6),(1862,.both 6 7)],0x1000000048685a38100000004bcfbc2f10000000422cf9f8100000003e86f21310000000363eb5fa10000000395f46d51000000031a7b2ce10000000298fdc2e100000002a3daf1d1000000022a2e1241000000017df248a1000000023003b5d100000001a88afcb10000000177d263d1000000011509f06100000001151470b100000000a0442dc10000000132fcbf8100000000b83139a10000000099839fe1000000003d69ed21000000009973eeb1000000003d5d5f61000000003d65c601000000000000000,0x728860e183844000076a30700803b4000ed000000,8⟩,
  ⟨⟨[0,0,1,3,5,11,7,21],⟨[0,1,2],[]⟩⟩,[(2859,.height 7),(49355,.vote 0 1),(18485,.vote 3 4),(9260,.vote 4 5),(11374,.vote 5 6),(6941,.vote 6 7),(40,.both 3 4),(589,.both 5 6),(1097,.both 6 7)],0x10000000345de9391000000034d1e514100000002fede002100000002a21ba0910000000253d8bc6100000002534aaa110000000201ac5d2100000001a8ce5281000000015a73adb1000000011e47d41100000000f707f1010000000178bb502100000000f1deb42100000000c3d88d3100000000b105283100000000976b7f5100000000696fa4a100000000ad8c17910000000090a59cf1000000006c7f64a1000000002428a7c100000000363ff99100000000242e1521000000000000000,0xe99000032600800000001ed39000076b3000d3000000f7ba790000f69c800769c00000fbdd1e0034c024c0002980030000,10⟩,
  ⟨⟨[0,0,1,3,5,11,7,23],⟨[0,1,2],[]⟩⟩,[(2991,.height 7),(50594,.vote 0 1),(18565,.vote 3 4),(9098,.vote 4 5),(11035,.vote 5 6),(5697,.vote 6 7),(47,.both 3 4),(689,.both 5 6),(1284,.both 6 7)],0x10000000364dc6971000000036d59e551000000031bed486100000002b9845511000000026816598100000002621142c1000000021218ed4100000001b43cad610000000158846ee1000000011c3fbf2100000000f87eb321000000018606027100000000fc8725b100000000d0dc511100000000b5bf62210000000092b8aaa1000000006713508100000000a9555381000000007f02bbe1000000002a581221000000003f792631000000002a5297a1000000000000000,0x3a6400c90040000003da720076b3000d300001eed3c801ed39000ed380000f3d91e0034c0430009006000,10⟩,
  ⟨⟨[0,0,1,3,5,11,7,31],⟨[0,1,2],[]⟩⟩,[(4545,.height 7),(60351,.vote 0 1),(779,.vote 4 5),(20621,.vote 5 6),(11815,.vote 6 7),(660,.both 5 6),(1230,.both 6 7)],0x1000000043ae46f4100000004530c795100000003d9e1b18100000003ba3f2881000000035704e66100000003c256d9a1000000034447b84100000002c23f254100000002708ab70100000002055d91a100000001ae4838c100000001f41cbc41000000018477e9a10000000181b151210000000113f0fdc1000000011f1d806100000000c2dbdcc10000000079ab8f010000000028907f4100000000288a9081000000000000000,0xe9a4c0c1e61e4320000001da70380f030700402800003b4e060e00009000001d3000000000003000,9⟩,
  ⟨⟨[0,0,1,3,5,11,7,43],⟨[0,1,2],[]⟩⟩,[(1285,.height 6),(2482,.height 7),(50440,.vote 0 1),(12444,.vote 3 4),(7259,.vote 4 5),(17735,.vote 5 6),(7158,.vote 6 7),(1197,.both 4 5)],0x100000004229a8461000000042a27a91100000003bbdcf281000000034b0dda6100000002df478561000000028e336f910000000244ac319100000001fda9552100000002a6605351000000021adf48e1000000016592160100000001c0b7d881000000012da9a96100000000b7d1f491000000009592b721000000010d6f7461000000008e056c0100000000fc500f5100000000b7d1bae10000000049873e01000000004986f121000000000000000,0xcc86000800039960b0008000033282c0100000000400,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,3,5,11,7,47],⟨[0,1,2],[]⟩⟩,[(17,.height 6),(2804,.height 7),(48477,.vote 0 1),(12974,.vote 3 4),(9916,.vote 4 5),(14715,.vote 5 6),(11082,.vote 6 7),(16,.both 4 5)],0x100000003761e1d01000000037637f401000000032579b80100000002d4b2df010000000283fd40010000000282e7cf010000000232a7600100000001e26f8e010000000195f276010000000144d044010000000141dd76010000000230ea4c01000000019066da01000000013f8d7d0100000000efd22e0100000000a2696c0100000000a0723801000000000271c8010000000000f906010000000000fb9a01000000000000000,0x220800000006990400039220001c94100000000,8⟩,
  ⟨⟨[0,0,1,3,5,11,7,63],⟨[0,1,2],[3]⟩⟩,[(36411,.vote 0 1),(7528,.vote 4 5),(32274,.vote 5 6),(11900,.vote 6 7),(3842,.wait 6 7 6),(8045,.late 3 8)],0x1000000085c4743410000000753c50141000000076ac12281000000076f3c41c10000000693606a81000000060317df2100000005a2e593c100000004b26abd0100000004259097c10000000349b4c08100000002d1750f8100000002d17e260100000002593e750100000001e0fec4010000000168bf13010000000168bf130100000000f07f620100000000f0764b81000000000000000,0x322060000008210010000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,7,63],⟨[0,1,2,3],[5]⟩⟩,[(47656,.vote 0 1),(7114,.vote 4 5),(25657,.vote 5 6),(8999,.vote 6 7),(3418,.wait 6 7 6),(7156,.late 5 8)],0x1000000073340f91100000006a4de3e81000000062ee6604100000005d955c08100000005c6fd570100000005036d6fc1000000042d851f010000000342370b4100000002eca66b810000000281b47d810000000281ab94010000000216b9a60100000001abc7b8010000000140d5ca010000000140d5ca0100000000d5e3dc0100000000d5ecc581000000000000000,0x2090200414000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,7,63],⟨[0,1,2,3,5],[]⟩⟩,[(1996,.height 6),(1996,.height 7),(71264,.vote 0 1),(5499,.vote 3 4),(14506,.vote 5 6),(4739,.vote 6 7)],0x100000002e660d40100000002e660d40100000002742a8c01000000031f7bf80100000002ad45b001000000023b0f68010000000201f44401000000018fbdfc010000000156a2d8010000000156a2d80100000000e46c900100000000e46c900100000000ab516c0100000000ab516c0100000000723648010000000072364801000000000000000,0x120400000,6⟩,
  ⟨⟨[0,0,1,3,5,11,7,71],⟨[0,1,2],[]⟩⟩,[(1307,.height 4),(34267,.height 7),(13680,.vote 5 6),(16480,.gap 4 6),(17787,.both 5 6),(16480,.successor 6)],0x100000019535bc63100000019fd03cbb10000001b5cc32fe1000000157efb4b21000000163b597a0100000012097447b1000000120976cda10000000e3513cca10000000d409d39410000000d409fbf3100000005f6b0aee1000000160331f1f1000000125438bdd10000000d7278e5410000000a4df5965100000009f073650100000003f9c7c2010000000d7278e5410000000a4df59651000000061c12e9f10000000444964fe100000003f9c7c201000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,3,5,11,7,79],⟨[0,1,2],[]⟩⟩,[(34756,.height 7),(12495,.vote 5 6),(1232,.successor 1),(17994,.gap 4 6),(16762,.both 5 6),(16762,.successor 6)],0x100000018ebf79aa100000019de1147a10000001ad7483a410000001573556bc1000000161ef04c7100000011d2d14fa1000000118c527cc10000000e13b040c10000000d681559810000000d681566a100000006087014410000001751bd451100000012195015610000000dcd3125b10000000a0e1016d10000000a0e0ff60100000004059ffc010000000a0e1016d10000000405a0164100000004059ffc01000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,3,5,11,7,87],⟨[0,1,2],[]⟩⟩,[(29698,.height 7),(2997,.vote 4 5),(24948,.vote 5 6),(6330,.successor 2),(650,.successor 3),(6330,.gap 4 6),(17689,.both 5 6),(11359,.successor 6)],0x100000017e74421c100000016fa4569b100000015da7c220100000013cde7791100000011c125c3010000001391d0819100000012720739e10000000e58b0dae10000000a99edf571000000088d38d2c10000000625fff7a100000013d1128fb10000000fa6377cf10000000da9e45dc10000000a3f6cd441000000079041270100000004195db20100000006260d945100000004195fc4a1000000000000000,0x440000,4⟩,
  ⟨⟨[0,0,1,3,5,11,7,95],⟨[0,1,2],[]⟩⟩,[(29619,.height 7),(3124,.vote 4 5),(26551,.vote 5 6),(6178,.successor 2),(6178,.gap 4 6),(17264,.both 5 6),(11086,.successor 6)],0x100000017e46aaf81000000170f3bd28100000015d20ed48100000014088f5b8100000011f63b87810000001398810001000000125b5402010000000e7f80b5010000000ab37f338100000008a13b6d810000000636a32f01000000140773a4010000000fc4af72010000000e37044d010000000a5b28f90100000007983549010000000424777e010000000424761601000000000000000,0x440000,4⟩,
  ⟨⟨[0,0,1,3,5,11,7,111],⟨[0,1,2],[]⟩⟩,[(28879,.height 7),(32617,.vote 5 6),(19252,.gap 4 6),(9626,.successor 6),(9626,.slope 1 2)],0x100000014cca8cb0100000017ab1a5f0100000015843ddd0100000011ee3c1901000000124a01c0010000000f0fd449010000000ce8ff1a010000000ac229eb010000000e58293e010000000e5821eb0100000006747f8d0100000011369ad2010000000e5821eb01000000089b54bc0100000006747f8d010000000ac2179b81000000044daa5e01000000044d9bb801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,7,127],⟨[0,1,2],[]⟩⟩,[(27006,.height 7),(13710,.vote 4 5),(59285,.vote 5 6)],0x10000001a718d5f01000000194b5e178100000016a8c8000100000018252ed001000000146841ab01000000152088f601000000121be31c010000000f173d42010000000f173d42010000000c12976801000000090df18e01000000109f7c4c010000000e5ef5f7010000000c12976801000000090df18e01000000090df18e0100000006094bb401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,11,3],⟨[0,1,2],[]⟩⟩,[(13643,.height 7),(16133,.vote 0 1),(15572,.vote 2 3),(14922,.vote 5 6),(19313,.vote 6 7),(291,.both 2 3),(4247,.both 4 5),(6795,.nested 5 6),(9084,.nested 6 7)],0x10000000c7bba49b10000000ae34c836100000009ef921f010000000a87d26f9100000008a986a09100000007e510486100000007222739d1000000061d5141e100000006744696d100000005186c45b1000000030ea95401000000059ad3db310000000495e950e1000000028c29d15100000003659791f1000000028c2e65310000000104de3a0100000007636327b100000005dc19370100000006745b29b100000005187cd59100000003911d6ed1000000030eb693e10000000365ad8af1000000028c40b4b10000000104ece00100000003659578c1000000028c2ca5910000000104dcd3e100000001875429910000000104e07d61000000000000000,0x184400000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,3,5,11,11,5],⟨[0,1,2],[]⟩⟩,[(5488,.height 7),(58845,.vote 0 1),(510,.vote 3 4),(11023,.vote 5 6),(18857,.vote 6 7),(1681,.nested 5 6),(2545,.both 6 7),(1051,.slope 4 5)],0x1000000040ab7c261000000045a98af6100000003b83b5291000000037f147ff100000003273e035100000003c4e7bdb100000003409c21e100000002cdb093a100000002b8a689d100000002561bf39100000001a25940e100000001b414ea01000000012affb761000000012affb7610000000197f85431000000012b0d730100000000b31a73a10000000134a1a71100000000ebd1841100000000b4616ea100000000f87def3100000000cdbf8d3100000000b46138c1000000009659d281000000003c2459a1000000001e06c481000000003c188581000000003c238201000000000000000,0x3f020e03ce01ec0b9c040462003082100000000000006da8800c0040cb20000006d900000000,11⟩,
  ⟨⟨[0,0,1,3,5,11,11,7],⟨[0,1,2],[]⟩⟩,[(5995,.height 7),(62781,.vote 0 1),(932,.vote 3 4),(8811,.vote 5 6),(13579,.vote 6 7),(2518,.nested 5 6),(3811,.both 6 7),(1574,.slope 4 5)],0x100000003f0cbddf100000004388e1d1100000003950cff81000000035f4d58e100000002fb8ae701000000039801117100000003218845e100000002b50e7f6100000002b5613901000000024197a04100000001740242a100000001a3e212c10000000120cad1d10000000120cad1d1000000018454d0210000000120d3f991000000008cff56e100000001610fa401000000010e0d36f100000001340a95d1000000010e107ac100000000e1194711000000005a0394e1000000002d00ff01000000005a095101000000005a10a401000000000000000,0x1640108061080001bc84040028000a90000,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,11],⟨[0,1,2],[]⟩⟩,[(8134,.height 7),(64587,.vote 0 1),(8064,.vote 5 6),(6856,.vote 6 7),(4225,.nested 5 6),(5493,.nested 6 7),(2641,.slope 4 5)],0x10000000542f5c70100000005622fdb61000000047978a961000000049fc0c58100000003d643a7e1000000047f81280100000003e2593901000000038ab37a8100000003bd1a4f8100000002f39d31e100000001c55f3b8100000001c54dd6610000000179be93610000000179be936100000001f7bb14010000000179cc4f0100000000971e8601000000024348824100000001c558d2e100000001c557e88100000001f7c092410000000179d0e2e10000000097222f810000000097138981000000004b844681000000009713898100000000e2adc90100000000971e8601000000000000000,0x184623040190200000,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,15],⟨[0,1,2],[]⟩⟩,[(6331,.height 7),(63606,.vote 0 1),(866,.vote 3 4),(10163,.vote 5 6),(11894,.vote 6 7),(2274,.nested 5 6),(3443,.both 6 7),(1422,.slope 4 5)],0x1000000046deac17100000004b49b742100000003ff79d32100000003d04a6a61000000036916f48100000004095f5701000000037cecc001000000030f38eb6100000003026fc681000000028cc15fc100000001b8d638a100000001db3915c1000000014644aad1000000014644aad100000001ba720ba1000000014660221100000000b3bba0e100000000f406417100000000f40608c100000000cb6c4d9100000000515ef6e100000000289911010000000051481b0100000000515e1401000000000000000,0x821886040017223000005c80000008,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,21],⟨[0,1,2],[5]⟩⟩,[(1769,.height 6),(64165,.vote 0 1),(2579,.vote 4 5),(11946,.vote 5 6),(11499,.vote 6 7),(272,.successor 2),(1570,.nested 5 6),(1642,.both 6 7),(4558,.late 5 8)],0x100000004acd46ca1000000057e1f774100000004db7c2ec10000000421be98e1000000044ae71aa100000004bc54dce10000000403dc97c1000000035a13044100000001f37cafe100000001f5b5f26100000001cbc516c10000000263c47de10000000206e8b9a1000000016591d9110000000112e1d0e100000000ee2bd42100000000adc2b841000000020549fbe100000001a3b312e10000000150cadb8100000000703fa64100000000704b8f01000000000000000,0x840f0a45312c20090400c00102400012080104021000024000000000324e98d340000,8⟩,
  ⟨⟨[0,0,1,3,5,11,11,21],⟨[0,1,2,5],[]⟩⟩,[(2899,.height 6),(1610,.height 7),(72513,.vote 0 1),(7483,.vote 3 4),(7789,.vote 5 6),(6418,.vote 6 7),(1288,.nested 5 6)],0x100000002fcc7b10100000002ceb7b3010000000284fd30010000000256ed32010000000321a89c0100000002a0a7b5010000000228dd340100000001708e960100000001427e980100000001146e9a0100000001707ff001000000013315480100000000e64ff60100000000b83ff801000000008a2ffa01000000005c1ffc0100000001b128ac01000000015e37c30100000001147d4001000000005c2ea201000000005c1ffc01000000000000000,0x748004c40184108180,8⟩,
  ⟨⟨[0,0,1,3,5,11,11,23],⟨[0,1,2],[3]⟩⟩,[(39522,.vote 0 1),(4906,.vote 4 5),(21809,.vote 5 6),(20166,.vote 6 7),(1579,.nested 5 6),(3309,.both 6 7),(8708,.late 3 8)],0x100000008b06bced100000007bcf14101000000077a13a8e100000007d288205100000006d290bbf100000006757990d100000006092617e1000000051b4e08210000000416aa8ab1000000037c3315b100000002f69ba16100000003c3a4391100000002f0b496d10000000220bc6b810000000270d3299100000001d65bb4910000000142d99521000000019f2c8df10000000152c148c10000000070e877210000000070f05a81000000000000000,0x9100200000048203040000034c1020024002400800,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,23],⟨[0,1,2,3],[5]⟩⟩,[(62255,.vote 0 1),(1452,.vote 2 3),(2402,.vote 4 5),(10882,.vote 5 6),(7253,.vote 6 7),(1812,.both 2 3),(2165,.nested 5 6),(4537,.both 6 7),(7242,.late 5 8)],0x100000005a379e4b1000000051c043c81000000051341805100000004c5e8f11100000004c7b4f9d10000000439b4536100000003da0ea0a10000000274a9bd7100000002274d5cf100000001f6888fe100000002f197029100000002557cdb01000000019ae4f4a1000000013f16a21100000000f1b6705100000000addcd4a100000001d92f6b3100000001d07822c1000000009acee6a1000000009ada5581000000000000000,0x110c9608082060811809128005040820440009000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,3,5,11,11,23],⟨[0,1,2,3,5],[]⟩⟩,[(3367,.height 6),(1870,.height 7),(73923,.vote 0 1),(5727,.vote 3 4),(7732,.vote 5 6),(5885,.vote 6 7),(1496,.nested 5 6)],0x10000000342c2bb0100000002ed21580100000002b7a10e0100000003a3176001000000030d427101000000028220c40100000001ac10f601000000017690ac01000000014110620100000001ac0250010000000164ac9801000000010b81720100000000d601280100000000a080de01000000006b0094010000000196c06b0100000001411f0801000000006b0f3a01000000006b009401000000000000000,0x2400840c0400,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,31],⟨[0,1,2],[]⟩⟩,[(789,.height 6),(4925,.height 7),(62031,.vote 0 1),(1522,.vote 4 5),(15954,.vote 5 6),(14427,.vote 6 7),(351,.nested 5 6)],0x100000005bce28bc1000000059f5d5351000000050624ee01000000052f2db0c10000000479b16ca100000004dd1c2b410000000439a195410000000398a9b28100000003667eae0100000002d996e701000000024caf2001000000027ef01d8100000001e57ad641000000014c058f0100000002339f1c0100000001a6b755010000000119cf8e01000000004b3b0881000000001910040100000000191b0081000000000000000,0x4106060c088000640c181001000c810c00048009000000006,8⟩,
  ⟨⟨[0,0,1,3,5,11,11,43],⟨[0,1,2],[3]⟩⟩,[(28371,.vote 0 1),(27986,.vote 3 4),(32280,.vote 4 5),(1853,.vote 6 7),(687,.both 4 5),(687,.both 6 7),(8086,.late 3 8),(50,.slope 2 3)],0x1000000078efadcb1000000072ab0d63100000006bfa0774100000005ea9faf2100000005060387110000000477d60aa10000000421df3de10000000353ef6f410000000317a13aa1000000030299c461000000029919e97100000004dbc9245100000004053cd351000000025815b4910000000213b4d29100000001fea9bd2100000001aa437461000000008ca205d100000000697fdaf1000000002a332461000000003f457831000000002a332461000000000000000,0xe06b4830000003134d243000044200004000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,43],⟨[0,1,2,3],[5]⟩⟩,[(69935,.vote 0 1),(12018,.vote 3 4),(5510,.vote 4 5),(10,.successor 1),(19,.successor 3),(2134,.both 4 5),(150,.successor 5),(2134,.both 6 7),(6253,.late 5 8),(1837,.slope 2 3)],0x1000000044cd63c6100000003c9b11f8100000003b2cda1b100000003043e2221000000023c0d08c100000001fa7299c100000001f9ec8d810000000354437d1100000002eb5fefe100000001caf53fe100000002828a574100000001ff67fe2100000000f92ea0a10000000233d5f7e100000001caf53fe100000000ec153dc100000001b4f878910000000147b565610000000083155bc100000000c4a5b4010000000083155bc1000000000000000,0x3ef50000000006300000000280801800000200,8⟩,
  ⟨⟨[0,0,1,3,5,11,11,43],⟨[0,1,2,3,5],[]⟩⟩,[(1879,.height 6),(2690,.height 7),(78326,.vote 0 1),(14423,.vote 3 4),(120,.both 2 3),(1751,.both 4 5),(811,.successor 5)],0x1000000030e2919c100000002debb14e1000000024f5a06a100000001e2af83c10000000195bf5f4100000001665ee4f1000000024f7b6c3100000001e3e33611000000010ccb090100000001d1fb1d5100000001666e3e0100000000a1423461000000016678e1c1000000010cd7d331000000006b846a01000000016678e1c1000000010cd7d331000000006b846a0100000000a157bfb1000000006b8ea561000000000000000,0xc0,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,47],⟨[0,1,2],[3]⟩⟩,[(30652,.vote 0 1),(27180,.vote 3 4),(31795,.vote 4 5),(2571,.vote 6 7),(240,.both 4 5),(240,.both 6 7),(7321,.late 3 8)],0x1000000072ab5be0100000006c30fc9a10000000661a28c0100000005946baf0100000004c515f301000000045bf5f7a10000000401e7bd0100000003385358010000000372380c0100000002a15a6b01000000027c7f5c0100000004b555870100000003eabebc0100000002538c5a0100000002841e3d0100000001b3ac080100000001962ffc010000000024db0f01000000000ebe0601000000000ebe0601000000000000000,0xe06b4830000003134d243000422221800004000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,47],⟨[0,1,2,3],[5]⟩⟩,[(77052,.vote 0 1),(6067,.vote 3 4),(3376,.both 4 5),(1688,.successor 5),(3376,.both 6 7),(8441,.late 5 8)],0x10000000697d10821000000058a70e40100000004bf3ca9c10000000474bb8f010000000396aedf010000000305c5b40100000002b35a9f010000000407ccf2c100000003a545a801000000020682228100000002e100dc2100000002b35a9f01000000013725de010000000237c3f321000000020682228100000000cf6e940100000002066fd30100000000cf5fee0100000000cf5fee01000000000000000,0xc08080000,6⟩,
  ⟨⟨[0,0,1,3,5,11,11,47],⟨[0,1,2,3,5],[]⟩⟩,[(1766,.height 6),(2528,.height 7),(79086,.vote 0 1),(14213,.vote 3 4),(1645,.both 4 5),(762,.successor 5)],0x100000002e504b54100000002aa6b9f21000000022bc3313100000001cf25fdc100000001835c22c10000000150d4e3510000000249e1e98100000001c6b919b100000000fca0da0100000001b44e26310000000150d2db010000000097925b21000000015ac083d100000000fc9f286100000000650d240100000000fc9f286100000000650d240100000000650bc921000000000000000,0x60,7⟩,
  ⟨⟨[0,0,1,3,5,11,11,63],⟨[0,1,2],[5]⟩⟩,[(1141,.height 6),(82706,.vote 0 1),(602,.vote 4 5),(3947,.vote 5 6),(1618,.both 2 3),(2796,.wait 6 7 6),(7190,.late 5 8)],0x100000005d9f7ffe100000005ce0bdaf1000000051877bb610000000555307b81000000049282a5e100000004f40721a100000004375eab4100000003a64c9f8100000003cc4ca50100000003355fee810000000266a360c1000000028a069ad10000000210b03d01000000017923da0100000001ebb89b01000000017923da0100000000fb6d3c0100000000f048ab01000000000000000,0x300020006002,6⟩,
  ⟨⟨[0,0,1,3,5,11,11,63],⟨[0,1,2,5],[]⟩⟩,[(2545,.height 6),(2545,.height 7),(83199,.vote 0 1),(9077,.vote 3 4),(2635,.vote 5 6)],0x100000003b66e8c01000000036d9e6901000000032408850100000002ad84dbe100000003540f710100000002c26f2b010000000230cee501000000024681180100000001e56b9401000000016c10af01000000016c10af010000000123408c0100000000da7069010000000123408c0100000000da7069010000000091a046010000000091a04601000000000000000,0x8,5⟩,
  ⟨⟨[0,0,1,3,5,11,11,75],⟨[0,1,2],[]⟩⟩,[(3416,.height 4),(30746,.height 7),(15804,.vote 4 6),(9039,.vote 5 6),(13665,.gap 4 6),(13665,.nested 5 6),(13665,.successor 6)],0x100000018d0fe93c100000016e84d98c100000014ff9c9dc10000001a16cd8f4100000014ff9f5ce10000000f4589acc10000000d5cd8b1c10000000d5cda8681000000112e38d3010000000d5cd6dd0100000005ba12f10100000014ff9f5ce1000000112e3e5141000000098b797ae10000000cb9f13401000000098b74e70100000003d161f6010000000cb9f6b241000000098b797ae100000003d1659f8100000005ba12f10100000003d161f601000000000000000,0x300000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,3,5,11,11,79],⟨[0,1,2],[]⟩⟩,[(1540,.height 4),(31795,.height 7),(16989,.vote 4 6),(7881,.vote 5 6),(15128,.gap 4 6),(13334,.nested 5 6),(13334,.successor 6)],0x1000000186a6f1581000000168d8f018100000014b0b6408100000019a861208100000014b0bf68410000000f1a1d57810000000d3d4496810000000d3d48400100000010f70868010000000d3d4f930100000005c9dde90100000016b6d6f021000000115dbab08100000009d0960bc10000000dbdabae8100000009d09f3381000000042058ce010000000950573c4100000003b9b8d50100000003b9c02801000000000000000,0x8084000,5⟩,
  ⟨⟨[0,0,1,3,5,11,11,95],⟨[0,1,2],[]⟩⟩,[(27074,.height 7),(10990,.vote 4 5),(30995,.vote 5 6),(7735,.gap 2 3),(15471,.nested 5 6),(7735,.successor 6)],0x1000000175770864100000014e9ac5051000000133d16c1010000001a15f57ec10000001436789ca1000000114a40ba410000000f20f5a9410000000f20ec81810000000cd2bf4d0100000008a519f481000000067bd28d01000000159e3581e10000000fa306c7c10000000ace72c1210000000a5fc5ee01000000067be1330100000004529622010000000452927881000000000000000,0x2480000,4⟩,
  ⟨⟨[0,0,1,3,5,11,11,107],⟨[0,1,2],[]⟩⟩,[(30670,.height 7),(10035,.vote 4 5),(43961,.vote 5 6),(15335,.gap 4 6)],0x1000000164797a1010000001490dabc0100000012da1dd7010000001490dabc01000000112360f2010000000db5e728010000000bff2a43010000000a486d5e01000000112360f2010000000db5e7280100000006daf3940100000017ee2a570100000013f3d4fb010000000a486d5e010000000f6ca40d010000000cda88b58100000006daf39401000000052436af01000000036d79ca01000000000000000,0x10000200000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,11,111],⟨[0,1,2],[]⟩⟩,[(30628,.height 7),(10091,.vote 4 5),(43968,.vote 5 6),(15314,.gap 4 6)],0x1000000163fc81e010000001489a5080100000012d381f2010000001489a50801000000111d5edc010000000db118b0010000000bfaf59a010000000a44d28401000000111d5edc010000000db118b00100000006d88c580100000019a3ee360100000013f0d3f0010000000a44d2840100000011f87067010000000cd607250100000006d88c5801000000036c462c01000000000000000,0x10000200000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,11,127],⟨[0,1,2],[]⟩⟩,[(22341,.height 7),(35617,.vote 4 5),(42042,.vote 5 6)],0x10000001678a157010000001678a1570100000013f972f80100000013f972f801000000117a449901000000117a4499010000000efb163a010000000c7be7db010000000c7be7db0100000009fcb97c01000000077d8b1d010000000efb163a010000000c7be7db01000000077d8b1d0100000009fcb97c01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,15,3],⟨[0,1,2],[]⟩⟩,[(10763,.height 7),(53762,.vote 0 1),(267,.vote 4 5),(6895,.vote 5 6),(11738,.vote 6 7),(3248,.both 4 5),(6052,.both 5 6),(7276,.nested 6 7)],0x10000000937b6bf8100000008932156b100000007ca462a4100000007ef97a80100000006ab94e7e1000000063b05500100000005980e900100000004ad4abf8100000004e9df51e100000003e5ad94210000000256a15881000000038d5b6a4100000001f2dbd32100000001f2ccc60100000000c7871a0100000005b5d6ca8100000004ac29c24100000004d17b400100000003f13c0ce100000002ddb5b5010000000256b5718100000002934a03e100000001f2dbd32100000000c793248100000001fe4c31a100000000c78f288100000000c7831e01000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,15,5],⟨[0,1,2],[]⟩⟩,[(4558,.height 7),(60344,.vote 0 1),(1259,.vote 3 4),(10836,.vote 5 6),(19112,.vote 6 7),(343,.both 4 5),(1430,.both 5 6),(1694,.nested 6 7),(424,.slope 4 5)],0x100000003aafca96100000004042883110000000374ea44e1000000032c4f54f100000002ec684c21000000035e28a03100000002e594b4b10000000273bd0ea1000000025cb22dd100000001fd1a9ce100000001751cacc1000000013a43b7d100000000feaaca4100000000fe8a6ac100000000a3e120010000000130a67cd100000000f358cea100000000bcc765e100000000cea4203100000000a800c4b1000000008819aea100000000715ad6a1000000002d5a6cc1000000004b66c7e1000000002d64d521000000002d54a561000000000000000,0x141fe0541f01ff3fe001eff80fec46f1e040344400304108000000700007380e838fa88006104005c0000000000e37688010083600000d8000800,15⟩,
  ⟨⟨[0,0,1,3,5,11,15,7],⟨[0,1,2],[]⟩⟩,[(5506,.height 7),(65551,.vote 0 1),(951,.vote 3 4),(8807,.vote 5 6),(12152,.vote 6 7),(32,.both 4 5),(2597,.both 5 6),(3042,.nested 6 7),(1362,.slope 4 5)],0x100000003a3546061000000041247d601000000038a718781000000030b547f7100000002e21466210000000376f87a410000000317155bc10000000296ab6a6100000002880d975100000002283ad0e10000000169e24721000000011904f52100000001141af32100000001141d2801000000008cfdc00100000001567a878100000000f49c462100000001299d3bc100000000efb22a6100000000c7c070e1000000004fe6c721000000002cdb6e21000000004fe49c21000000004fe66001000000000000000,0x352004206103030003790818400000de4010000002002,8⟩,
  ⟨⟨[0,0,1,3,5,11,15,11],⟨[0,1,2],[]⟩⟩,[(6266,.height 7),(64498,.vote 0 1),(998,.vote 3 4),(9609,.vote 5 6),(11023,.vote 6 7),(2809,.both 5 6),(3289,.nested 6 7),(1508,.slope 4 5)],0x10000000480d41ca1000000049a56eb8100000003e7115d8100000003eafd10b10000000357227ce100000003eede45810000000366bda3810000000301f3aee100000003214d8c910000000281a2a22100000001ab0510210000000140c0f1410000000140c0f1410000000140cacd8100000000aa58660100000001419b78b10000000102ed17e10000000102ea7ce10000000122445a9100000000d7c5a3210000000056544421000000002b1d08a1000000005641f4a1000000005649d801000000000000000,0x1610c4622002d223000005c80000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,3,5,11,15,15],⟨[0,1,2],[]⟩⟩,[(5508,.height 7),(64373,.vote 0 1),(594,.vote 3 4),(11557,.vote 5 6),(13467,.vote 6 7),(1663,.both 5 6),(1946,.nested 6 7),(893,.slope 4 5)],0x100000004369ac2e1000000046f775c4100000003d1e19041000000039c8435110000000349357c2100000003efb8b941000000036baf744100000002fc8fe72100000002da18c3b10000000263f5176100000001caa9ed61000000013e9765710000000131ed4cc1000000013203d80100000000cbd1bc010000000099160cf100000000991ab321000000007fa764310000000033067561000000001981416100000000330dc8610000000033190e01000000000000000,0x2a610c4310c0c0000bc8862050017a8880280140040,8⟩,
  ⟨⟨[0,0,1,3,5,11,15,21],⟨[0,1,2],[5]⟩⟩,[(55547,.vote 0 1),(2658,.vote 3 4),(5229,.vote 4 5),(15992,.vote 5 6),(14698,.vote 6 7),(1,.both 5 6),(1392,.both 6 7),(4482,.late 5 8)],0x100000004c943c9a1000000052efd671100000004ad28b111000000040db26c6100000003d549902100000003d258fa41000000034f30794100000002cef666e1000000024ac94c110000000212684ca100000001c2c887a1000000010c4c2d1100000000b6c9d541000000010c24dd0100000000b6aa620100000000f7af724100000000cfdc224100000000aaf740e1000000005573c3a100000000000fb9a1000000000000000,0x4210840ffb090400079820018202104c00000048200180000240000900000001ac9a0024000330000002,14⟩,
  ⟨⟨[0,0,1,3,5,11,15,21],⟨[0,1,2,5],[]⟩⟩,[(970,.height 5),(970,.height 6),(970,.height 7),(75011,.vote 0 1),(12522,.vote 3 4),(972,.vote 4 5),(4360,.vote 5 6),(4223,.vote 6 7)],0x10000000246f64801000000020f754c0100000001f3b4ce0100000001bc1dd90100000001f388dc0100000001a0476201000000014d05e80100000000f9c46e0100000000c243720100000000a682f40100000000d4d26c01000000008ac276010000000053417a01000000003780fc01000000011584ec0100000000de03f00100000000a682f401000000003780fc01000000003780fc01000000000000000,0x42200ffec0021d0263096300ce680,13⟩,
  ⟨⟨[0,0,1,3,5,11,15,23],⟨[0,1,2],[5]⟩⟩,[(181,.height 5),(66954,.vote 0 1),(2658,.vote 4 5),(10775,.vote 5 6),(9365,.vote 6 7),(1516,.both 5 6),(2993,.both 6 7),(5558,.late 5 8)],0x100000004452ec181000000052222eba1000000048d2e2a2100000003cee4b361000000041421c85100000004503a6c5100000003b253f4210000000314827aa100000001f16cd62100000001dcb2baf100000001a631c66100000001e5259f9100000001488be06100000000e27315d1000000009f5bafa10000000184930d7100000001366f6bc100000000677a672100000000677a9d81000000000000000,0x2404082060204001208104084000904080000026726800009002,8⟩,
  ⟨⟨[0,0,1,3,5,11,15,23],⟨[0,1,2,5],[]⟩⟩,[(1340,.height 5),(1340,.height 6),(1340,.height 7),(79259,.vote 0 1),(8769,.vote 3 4),(4292,.vote 5 6),(3661,.vote 6 7)],0x100000002b21428010000000265674001000000023f10cc0100000001f263e40100000002b2142801000000023f10cc0100000001cc0d700100000001590a1401000000010c5d2c0100000000e606b80100000000ff95b00100000000bfb044010000000073035c01000000004cace8010000000132b3a00100000000e606b801000000004cace801000000004cace801000000000000000,0x1060c400,8⟩,
  ⟨⟨[0,0,1,3,5,11,15,31],⟨[0,1,2],[5]⟩⟩,[(499,.height 5),(72843,.vote 0 1),(1707,.vote 4 5),(8192,.vote 5 6),(4952,.vote 6 7),(140,.successor 4),(1790,.both 5 6),(3799,.both 6 7),(6080,.late 5 8)],0x100000004310f19210000000585292eb100000004c77e1b4100000003a75340810000000416c704b10000000497d3450100000003df9aa001000000033ee36f2100000001f249cac100000001e4c42ad1000000019f6f3ce100000001fe8a3861000000015a3d8a2100000000cfc622b1000000008a7c8961000000019f6dd301000000008a762a21000000008a817ec1000000000000000,0x223080108411024000011840002,7⟩,
  ⟨⟨[0,0,1,3,5,11,15,31],⟨[0,1,2,5],[]⟩⟩,[(1419,.height 5),(1419,.height 6),(1419,.height 7),(79302,.vote 0 1),(8104,.vote 3 4),(5799,.vote 5 6),(2538,.vote 6 7)],0x100000002dac3320100000002899110010000000260f7ff01000000020fc5dd0100000002dac332010000000260f7ff0100000001e72ccc01000000016d619901000000011c2f770100000000f3966601000000010ea71c0100000000cafd55010000000079cb3301000000005132220100000000f396660100000000513222010000000051322201000000000000000,0x418861880,8⟩,
  ⟨⟨[0,0,1,3,5,11,15,43],⟨[0,1,2],[5]⟩⟩,[(79511,.vote 0 1),(6944,.vote 3 4),(965,.vote 4 5),(1836,.vote 6 7),(2068,.both 4 5),(2068,.both 6 7),(6607,.late 5 8)],0x1000000049b410c81000000053f9f1841000000047e3eb701000000038e209ee1000000033b01b4c1000000032c71c44100000002aa95234100000002316b0ac10000000376c2da01000000035e831741000000023d1b03c100000002316b0ac1000000011c4cb7c100000001ee501dc1000000010c6bca810000000145a64221000000013d92c141000000007f078081000000007f078081000000000000000,0x800c008428000c000800000002,7⟩,
  ⟨⟨[0,0,1,3,5,11,15,43],⟨[0,1,2,5],[]⟩⟩,[(1478,.height 6),(2115,.height 7),(79823,.vote 0 1),(14570,.vote 3 4),(1376,.both 4 5),(638,.successor 5)],0x100000002d90cb801000000026bfccc01000000024a1fc10100000001d112fc010000000183968501000000014428ba010000000119e0870100000001ea25a301000000017c69cd0100000000d35baa810000000119cd8b01000000007ed6410100000000d34bd881000000005483be01000000012220bc0100000000d35e28010000000054926401000000005485bc01000000000000000,0x221000c0,8⟩,
  ⟨⟨[0,0,1,3,5,11,15,47],⟨[0,1,2],[5]⟩⟩,[(77162,.vote 0 1),(8750,.vote 3 4),(1555,.vote 4 5),(2507,.both 4 5),(683,.successor 5),(2507,.both 6 7),(6836,.late 5 8)],0x100000004e2dc1641000000057cd5003100000004b3fb0c4100000003d80bb2e1000000036f468d51000000030641b961000000028a672e61000000022ca2444100000003959c70210000000316bd8b7100000001d274c331000000023b578f9100000001077737d100000001d274c33100000000db2b63e10000000180fd0cb10000000099fed1e10000000099fed1e1000000000000000,0x3010140060000000002,7⟩,
  ⟨⟨[0,0,1,3,5,11,15,47],⟨[0,1,2,5],[]⟩⟩,[(1366,.height 6),(1955,.height 7),(79729,.vote 0 1),(14590,.vote 3 4),(26,.vote 4 5),(472,.vote 5 6),(1272,.both 4 5),(589,.successor 5)],0x100000002b2e65501000000024ccf9881000000023d3cf2d100000001c9d39e410000000173bb7f0100000001391c2c01000000011203918100000001cf923301000000015fb0c88100000000c3686a010000000105f43c01000000007537350100000000c35f1cc1000000004e29c40100000000c35f1cc1000000004e29c401000000004e225301000000000000000,0x400001b0,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,3,5,11,15,63],⟨[0,1,2],[5]⟩⟩,[(87749,.vote 0 1),(555,.vote 4 5),(2261,.wait 6 7 6),(7962,.late 5 8),(1473,.slope 6 7)],0x100000004d3424ac1000000056dec4961000000048a4bcd81000000040c3653b100000003acdcdc9100000004898363c100000003a5b7f5c100000002c7fddd21000000032b55060100000002c7fddd2100000001df4c78f100000001fbac9981000000016ae46401000000016ae4640100000000f1ed980100000000e1cbeec1000000000000000,0x2000000002,5⟩,
  ⟨⟨[0,0,1,3,5,11,15,63],⟨[0,1,2,5],[]⟩⟩,[(1928,.height 6),(1928,.height 7),(85605,.vote 0 1),(10538,.vote 3 4)],0x10000000295ed200100000002279af00100000002279af00100000001b948c001000000024c61000100000001de0ed001000000016fbca00100000001de0ed001000000016fbca0010000000113cd780100000000dca4600100000000a57b480100000000a57b4801000000006e523001000000006e523001000000000000000,0x10,6⟩,
  ⟨⟨[0,0,1,3,5,11,15,79],⟨[0,1,2],[]⟩⟩,[(21409,.height 7),(20148,.vote 4 5),(26889,.vote 5 6),(373,.successor 3),(10891,.gap 4 6),(10145,.both 5 6),(9772,.successor 6),(373,.slope 1 2)],0x10000000fc802e5410000000ea5c2b2410000000d6e2aa14100000010ea340b210000000fbd47e92100000009c7626e41000000088fca5d4100000008851969e10000000839bcebc10000000839ba699100000003bc1b0ca10000000c613fca11000000064b4dba81000000064b5400010000000299dfde01000000074d865d41000000026f2b1da1000000026f302201000000000000000,0xc23000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,15,95],⟨[0,1,2],[]⟩⟩,[(16651,.height 7),(30439,.vote 4 5),(31778,.vote 5 6),(194,.successor 1),(5287,.both 2 3),(10767,.both 5 6),(4884,.successor 6)],0x10000000e35b945910000000cf0e543710000000ba645018100000010d11f55410000000e3bb4a8e10000000a5b8a9f710000000910e1a8210000000910e5c221000000067e8133a10000000533c6977100000003e616db610000000a67688ff100000006845c5cf100000003f1f83f0100000002a1502a010000000295602061000000000000000,0x1020000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,15,111],⟨[0,1,2],[]⟩⟩,[(17513,.height 7),(15258,.vote 4 5),(53425,.vote 5 6),(1054,.successor 3),(8954,.both 4 5),(1513,.both 5 6),(1228,.successor 6),(1054,.slope 1 2)],0x10000000efb5142810000000e4a47dda10000000d374026a10000000d9bb7cde10000000c244414e100000009fe35e96100000008eb2e326100000007d82a5d210000000c803d90010000000a2bc14d7100000005b2132ba1000000084415cb0100000003f7ff15e1000000073c4e695100000003a3d5ce010000000226028641000000000000000,0x40200800000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,15,127],⟨[0,1,2],[]⟩⟩,[(16549,.height 7),(35619,.vote 4 5),(47832,.vote 5 6)],0x100000010a53c770100000010a53c77010000000ecbc3f8010000000ecbc3f8010000000cf24b79010000000cf24b79010000000b18d2fa01000000093f5a7b01000000093f5a7b010000000765e1fc01000000058c697d01000000093f5a7b01000000058c697d01000000058c697d0100000003b2f0fe01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,3],⟨[0,1,2],[]⟩⟩,[(1933,.height 5),(3684,.height 7),(64802,.vote 0 1),(19966,.vote 3 4),(7682,.vote 6 7),(1933,.wait 6 7 7)],0x1000000041a9774610000000447852ea100000003ac010a01000000034b3e0d6100000002bc64f8410000000316406cc100000002bc64f8410000000228f013e10000000228eb104100000001ba54a5e1000000014bbe3b8100000001d4d826c10000000170a1b92100000001147809f1000000006e9166c1000000022909260100000001f1bb6f0100000001ba6db8010000000170b0c4010000000170b0c401000000011484930100000000dd36dc0100000000a5e92501000000006e9b6e0100000000a5e92501000000006e9b6e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,5],⟨[0,1,2],[]⟩⟩,[(3691,.height 7),(55572,.vote 0 1),(26572,.vote 3 4),(2349,.vote 4 5),(8068,.vote 6 7),(57,.both 3 4),(57,.successor 4),(826,.both 5 6),(2252,.nested 6 7),(4,.slope 1 2),(553,.slope 5 6)],0x1000000031c4e4161000000036432f93100000002e8a1ac3100000002491818c100000001f17984f100000001f18a86b100000001ba989f7100000001743fd0210000000177e0db7100000001497309c100000000f70fb8410000000149879f71000000011292f19100000000cde6c5d10000000052571a0100000001f1a869a1000000019f42a9a100000000fa719c6100000000fa7692b100000000d147dca100000000a6660f21000000007b9948c1000000005261844100000000a4cac571000000007b9948c10000000052618441000000000000000,0x104004608060c4000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,3,5,11,21,7],⟨[0,1,2],[]⟩⟩,[(1109,.height 5),(2732,.height 7),(62921,.vote 0 1),(21763,.vote 3 4),(1210,.vote 4 5),(9156,.vote 6 7),(39,.successor 4),(1070,.both 6 7)],0x1000000035488b7e1000000036ee325d10000000302213131000000028a23e511000000021f9d3a71000000022d534e2100000001e4cbef410000000197b0ed5100000001a300d4e1000000015834b9410000000106b20641000000014f45eb6100000001023e85c100000000cbd28ef1000000006399bac10000000175153a8100000000f62afe8100000000d3949021000000009eb09a71000000005f346661000000003f7e90c1000000005f2fad01000000003f751e01000000000000000,0x4003010000000020084000010000000080000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,3,5,11,21,11],⟨[0,1,2],[]⟩⟩,[(296,.height 5),(296,.height 6),(2366,.height 7),(58781,.vote 0 1),(25448,.vote 3 4),(12813,.vote 6 7)],0x100000002a508500100000002a5085001000000025067460100000001fbc63c0100000001a725320100000001ead64c01000000019ead3a01000000015284280100000001b8067c01000000016bdd6a01000000011fb45801000000014194380100000000f56b260100000000a942140100000000876234010000000043bfc0010000000038752001000000002a57d8010000000021dfe001000000001967e8010000000010eff0010000000010eff001000000000000000,0x24201c2f01f03984000284030a79a12800000fffff3ff9fb6a021f7fbffbffff7ffff7ffffbffffcffffcffff37d8187007fffffff3ffffff3fffff3ffff3fff9ec07ff7fffbfffff7fffffbfffffdfffffefffffcfffff2fa0101bf7fdffeffffdfffffcfffff9ffff9fffe7780ffeffffffffcfffffff9ffffff3fffffae001fffbfffffbffffff7ffffff7fffffffcfffffff9ffffff9fffffe7700033ffffffff9fffffff9ffffff3ffffe7fffcfffcfa807fdffdfffbffffff9fffffe7ffffe7ffff3b4001fff7fffff7ffffff7ffffffbffffffefffffffdfffffffbffffff9fffffe7ffffe6fc07800fff7fffeffffffbffffffbffffffbfffffff3ffffff9fffffe7ffffe778000a0000,45⟩,
  ⟨⟨[0,0,1,3,5,11,21,15],⟨[0,1,2],[3]⟩⟩,[(48160,.vote 0 1),(29873,.vote 3 4),(2324,.vote 4 5),(12357,.vote 6 7),(101,.successor 4),(928,.both 5 6),(1822,.both 6 7),(4436,.late 3 8)],0x1000000041a8abf1100000003e3cb13f100000003a62d0471000000031cb6471100000002a2910e71000000024bef4951000000026ef8be510000000217861f51000000023c2435e100000001de7f6f4100000001736a6841000000018c816a11000000016b5af391000000010bccf9f1000000009d3cb0c100000000e3e9ef61000000008e6e6571000000005567b5610000000038f106c1000000003900e401000000000000000,0x82018a4060c100004018a000002401000000050000000000001800,8⟩,
  ⟨⟨[0,0,1,3,5,11,21,15],⟨[0,1,2,3],[5]⟩⟩,[(65629,.vote 0 1),(17838,.vote 3 4),(1722,.vote 5 6),(7207,.vote 6 7),(126,.successor 4),(1157,.both 5 6),(2273,.both 6 7),(4048,.late 5 8)],0x100000003654effd100000002ede3b5d1000000023acb8c41000000026b8b679100000002ffb77e71000000028bfcbfb10000000211651061000000018c86182100000001806b5ef1000000012553590100000001844d735100000001306ad75100000000e3beb431000000006f2039a100000000f8be1b0100000000d537bba1000000006a9acee1000000004712e5c1000000004711f021000000000000000,0x80021000000000000800000000000006,8⟩,
  ⟨⟨[0,0,1,3,5,11,21,15],⟨[0,1,2,3,5],[]⟩⟩,[(1031,.height 5),(1031,.height 6),(1031,.height 7),(74852,.vote 0 1),(16462,.vote 3 4),(2407,.vote 5 6),(3185,.vote 6 7)],0x100000001f573950100000001d7f45001000000019cf5c6010000000212f2da0100000001ba750b010000000161f73c010000000126f8b20100000000ebfa280100000000b0fb9e010000000109796d0100000000ce7ae30100000000937c5901000000003afe8a0100000000ce7ae30100000000b0fb9e0100000000587dcf01000000003afe8a01000000003afe8a01000000000000000,0x110fe0a000000,11⟩,
  ⟨⟨[0,0,1,3,5,11,21,21],⟨[0,1,2],[]⟩⟩,[(3958,.height 7),(63718,.vote 0 1),(26204,.vote 3 4),(673,.vote 4 5),(1490,.vote 6 7),(2436,.nested 6 7),(1522,.slope 5 6)],0x100000002b8dbff0100000002b8dbff0100000002479ebd0100000001d6617b0100000001652439010000000170d42a81000000014548b4810000000105536a01000000017f4a8f01000000013998c3010000000105536a01000000015c5bb00100000001224c680100000000d9b94e01000000005716ec010000000082b108010000000057259201000000002b9a1c01000000005725920100000000ae2dd8010000000082a26201000000005716ec01000000000000000,0x180014408002000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,3,5,11,21,23],⟨[0,1,2],[]⟩⟩,[(1521,.height 5),(1521,.height 6),(1521,.height 7),(65539,.vote 0 1),(25576,.vote 3 4),(2543,.vote 4 5),(1778,.vote 6 7)],0x100000003e8df250100000003e8df2501000000036652bc0100000002e3c65301000000026139ea01000000027e3cac01000000022734660100000001b3295e0100000001b3295e01000000015c211801000000010518d201000000017923da0100000001221b940100000000d994af01000000005708460100000001221b940100000000d994af01000000005708460100000000828c69010000000057084601000000000000000,0x3140030400000,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,31],⟨[0,1,2],[]⟩⟩,[(199,.height 5),(1130,.height 6),(2036,.height 7),(65109,.vote 0 1),(26710,.vote 3 4),(4351,.vote 6 7),(465,.slope 5 6)],0x100000002bf9c830100000002bf9c8301000000025f56840100000001ff108501000000019eca860100000001d9034f01000000018bc3eb01000000013e84870100000001a99b1401000000015c545d01000000010f0da601000000015afc2001000000010dbcbc0100000000c07d58010000000074803801000000002f85870100000000260d36010000000025fe9001000000000000000,0xc80a0c0000606820003000000010,8⟩,
  ⟨⟨[0,0,1,3,5,11,21,43],⟨[0,1,2],[3]⟩⟩,[(40792,.vote 0 1),(33746,.vote 3 4),(16442,.vote 4 5),(4959,.vote 6 7),(114,.late 3 7),(3948,.late 3 8)],0x1000000040c25e80100000003cdb5b2c10000000397eeee010000000323b7f40100000002af80fa0100000002a0519d81000000028e5a09c10000000235d31301000000029f1c3301000000023e8cf60100000001ca55fc0100000001f653dec100000001c3d010010000000152dc0c0100000000e1e80801000000000d0bd8010000000009c8e201000000000685ec01000000000000000,0x298a98410111000080000006000,8⟩,
  ⟨⟨[0,0,1,3,5,11,21,43],⟨[0,1,2,3],[5]⟩⟩,[(699,.height 6),(54117,.vote 0 1),(25627,.vote 3 4),(15410,.vote 4 5),(332,.vote 5 6),(1214,.vote 6 7),(2601,.late 5 8)],0x1000000033239550100000002d3cf6901000000024d6a66a10000000216fb910100000002258a210100000001cfc3c141000000017915340100000001250efd410000000161058901000000012022350100000001741377010000000129a92c0100000000df3ee1010000000094d496010000000028036da1000000003bfee3010000000027ff4201000000000000000,0x80341a58604204080004000000e,8⟩,
  ⟨⟨[0,0,1,3,5,11,21,43],⟨[0,1,2,3,5],[]⟩⟩,[(1519,.height 6),(1519,.height 7),(64362,.vote 0 1),(22044,.vote 3 4),(8771,.vote 4 5),(1786,.vote 5 6)],0x100000002b07ee201000000025993e8010000000202a8ee010000000205dfaf0100000001b296e2010000000154d2fa01000000015babe8010000000121b9ec0100000000d94b710100000000d94b710100000000add5f40100000000826077010000000056eafa0100000000add5f40100000000826077010000000056eafa01000000000000000,0x80,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,47],⟨[0,1,2],[5]⟩⟩,[(54052,.vote 0 1),(23663,.vote 3 4),(16501,.vote 4 5),(2177,.vote 6 7),(3,.late 5 7),(3603,.late 5 8)],0x1000000033166a28100000003a04247010000000339172501000000029a7e30c1000000026ac0e101000000027b97ea010000000218a8088100000001b882ff0100000001b92ff7c1000000018972a801000000015f591181000000020369cd01000000019c54a40100000001353f7b0100000000ce2a5201000000000041eb0100000000002bf201000000000000000,0xa021a8014000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,47],⟨[0,1,2,5],[]⟩⟩,[(1400,.height 6),(1400,.height 7),(67498,.vote 0 1),(22924,.vote 3 4),(6779,.vote 4 5)],0x10000000258d098010000000208b4c80100000001b898f80100000001687d280100000001687d280100000001406f4001000000010b076001000000015b233001000000010b07600100000000c845880100000000c845880100000000a037a001000000007829b80100000000501bd001000000007829b80100000000501bd001000000000000000,0x2000080,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,63],⟨[0,1,2],[3]⟩⟩,[(55237,.vote 0 1),(31345,.vote 3 4),(9261,.vote 6 7),(6,.late 3 7),(4150,.late 3 8)],0x1000000042d9f3e0100000003edbd238100000003b6b7ca01000000033fd0560100000002c8e8e20100000002bfb43d0100000002c8bcf0010000000252016e0100000002c914d40100000002522d600100000001db45ec010000000211c76f8100000001daee0801000000016432860100000000ed770401000000000057e401000000000000000,0x200004000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,63],⟨[0,1,2,3],[5]⟩⟩,[(5,.height 6),(68867,.vote 0 1),(23393,.vote 3 4),(4580,.vote 6 7),(3156,.late 5 8)],0x1000000032d80d60100000002d310fb010000000242292a51000000021e314501000000025ae5cc01000000020fac3a8100000001c3c16a0100000001edd2d88100000001c3e609010000000169762e0100000001c3782c0100000001692cf001000000010ee1b40100000000b49678010000000000493e01000000000000000,0x1c0000,9⟩,
  ⟨⟨[0,0,1,3,5,11,21,63],⟨[0,1,2,3,5],[]⟩⟩,[(1484,.height 6),(1484,.height 7),(71912,.vote 0 1),(23148,.vote 3 4),(1972,.vote 6 7)],0x10000000227f2d40100000001d3088c01000000017e1e4401000000017e1e44010000000153a92001000000012933fc0100000001a89368010000000153a9200100000000febed80100000000d449b40100000000a9d49001000000007f5f6c010000000054ea48010000000054ea4801000000000000000,0x80,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,85],⟨[0,1,2],[]⟩⟩,[(6620,.height 7),(32184,.vote 0 1),(30344,.vote 3 4),(18541,.vote 4 5),(8463,.vote 5 6),(8,.successor 1),(158,.successor 2),(224,.both 3 4),(299,.successor 4),(3161,.both 5 6)],0x100000006ce8da9a100000006ce7d8781000000060c5eb481000000054a3ffad1000000048813768100000004880d9f3100000003c5efc0e10000000303ca21e10000000241a9d15100000001e092d151000000017f82b6a100000003c144f15100000003603c105100000002cc359cc1000000017acca8010000000184522351000000012342765100000000c22b08a1000000000000000,0xd6b0420080000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,87],⟨[0,1,2],[]⟩⟩,[(5797,.height 7),(40039,.vote 0 1),(29935,.vote 3 4),(12555,.vote 4 5),(3238,.vote 5 6),(880,.successor 2),(120,.successor 3),(1759,.successor 4),(3278,.both 5 6),(2398,.successor 6)],0x10000000675068a31000000066e13000100000005b2816c0100000004f0278361000000042da2a4010000000426bdfea1000000036b25954100000002a8b6314100000001e63348610000000184ecf0610000000123bc13c10000000343d5f48100000002883d0d8100000001e639def100000000c27e0a010000000123adeb6100000000c27d0ec1000000000000000,0x35ac8810000,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,95],⟨[0,1,2],[]⟩⟩,[(4879,.height 7),(44107,.vote 0 1),(27271,.vote 3 4),(12870,.vote 4 5),(4167,.vote 5 6),(1018,.successor 4),(2844,.both 5 6),(1826,.successor 6),(1018,.slope 2 3)],0x100000004f4f550c100000005637a860100000004d7e3a901000000046f67dcc100000003c0b5ef01000000035756964100000002cbc6cc81000000026352138100000001b4b51fc1000000015d5c48c10000000105fc5e8100000002a8cf7ba1000000021d389ea100000001b4bcd26100000000aeb1ae0100000000aeb22d81000000000000000,0x342100000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,3,5,11,21,127],⟨[0,1,2],[]⟩⟩,[(5116,.height 7),(65244,.vote 0 1),(29639,.vote 3 4)],0x10000000492f5a0010000000492f5a001000000040096ec01000000036e38380100000002dbd98401000000036e38380100000002dbd9840100000002497ad00100000002dbd9840100000002497ad00100000001b71c1c0100000002dbd9840100000002497ad00100000001b71c1c010000000124bd6801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,3],⟨[0,1,2],[]⟩⟩,[(7152,.height 7),(58604,.vote 0 1),(9232,.vote 3 4),(6057,.vote 5 6),(11604,.vote 6 7),(66,.successor 2),(99,.successor 3),(132,.successor 4),(2702,.both 5 6),(4350,.nested 6 7)],0x100000005f2ffe54100000005ff3ea9410000000552aea2c100000005028fdf2100000004623e9ca10000000553a620e100000004b26eddc100000003c1fa784100000003219e556100000002814d12e100000001e1002fc100000002165b61810000000190ccecf100000000a054ec01000000032181bf4100000002d15af2c100000002813c2f2100000002311562a1000000028145a3c100000001e0fbb44100000001409f916100000000f078c4e100000000a05657c100000000f06dc86100000000a04f04c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,5],⟨[0,1,2],[]⟩⟩,[(4535,.height 7),(56415,.vote 0 1),(23795,.vote 3 4),(338,.vote 4 5),(10382,.vote 6 7),(2791,.nested 6 7),(1744,.slope 5 6)],0x1000000033268f081000000038242d58100000002ec8d0741000000022eea468100000001c1216ac100000002144a7ac1000000017e94ac81000000012b6b9c8100000001cb1f6681000000018f3bfac1000000012b6b9c81000000014ca4400100000000f97b30010000000063cae00100000001c131e581000000015d6187410000000095c0cac100000000c7a63ac10000000063d5dc810000000031f06c810000000095c0cac10000000063d5dc810000000095b050010000000063cae001000000000000000,0x420c08260422000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,23,7],⟨[0,1,2],[]⟩⟩,[(4618,.height 7),(65531,.vote 0 1),(18091,.vote 3 4),(7033,.vote 6 7),(116,.both 3 4),(116,.successor 4),(1693,.both 5 6),(2801,.nested 6 7)],0x10000000365b88d6100000003e7263fa10000000373be2e6100000002e15a337100000002927c017100000002fec8496100000002927faaf10000000207db453100000001d8a02651000000019fdb42510000000137e406a1000000015a9df2010000000103f480610000000067f8360100000001d3dd5661000000015a935f71000000015a9708f10000000103eebe31000000009beebb510000000067f39aa1000000009bff36110000000067fe9721000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,11],⟨[0,1,2],[]⟩⟩,[(561,.height 5),(561,.height 6),(2351,.height 7),(60487,.vote 0 1),(23285,.vote 3 4),(12754,.vote 6 7)],0x100000002fdde0301000000030deae60100000002aa8de30100000002542e120100000001f0d10f010000000244212f0100000001e0c42c01000000018d740c0100000001d3c6fa01000000018076da01000000012d26ba01000000011a0a260100000000c6ba06010000000086867a010000000080671801000000006b0094010000000050406f010000000040338c01000000003026a901000000002019c601000000002019c601000000000000000,0x2007101c000010838640000020030001000008000800,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,3,5,11,23,15],⟨[0,1,2],[]⟩⟩,[(218,.height 5),(218,.height 6),(2692,.height 7),(60004,.vote 0 1),(23649,.vote 3 4),(303,.vote 5 6),(12916,.vote 6 7)],0x100000002e5f2f70100000002e5f2f701000000028c74cf010000000232f6a70100000001d9787f01000000022cb9f90100000001d33bd101000000017ffa570100000001e70f80010000000193ce060100000001408c8c0100000001063dca0100000000b2fc5001000000009a099801000000002ba8c20100000000256c14010000000012b60a01000000000c795c01000000000c795c01000000000000000,0x210184e0b84800008401847027b00000ffe7da820ece1b037dfffffffbe7fffffff3ffffff3ffffe7ffff3d802000fffffff7e7fffffde7fffffcfffff3fffcf6007fffffff9ffffffcfffffcffffd730901fdfffbfffffefffffff7ffffffdfffffffbfffffff7ffffffefffffffdfffffff7ffffffdffffe7fffe5ff80c001f7feffffdfffffbfffffbfffffdfffffdfffffdffff9fffe5ff00fdfffffffffcffffffffcfffffff9fffffe7ffffcf2003ffdfffffefffffffbfffffffdffffffff7fffffffeffffffffdffffffff7fffffffdfffffffeffffffff7ffffe7ffff97fe00007dffdfffffbffffff7ffffffbffffffefffffffbffffffefffffffbffffffdffffffdffffd7fff9fff9bff007f7ffffffff9fffffffcffffffe7fffff5c007ffbfffdffffff7ffffffbfffffff7ffffffffcffffffff3ffffffe7fffffe778000fffdfffffefffffffdffffffff7fffffffeffffffffeffffffffeffffffffeffffffffdffffffe7fffffe7fffff37f8000100f8000,55⟩,
  ⟨⟨[0,0,1,3,5,11,23,21],⟨[0,1,2],[]⟩⟩,[(4414,.height 7),(63532,.vote 0 1),(25421,.vote 3 4),(424,.vote 4 5),(1795,.vote 6 7),(2716,.nested 6 7),(1698,.slope 5 6)],0x1000000030923c101000000030923c101000000028adaa701000000020c918d01000000018e48730100000002061a47010000000170714a0100000001236c7e0100000001ab688101000000015db3ed0100000001236c7e010000000143de280100000000f2e69e010000000061290c0100000000c23c1f0100000000611a6601000000003085e00100000000611a66010000000091bd92010000000061290c01000000000000000,0x3022040000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,23],⟨[0,1,2],[]⟩⟩,[(4583,.height 7),(65145,.vote 0 1),(24295,.vote 3 4),(1394,.vote 6 7),(2820,.nested 6 7),(1763,.slope 5 6)],0x10000000326e4f1010000000326e4f10100000002a3c60c010000000220a72701000000019d88420100000001d9578981000000016a643781000000012e94f00100000001bbc5f501000000016b17a901000000012e94f001000000015043fc0100000000fc32fd010000000064e132010000000064d28c01000000003261f3010000000064d28c01000000009751cb010000000064e13201000000000000000,0x300800000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,31],⟨[0,1,2],[]⟩⟩,[(1847,.height 6),(1826,.height 7),(65796,.vote 0 1),(25995,.vote 3 4),(3613,.vote 6 7),(923,.slope 5 6)],0x100000002b7198e8100000002b7198e81000000024e03b38100000001e4edd881000000017bd7fd8100000001ca7e448100000001616869810000000112c2228100000001a3327401000000015484da010000000105d74001000000011345f88100000000c49fb18100000000687c0c01000000001a76e7010000000034df28010000000034d08201000000000000000,0x2082800061003000c0000010,7⟩,
  ⟨⟨[0,0,1,3,5,11,23,43],⟨[0,1,2],[3]⟩⟩,[(39084,.vote 0 1),(33318,.vote 3 4),(19870,.vote 4 5),(3122,.vote 6 7),(504,.late 3 7),(4102,.late 3 8)],0x10000000476bff201000000042ff310c100000003f2f89801000000036f313e0100000002eb69e40100000002dfe4cac100000002a2ea52010000000232e59001000000024d32f601000000023ec78e0100000001cf6db20100000001d56fc801000000016013d60100000000eab7e4010000000039ada001000000002b423801000000001cd6d001000000000000000,0xa45a00204000000c000,7⟩,
  ⟨⟨[0,0,1,3,5,11,23,43],⟨[0,1,2,3],[5]⟩⟩,[(646,.height 6),(54953,.vote 0 1),(23854,.vote 3 4),(16259,.vote 4 5),(1126,.vote 6 7),(208,.late 5 7),(2955,.late 5 8)],0x1000000038b7ce501000000031e82f2010000000280ea67e100000002448f0c01000000026c3be84100000001ff41f541000000019f81a101000000013b1775c10000000183e5c2010000000140c37a8100000001522c440100000000fda1330100000000a916220100000000311cf0e100000000494ca6010000000030ddc401000000000000000,0x410d00108000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,3,5,11,23,43],⟨[0,1,2,3,5],[]⟩⟩,[(1900,.height 6),(1900,.height 7),(81828,.vote 0 1),(14372,.vote 3 4)],0x10000000255f42c01000000021f98280100000001d71d7801000000021f98280100000001b2e02001000000016a65700100000001b2e02001000000016a657001000000010fcc140100000000d970100100000000a3140c01000000006cb8080100000000d970100100000000a3140c01000000006cb80801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,47],⟨[0,1,2],[5]⟩⟩,[(64178,.vote 0 1),(22419,.vote 3 4),(8045,.vote 4 5),(1257,.vote 6 7),(2050,.late 5 7),(2050,.late 5 8)],0x100000002f1b83f01000000036fc3ba0100000002fa766e010000000246236481000000020fdbd601000000024a827c0100000001d5353001000000019a8e8a010000000205364c8100000001ceeebe01000000015b330e8100000000ea9a980100000000aff3f20100000000754d4c0100000000aff3f20100000000754d4c01000000000000000,0x846080800000030000,7⟩,
  ⟨⟨[0,0,1,3,5,11,23,47],⟨[0,1,2,5],[]⟩⟩,[(1777,.height 6),(1777,.height 7),(82769,.vote 0 1),(13678,.vote 3 4)],0x10000000294ecc701000000022f3e8101000000021e4c200100000001b89dda0100000001fc675e010000000196b918010000000152ef940100000001b89dda010000000152ef940100000000fe33af0100000000cb5c8c0100000000988569010000000065ae460100000000988569010000000065ae4601000000000000000,0x200,7⟩,
  ⟨⟨[0,0,1,3,5,11,23,63],⟨[0,1,2],[3]⟩⟩,[(57939,.vote 0 1),(31781,.vote 3 4),(4508,.vote 6 7),(2886,.late 3 7),(2886,.late 3 8)],0x100000004d6896e01000000047dd045810000000431660a01000000038c42a60100000002e71f420100000002e0f7cb8100000002948d90010000000241fbde010000000339b0f40100000002948d900100000001ef6a2c01000000014a46c80100000000f7b5160100000000a523640100000000a5236401000000000000000,0x8810000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,63],⟨[0,1,2,3],[5]⟩⟩,[(72903,.vote 0 1),(19790,.vote 3 4),(2517,.vote 6 7),(2395,.late 5 7),(2395,.late 5 8)],0x10000000403d28f01000000037ac78d0100000002a81b9cc10000000268b1890100000002ad370a0100000002242c080100000001dfa687010000000263961bc100000002242c0801000000019b210601000000011216040100000000cd90830100000000890b020100000000890b0201000000000000000,0x200000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,63],⟨[0,1,2,3,5],[]⟩⟩,[(1693,.height 6),(1693,.height 7),(78538,.vote 0 1),(16488,.vote 3 4),(1587,.vote 6 7)],0x10000000275aebb010000000214ceed0100000001b3ef1f0100000001e45f060100000001837f380100000001530f510100000001e45f060100000001837f380100000001229f6a0100000000c1bf9c0100000000914fb5010000000060dfce010000000060dfce01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,87],⟨[0,1,2],[]⟩⟩,[(5574,.height 7),(67183,.vote 0 1),(19132,.vote 3 4),(846,.successor 2),(116,.successor 3),(1692,.successor 4),(3152,.both 5 6),(2306,.successor 6)],0x10000000404763601000000045b528a0100000003a6f6aa01000000034974b70100000002ebf52b01000000034d6b8a01000000032a46ff01000000026f45800100000001d37b55010000000175fbc901000000011879d601000000026f4f1c0100000001d377ba8100000000baff180100000001187c3d0100000000bafa4a01000000000000000,0x12000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,95],⟨[0,1,2],[]⟩⟩,[(5227,.height 7),(71441,.vote 0 1),(9927,.vote 3 4),(5999,.vote 5 6),(224,.successor 1),(1090,.successor 4),(3046,.both 5 6),(1956,.successor 6),(1090,.slope 2 3)],0x1000000031166b5c100000003f883bfc1000000034fbe2ec1000000034a3069a100000002ec9ae4a1000000031e2e056100000002f2252d41000000028f02c24100000001d3eab9e100000001765534e10000000118bed0c10000000243cba5d100000001d3d71bb100000000bb2b0a0100000000bb1aa5c1000000000000000,0x2400a600000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,127],⟨[0,1,2],[]⟩⟩,[(5382,.height 7),(65181,.vote 0 1),(29437,.vote 3 4)],0x100000004cfd7900100000004cfd790010000000435dc9e01000000039be1ac010000000301e6ba01000000039be1ac010000000301e6ba010000000267ebc8010000000301e6ba010000000267ebc80100000001cdf0d6010000000267ebc80100000001cdf0d6010000000133f5e401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,3],⟨[0,1,2],[]⟩⟩,[(9111,.height 7),(67718,.vote 0 1),(1199,.vote 5 6),(13168,.vote 6 7),(3291,.wait 5 6 5),(5512,.nested 6 7)],0x100000007808020e100000007483d69c1000000066ef30951000000063c100e31000000053aa0a0e10000000639b0f071000000055c72c17100000004392ffb110000000405aea2010000000337bee8010000000269cf2e010000000202e40e9100000000cdefba0100000003f41402a1000000038d1c25a10000000337c9194100000002d0d13c4100000002f2a39371000000023658aa11000000019bdf74010000000134e7970100000000cdefba0100000000cdf9eb41000000000000000,0x600000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,5],⟨[0,1,2],[3]⟩⟩,[(47450,.vote 0 1),(12379,.vote 5 6),(22818,.vote 6 7),(115,.successor 4),(3126,.both 5 6),(5093,.nested 6 7),(9019,.late 3 8)],0x100000006df28664100000007748cd8e100000006d56e2a4100000005e3b2172100000005b240026100000006907a2ae100000005f7f00e4100000004e1e94a4100000003d27a31610000000351986b2100000002814533410000000208d506b100000000e0a5c4010000000381a2e6e10000000352d71a41000000029ffbd461000000030de31ae100000002e5abe041000000023ff7fe41000000011ffa012100000000bff9ab4100000000c004a7c1000000000000000,0x1010000000000000200000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,5],⟨[0,1,2,3],[5]⟩⟩,[(50802,.vote 0 1),(7699,.vote 5 6),(20390,.vote 6 7),(373,.successor 2),(142,.successor 4),(3862,.both 5 6),(6293,.nested 6 7),(10439,.late 5 8)],0x100000008ebff1b01000000079aeea7410000000584b766e10000000651fd3b61000000082666200100000006d2c9d141000000058f6b924100000003aa4482c1000000039f9e442100000002c7b6d5410000000251146fb100000000ed3c6c01000000050076cf01000000041b58a241000000033e597d610000000471747001000000039476574100000002c7b64e410000000163df142100000000ed3dfd4100000000ed3a53c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,5],⟨[0,1,2,3,5],[]⟩⟩,[(2422,.height 7),(67015,.vote 0 1),(17880,.vote 3 4),(1858,.vote 5 6),(8704,.vote 6 7),(575,.both 5 6),(1547,.nested 6 7)],0x100000001e54994e100000001a9c9211100000001907e081100000001f828164100000001a7cc30010000000159db5e21000000011cc788b100000000f30057f100000000b44d68e1000000006abc247100000000321162010000000154574221000000011d040ce100000000e6e661d1000000012fe28e4100000000f88f590100000000c3a738210000000075d4e2f100000000502aa4e1000000002351ee61000000000000000,0x187de03e1fde0f3f0fbe1f8be7ef17ef87e2fcfde2fdf0f8bf3e1f87e07f0000000,17⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,7],⟨[0,1,2],[]⟩⟩,[(3421,.height 7),(64039,.vote 0 1),(20533,.vote 3 4),(9519,.vote 6 7),(34,.successor 4),(933,.both 5 6),(1521,.nested 6 7)],0x100000002c8c1b4a10000000308f36be100000002b0fb47a1000000024e5e37e1000000020548e1b1000000025d0b7d910000000207056551000000019f29c1b100000001a12afc910000000165d663510000000112d1e3a100000000cf896f21000000006cb8080100000000fe1b27a100000000bf20c9b100000000c0dd4d51000000008f5dadb100000000560a4f51000000003961d3a100000000394f8421000000000000000,0x20000000200800000000101000000000000010,8⟩,
  ⟨⟨[0,0,1,3,5,11,31,11],⟨[0,1,2],[]⟩⟩,[(5262,.height 7),(62238,.vote 0 1),(11063,.vote 5 6),(20761,.vote 6 7),(254,.both 5 6),(421,.nested 6 7)],0x10000000525e3cb81000000052a2545c10000000493993bc10000000492e35da1000000040098cde10000000498ec2ec100000004026024c1000000036fe87341000000035eb4116100000002cc6981a1000000023aa7ae410000000134356f810000000115011601000000003edf05a100000000371500e10000000030e53141000000001fb0cf610000000017e6caa10000000010a58241000000000f9a2cc1000000000000000,0x2002800000400a0000028000000200100,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,15],⟨[0,1,2],[3]⟩⟩,[(47360,.vote 0 1),(14897,.vote 5 6),(23621,.vote 6 7),(63,.successor 4),(1725,.both 5 6),(2810,.nested 6 7),(9524,.late 3 8)],0x1000000085d9b4821000000082dc5b7a100000007ade1ee210000000750c00ab100000006b3528731000000072df86d4100000006b1af7dc100000005be5b8f610000000528871591000000045f4c3111000000036a49b021000000025419324100000001802d9c010000000172b2e531000000013dd2bb61000000009eda2b110000000069ee78210000000069f5cb21000000000000000,0x1000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,15],⟨[0,1,2,3],[5]⟩⟩,[(76759,.vote 0 1),(1239,.vote 5 6),(6002,.vote 6 7),(283,.successor 2),(108,.successor 4),(2927,.both 5 6),(4770,.nested 6 7),(7912,.late 5 8)],0x1000000061d333941000000053d3bef81000000042ec1fb910000000483573551000000054847fc51000000046901c85100000003b829183100000002c724d63100000002bf0eacb1000000021b65776100000001c179f07100000000b3c964010000000275736e1100000001f6b19e31000000010dc8b4b100000000b3d2af6100000000b3cb5c61000000000000000,0x21008000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,15],⟨[0,1,2,3,5],[]⟩⟩,[(3874,.height 7),(76756,.vote 0 1),(7050,.vote 3 4),(4651,.vote 5 6),(3848,.vote 6 7),(53,.successor 4),(1433,.both 5 6),(2335,.nested 6 7)],0x100000002c4fae8a1000000027786f871000000026857a43100000002d42405010000000266d22e0100000002103ab4e10000000193d411d100000001603559110000000108224b2100000000dc1b834100000000580ff20100000001341fd53100000001080adee100000000840d7c11000000005802672100000000580610a1000000000000000,0x102220,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,21],⟨[0,1,2],[]⟩⟩,[(135,.height 5),(3089,.height 7),(65049,.vote 0 1),(26230,.vote 3 4),(3700,.vote 6 7),(1148,.nested 6 7),(650,.slope 5 6)],0x10000000297a494010000000297a49401000000023b674c0100000001df2a04010000000182ecbc0100000001f7cc2b01000000019358d601000000012ee58101000000018e65bf0100000001489dfa01000000010b0c420100000000c2fa8d01000000006f109e0100000000839b68010000000056b062010000000029c55c01000000002ceb0601000000002ceb0601000000000000000,0x4108280000c432080006400000010,9⟩,
  ⟨⟨[0,0,1,3,5,11,31,23],⟨[0,1,2],[]⟩⟩,[(25,.height 5),(3185,.height 7),(65097,.vote 0 1),(26350,.vote 3 4),(3025,.vote 6 7),(1434,.nested 6 7),(884,.slope 5 6)],0x100000002711731810000000271173181000000021540738100000001b969b581000000015d92f78100000001c3ab71010000000172166e81000000010bfdf5010000000175c741810000000133f23a8100000000fc5eef0100000000be420e010000000064316a0100000000518daf81000000001d8deb010000000033fc1b010000000034036e01000000000000000,0x445070000390d1418000e400000010,9⟩,
  ⟨⟨[0,0,1,3,5,11,31,31],⟨[0,1,2],[3]⟩⟩,[(55894,.vote 0 1),(31436,.vote 3 4),(7398,.vote 6 7),(608,.nested 6 7),(4285,.late 3 8),(380,.slope 5 6)],0x100000003ab720c0100000003699452210000000330d9c50100000002b6417e01000000023ba93701000000027463c421000000023ba9370100000001c56a38010000000295a3e2010000000225eacf0100000001ba8b040100000000fde31e0100000000d2664e01000000000adf34010000000015be68010000000015be6801000000000000000,0x110810921010000821060082040200001c0,9⟩,
  ⟨⟨[0,0,1,3,5,11,31,31],⟨[0,1,2,3],[5]⟩⟩,[(66542,.vote 0 1),(20191,.vote 3 4),(811,.vote 5 6),(8860,.vote 6 7),(10,.both 5 6),(16,.nested 6 7),(3570,.late 5 8)],0x100000003773a78010000000311170201000000027418c5610000000244d0160100000002aae8c7c10000000244c551c100000001dec9ec01000000022c07f16100000001fd0de221000000019756584100000000cc970c8100000000cb5c8c010000000001d7c0c100000000009d404100000000009d4041000000000000000,0x8041844030c188184100,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,31],⟨[0,1,2,3,5],[]⟩⟩,[(1266,.height 5),(2279,.height 7),(79881,.vote 0 1),(9496,.vote 3 4),(3949,.vote 5 6),(2115,.vote 6 7),(1013,.nested 6 7)],0x100000002439087c1000000021f5811c100000001de242cc1000000027646b5410000000210da5a4100000001b2acdb0100000001547f5bc100000001134b76c100000000d9566d8100000000b51a4e01000000004870ec0100000000d95a17010000000048749581000000004870ec01000000000000000,0x10cc00,8⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,3],⟨[0,1,2],[]⟩⟩,[(19259,.height 8),(26735,.vote 4 5),(34265,.vote 7 8),(33,.both 2 3),(483,.both 4 5),(483,.successor 5),(7059,.both 6 7),(11681,.nested 7 8)],0x10000001346679ae1000000126ef00c5100000010c1636bc100000010f012fdd10000000e65acc9710000000ecc2424f10000000d0784a0810000000aba3619010000000bdb342e210000000aba2ced31000000087813e31100000006c6746a910000000514dad86100000006c661c02100000005a55965f1000000043c07a79100000001b19ddc010000000ace524ee100000009221d0dc10000000950cc9fd1000000079f3559710000000719dc1e8100000005a55c850100000006c663048100000005a55b4c81000000043c093d11000000028a69c49100000001b19f206100000003632e7281000000028a64465100000001b19b76e1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,43,5],⟨[0,1,2],[]⟩⟩,[(1961,.height 6),(4178,.height 8),(71726,.vote 0 1),(2324,.vote 6 7),(17850,.vote 7 8),(1961,.wait 7 8 8)],0x1000000057bff00610000000583fec5e100000004d35fede100000004c8d97821000000041e79520100000004be78cb010000000409922f210000000354ab93410000000434cf35c10000000397290f4100000002d3b74e6100000001ffc57e610000000182f9ad81000000020e0fffc1000000019bcaa4a10000000137fd8a310000000089620bc100000002d95c4f01000000026926b90100000001f8f12301000000026926b90100000001f8f123010000000188bb8d0100000001c0d658010000000150a0c20100000000a8506101000000007035960100000000a85061010000000070359601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,7],⟨[0,1,2],[]⟩⟩,[(2570,.height 6),(4900,.height 8),(74033,.vote 0 1),(1868,.vote 4 5),(1072,.vote 6 7),(12986,.vote 7 8),(2570,.wait 7 8 8)],0x1000000068b5cddc100000006784a389100000005bb1c0a0100000005b10bdf4100000004e2399401000000056da5f881000000049ed3ad4100000003c2362481000000047705458100000003e0e1b481000000030d70cdc1000000024c60f9c100000001b94aaf01000000026f92c18100000001ea47b441000000016fb7bae100000000931e19810000000328cfaa010000000295c12e010000000295c12e010000000202b2b2010000000227876801000000019da58e0100000000dc95ba0100000000930e7c0100000000dc95ba0100000000930e7c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,11],⟨[0,1,2],[]⟩⟩,[(12250,.height 8),(14865,.vote 0 1),(44332,.vote 2 3),(118,.vote 6 7),(15879,.vote 7 8),(23,.gap 2 3),(307,.both 4 5),(307,.successor 5),(4490,.both 6 7),(7430,.nested 7 8)],0x10000000bfded20710000000acbae7661000000097bf75fc1000000093274e511000000087583c84100000009378bf70100000007e283470100000006d626b0110000000794c384d100000006d984811100000005681d6f61000000044f3a9781000000033b6ff341000000044f32cb91000000039750443100000002b181f2510000000113cd7801000000056d25c11100000004b034a441000000039abe481100000004595b1cd1000000039e1c191100000002b69bc361000000019db8eb810000000113d50341000000022797db91000000019dadef010000000113cdb041000000000000000,0x400000002000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,15],⟨[0,1,2],[]⟩⟩,[(2656,.height 6),(2656,.height 7),(2656,.height 8),(81255,.vote 0 1),(1066,.vote 6 7),(9710,.vote 7 8)],0x1000000067dee1a0100000006948be58100000005b31f28010000000599f6ba0100000004d43d0d0100000005a8f49e0100000004c4fd3e0100000003e105de0100000004b5ff5a0100000003ff857c010000000325a2ad01000000025fe9000100000001c7eec001000000029291c00100000001fa978001000000017bf1a0010000000097fa400100000002abe620010000000213ebe001000000023796bc0100000001a9b10d0100000000e3f760010000000097fa400100000000e3f760010000000097fa4001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,21],⟨[0,1,2],[]⟩⟩,[(542,.height 6),(542,.height 7),(1632,.height 8),(60226,.vote 0 1),(23906,.vote 3 4),(6274,.vote 6 7),(6878,.vote 7 8)],0x100000002ea36460100000002ea364601000000029c81b201000000024ecd1e010000000201188a01000000024ecd1e010000000201188a0100000001b363f60100000002109a440100000001c2e5b0010000000175311c010000000117face0100000000d9c7f4010000000117cedc0100000000d99c0201000000009b692801000000005d62400100000000aa92fe01000000008b8f8a01000000006c8c1601000000005d0a5c01000000002e852e01000000001f037401000000001f037401000000000000000,0x900000480000000000004800009000000040000000000100000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,23],⟨[0,1,2],[]⟩⟩,[(1012,.height 6),(1012,.height 7),(1212,.height 8),(65037,.vote 0 1),(24900,.vote 3 4),(3563,.vote 6 7),(3265,.vote 7 8)],0x1000000032fbc2001000000032fbc200100000002d326f401000000027691c8010000000219fc9c01000000027691c8010000000219fc9c0100000001bd6770010000000236f0b80100000001da5b8c01000000017dc6600100000001043d180100000000c49c0801000000011e54c80100000000deb3b801000000009f12a801000000004559e801000000010494fc0100000000caacc40100000000adb8a8010000000056dc54010000000039e838010000000039e83801000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,31],⟨[0,1,2],[]⟩⟩,[(754,.height 6),(754,.height 7),(4105,.height 8),(71984,.vote 0 1),(5137,.vote 6 7),(17267,.vote 7 8)],0x100000005aee32c0100000005aee32c01000000050e4c5501000000050e4c5501000000046db57e01000000050e4c5501000000046db57e0100000003cd1ea701000000048347f40100000003e2b11d0100000003421a4601000000028bf0f9010000000200ec9801000000025736700100000001cc320f0100000001412dae0100000000eae3d6010000000097013a0100000000816ec4010000000040b76201000000002b24ec01000000002b24ec01000000000000000,0x40000000000000080000000000000000002,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,43],⟨[0,1,2],[]⟩⟩,[(2778,.height 6),(5000,.height 8),(84848,.vote 0 1),(1578,.vote 4 5),(272,.vote 6 7),(3303,.vote 7 8),(2222,.nested 7 8)],0x100000006936b33410000000696145a4100000005c540450100000005b4e36d4100000004f7989081000000058e71820100000004afe9bc0100000003d161f601000000045ecf67c100000003fe41ff8100000003266dec41000000025c013e8100000001dcd8c101000000027bd570010000000211dc8801000000018d656601000000009ef55c01000000029326ad01000000022161eb810000000199088641000000009eee0901000000013deab80100000000ee700a01000000009ef55c01000000000000000,0x40100400c100400200002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,43,47],⟨[0,1,2],[]⟩⟩,[(2018,.height 6),(2018,.height 7),(2063,.height 8),(70095,.vote 0 1),(9641,.vote 3 4),(9895,.vote 4 5),(4270,.vote 7 8)],0x100000005eb48990100000005eb489901000000053cca3001000000048e4bc70100000003dfcd5e010000000440072801000000039188bf0100000002e30a5601000000035682e20100000002e1c0bf010000000247caaf0100000001d4522301000000015f90000100000001f98610010000000184c3ed010000000123e5578100000000760bba010000000180e728010000000120ad5e010000000073788c0100000000ad34d2010000000073788c01000000000000000,0x802000400600100010000002,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,63],⟨[0,1,2],[3]⟩⟩,[(47182,.vote 0 1),(27670,.vote 4 5),(5611,.vote 7 8),(6512,.late 3 7),(6512,.late 3 8),(6512,.late 3 9)],0x100000010bd2030010000000f5ec855010000000e8e3240010000000e8e3240010000000c5f4450010000000c697d32010000000b66da90010000000937eca0010000000aeaa5b0010000000937eca001000000074719200100000005d27a8001000000045ddbe001000000068cc9d00100000005182b300100000003a38c900100000001749ea00100000003a38c900100000001749ea00100000001749ea001000000000000000,0x8100100000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,63],⟨[0,1,2,3],[5]⟩⟩,[(46448,.vote 0 1),(25155,.vote 4 5),(3605,.vote 7 8),(3687,.both 6 7),(8174,.both 7 8),(12231,.late 5 9),(700,.slope 6 7)],0x10000000ab351b5e100000009556330e10000000899617d4100000007f774abe100000008c8839481000000076a950f810000000614675d310000000576247ff100000005fc92333100000005029f3ec100000003d5e84a31000000031f9e8fa100000003a889a9710000000372f5a911000000029a511721000000010a8554c1000000026851eae1000000010a93e621000000010a885761000000000000000,0x100800000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,63],⟨[0,1,2,3,5],[]⟩⟩,[(2087,.height 6),(2087,.height 7),(2087,.height 8),(85774,.vote 0 1),(3843,.vote 3 4),(870,.vote 6 7),(3252,.vote 7 8)],0x100000004b9277501000000047d6e268100000003ccc934010000000473781a0100000003c0572b01000000030d363c0100000003c6933cc100000003261a4e01000000027a6e8d0100000001ddad2801000000016641de01000000021962cd0100000001a1f78301000000012a8c390100000000776b4a01000000014fe2540100000000776b4a0100000000776b4a01000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,95],⟨[0,1,2],[5]⟩⟩,[(82786,.vote 0 1),(11253,.vote 7 8),(27,.late 5 8),(5934,.late 5 9)],0x100000004e82996e100000005fbd1ff010000000551465401000000046b6e5d1100000004a6baa90100000005520c150100000004a7806a0100000003fcf4bf0100000003eeb3234100000003fc2efe01000000035269140100000003532ed50100000002a8a32a0100000002f53cafa100000002a717a80100000001fd51be0100000001538bd401000000000251430100000000018b8201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,95],⟨[0,1,2,5],[]⟩⟩,[(2260,.height 7),(2260,.height 8),(86483,.vote 0 1),(6274,.vote 3 4),(2723,.vote 7 8)],0x10000000348918c010000000307e8d00100000002c740140100000002869758010000000348918c0100000002c74014010000000245ee9c010000000245ee9c01000000020545e00100000001c49d2401000000020545e0010000000183f4680100000001434bac010000000102a2f00100000000c1fa3401000000008151780100000000c1fa34010000000081517801000000000000000,0x4008,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,127],⟨[0,1,2],[5]⟩⟩,[(1275,.height 7),(82761,.vote 0 1),(5637,.vote 4 5),(1132,.successor 2),(1055,.both 4 5),(3432,.late 5 8),(4708,.late 5 9)],0x100000007f700e5f10000000789092ac100000006bbf9add1000000073254a18100000006170ddf01000000063a3dae11000000054b0f3611000000045e18ae4100000004bc44a2310000000435949ec10000000381e4d7010000000376d917e100000002a169cc8100000002a184d6b1000000021ad1a2610000000194174401000000010d64d801000000010d563201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,127],⟨[0,1,2,5],[]⟩⟩,[(2375,.height 7),(2375,.height 8),(88034,.vote 0 1),(5140,.vote 3 4),(2075,.vote 7 8)],0x10000000373574101000000032f643c0100000002eb71370100000002a77e3201000000037357410100000002eb71370100000002638b2d0100000002638b2d01000000021f98280100000001dba52301000000021f9828010000000197b21e010000000153bf1901000000010fcc140100000000cbd90f010000000087e60a010000000087e60a01000000000000000,0x18,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,171],⟨[0,1,2],[]⟩⟩,[(12331,.height 8),(54118,.vote 0 1),(18379,.vote 4 5),(36,.gap 2 3),(486,.both 4 5),(2841,.successor 5),(7100,.both 6 7),(4709,.successor 7)],0x10000000aeddb8d810000000aac550c610000000960e651410000000a38b684a100000008849420a10000000911ea9e2100000007c00eeb2100000006d076c4c1000000088497f7210000000761cc9e4100000005adb105010000000368384581000000028e22bd8100000006d0866ba100000005adc1bc610000000442533ae100000001b4226401000000036841a3a1000000028e2e668100000001b4203181000000000000000,0x9802000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,175],⟨[0,1,2],[]⟩⟩,[(12081,.height 8),(54612,.vote 0 1),(18478,.vote 4 5),(476,.both 4 5),(2783,.successor 5),(6956,.both 6 7),(4614,.successor 7)],0x10000000ab5c9e1810000000a78a10a410000000932bc1e810000000a0199c7c100000008585697c100000008e5dfe9c10000000799da5ac100000006ad14f74100000008e47229a1000000073b83a941000000059042000100000003568982410000000280e9b88100000007397d4201000000059039f7c1000000042c2e93e100000001ab43e2010000000280e7914100000001ab47c781000000000000000,0x13012000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,191],⟨[0,1,2],[]⟩⟩,[(11016,.height 8),(56304,.vote 0 1),(19838,.vote 4 5),(2298,.successor 5),(6421,.both 6 7),(4123,.successor 7)],0x100000009cda8512100000009a1d39d2100000008719d32210000000915fad5210000000799102f210000000850bdab2100000007159213210000000629a62731000000082ccf4d0100000006a6f41ab10000000522a8f8010000000314cf9f11000000024f920b2100000006c660d811000000054976321100000003da0c2a21000000018a6bae01000000018a6ada21000000000000000,0x30120000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43,255],⟨[0,1,2],[]⟩⟩,[(10553,.height 8),(59360,.vote 0 1),(15568,.vote 4 5),(14520,.vote 6 7)],0x10000000a9d5053010000000a9d505301000000096f63d801000000096f63d8010000000841775d01000000096f63d8010000000841775d0100000007138ae2010000000841775d0100000007138ae20100000005e59e670100000004b7b1ec010000000389c5710100000005e59e670100000004b7b1ec010000000389c57101000000025bd8f601000000000000000,0x8000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,47,3],⟨[0,1,2],[]⟩⟩,[(18784,.height 8),(27124,.vote 4 5),(35047,.vote 7 8),(262,.successor 4),(262,.successor 5),(7124,.both 6 7),(11398,.nested 7 8)],0x100000012cf23028100000012136926010000001067f1ff010000001073306a010000000e083fed810000000e81eb48010000000cc18676810000000a748eee410000000cc188e7810000000a74915f4100000008410f8181000000069a779fc100000004f3d719810000000580c0c30100000004208c54a100000001a6a15c010000000a8dfc368100000008fa1be10100000009055a4c01000000076dba7d8100000006fa51b4810000000580aada4100000006fa5425810000000580ad4b4100000004207c1b810000000279e439c100000001a69461810000000279ef364100000001a69bb481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,5],⟨[0,1,2],[]⟩⟩,[(7129,.height 8),(61079,.vote 0 1),(6504,.vote 4 5),(821,.vote 6 7),(17237,.vote 7 8),(99,.successor 4),(99,.successor 5),(2704,.both 6 7),(4326,.nested 7 8)],0x100000006db356881000000072459c6010000000639eb20010000000600487c81000000055343460100000005d6f35f8100000004eee0f901000000040f53508100000004c87e50010000000426d2f08100000003453fb7c1000000028188be8100000001e12e49010000000216a880010000000191068c8100000000a0639201000000040267ec0100000003682b0f0100000002d1b4fe01000000035565178100000002bd847a01000000022e289a810000000245a83a8100000001b446cac100000000f08fd18100000000a067250100000000f09ace0100000000a06e7801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,7],⟨[0,1,2],[]⟩⟩,[(7913,.height 8),(60598,.vote 0 1),(8104,.vote 4 5),(127,.vote 6 7),(15236,.vote 7 8),(110,.successor 4),(110,.successor 5),(3001,.both 6 7),(4802,.nested 7 8)],0x1000000079c452e21000000079d51bc2100000006e93f1a2100000006a946262100000005e93a54a100000006203488e100000005634e6161000000046b2bf83100000005223caa61000000046ecbb431000000037fa1ddd100000002c81c57d100000002161997a1000000025165e5c100000001bd12b94100000000b2034a0100000003c8304d2100000003212d2ca100000002f442de610000000255221a310000000258c1d63100000001c299a4d1000000010b141ed100000000b21303a1000000010b09225100000000b20bb0a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,11],⟨[0,1,2],[]⟩⟩,[(10680,.height 8),(36363,.vote 0 1),(27372,.vote 2 3),(505,.vote 4 5),(14151,.vote 7 8),(268,.both 4 5),(268,.successor 5),(3915,.both 6 7),(6478,.nested 7 8)],0x10000000a733413e100000009729eac710000000850a2bcf100000008dd175cc100000007713cf3210000000807db9a2100000006ddf7d62100000005f2e05e510000000749fb342100000005f2e2cf5100000004b24612f100000003c1c7aff100000002d155e6e100000003218b0f010000000259279d5100000000f070bc01000000051b546cc10000000427b2612100000003218e2a51000000040070a2210000000321909b5100000002592c3cf10000000168add9f100000000f0746ee10000000168b8d67100000000f07bc1e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,15],⟨[0,1,2],[]⟩⟩,[(7510,.height 8),(68534,.vote 0 1),(4516,.vote 4 5),(565,.vote 6 7),(11260,.vote 7 8),(105,.successor 4),(105,.successor 5),(2848,.both 6 7),(4557,.nested 7 8)],0x10000000718867081000000070ea96a41000000063dbb646100000006528903c1000000059c443f8100000005bc64e30100000004e8890c01000000043e4387c100000004f8b20281000000044e6c7e410000000365076c6100000002a3e3ea4100000001fae45381000000023336e40100000001a661c90100000000a8f8d60100000002f860e78100000002435905c1000000025381fc4100000001be99556100000000fd75d34100000000a8f2a78100000000fd70550100000000a8eefe01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,21],⟨[0,1,2],[]⟩⟩,[(490,.height 6),(490,.height 7),(1824,.height 8),(60447,.vote 0 1),(22404,.vote 3 4),(6533,.vote 6 7),(7810,.vote 7 8)],0x10000000310522201000000031052220100000002c0190601000000026fdfea01000000021fa6ce01000000026fdfea01000000021fa6ce0100000001cf6db201000000022dabac0100000001dd729001000000018d397401000000012efb7a0100000000ecc73c0100000000e2a6760100000000a072380100000000685ec001000000009a358a01000000007e2bce01000000006222120100000000541d3401000000002a0e9a01000000001c09bc01000000001c09bc01000000000000000,0x4800000000000000000120000240000012000000000012000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,23],⟨[0,1,2],[]⟩⟩,[(992,.height 6),(992,.height 7),(1161,.height 8),(65234,.vote 0 1),(25305,.vote 3 4),(3598,.vote 6 7),(2717,.vote 7 8)],0x1000000031719f901000000031719f90100000002bd1f4e01000000026324a301000000020929f801000000026324a301000000020929f80100000001af2f4d0100000002258b980100000001cb90ed01000000017196420100000000fb39f70100000000bda0ec0100000000d797a6810000000099fe9b8100000000426ed60100000000ff6ea00100000000c6ab600100000000aa49c001000000005524e0010000000038c340010000000038c34001000000000000000,0x80400000000000000000000000000000002,8⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,31],⟨[0,1,2],[]⟩⟩,[(477,.height 6),(477,.height 7),(4298,.height 8),(70891,.vote 0 1),(5630,.vote 6 7),(18226,.vote 7 8)],0x1000000057f146701000000057f14670100000004e8d19b0100000004e8d19b0100000004528ecf0100000004e8d19b0100000004528ecf0100000003bc4c0301000000046034760100000003c9f1aa010000000333aede01000000028fc66b01000000020729460100000001b522bd01000000012c85980100000000f5eefc01000000005f8791010000000051e1ea010000000028f0f501000000001b4b4e01000000001b4b4e01000000000000000,0x4000000000440000400000000014000000000600000c000002,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,43],⟨[0,1,2],[]⟩⟩,[(2273,.height 6),(4191,.height 8),(75008,.vote 0 1),(5518,.vote 3 4),(6478,.vote 4 5),(4713,.vote 7 8),(1818,.nested 7 8)],0x100000006370eca8100000006521f808100000005992fc08100000004e04000810000000427504081000000049c5f4b0100000003e36f8b01000000032a7fcb01000000040bf16a81000000034600cf01000000029894724100000001fc81008100000001919a0f0100000001ba1f9801000000014c4ecd010000000087c8be0100000002338b940100000001b17f578100000001451e9741000000008208930100000000c317d90100000000820fe601000000000000000,0x8010000030040040010020000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,47,47],⟨[0,1,2],[]⟩⟩,[(1676,.height 6),(3849,.height 8),(67835,.vote 0 1),(9464,.vote 3 4),(9927,.vote 4 5),(5908,.vote 7 8),(1341,.nested 7 8)],0x10000000597e454c10000000597e454c100000004f9d205c1000000045bbfb6c100000003bdad67c10000000413fcbe010000000375ea6f0100000002d7d820010000000363119ac100000002ce96bd8100000002568b3be100000001e3767ac1000000017eef0181000000017f433c01000000012b435401000000008f824801000000013fb16e4100000000efc587e1000000005fea7181000000008fda2c01000000005fe6c801000000000000000,0x4001082000c00840100204001000000002,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,63],⟨[0,1,2],[3]⟩⟩,[(55474,.vote 0 1),(19029,.vote 4 5),(7866,.vote 7 8),(5877,.late 3 7),(5877,.late 3 8),(5877,.late 3 9)],0x10000000f1b45f9010000000ddf17c8f10000000d22d8ac010000000d22d8ac010000000b2a6b5f010000000b33a513610000000a4a3acb010000000851cd7e010000000a4a3acb010000000851cd7e0100000006916c5601000000054123780100000003f0da9a010000000498ff09010000000348b62b01000000015048de010000000348b62b01000000015048de01000000015048de01000000000000000,0x400000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,63],⟨[0,1,2,3],[5]⟩⟩,[(62606,.vote 0 1),(10901,.vote 4 5),(3704,.vote 7 8),(4024,.both 6 7),(7498,.both 7 8),(11267,.late 5 9)],0x100000009e115d981000000089ebbe08100000007f18b9261000000075c61e781000000083c8e7da100000006fa3484a100000005c050c921000000066204b14100000005e515aa0100000004d4059371000000038cddbf0100000002e5a377c10000000330b3aff10000000269f8b09100000000f732c241000000026a06add100000000f73df34100000000f72dcb01000000000000000,0x800000,4⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,63],⟨[0,1,2,3,5],[]⟩⟩,[(1944,.height 6),(1944,.height 7),(1944,.height 8),(85617,.vote 0 1),(4223,.vote 3 4),(1017,.vote 6 7),(3310,.vote 7 8)],0x10000000478098901000000043eb3cd010000000392ff8081000000042b4dfb01000000038473230100000002dd984b0100000003a18bde0100000002fab106010000000257d3e88100000001bcf24001000000014db5b001000000018553f8010000000116176801000000006f3c90010000000141bc8081000000006f3c9001000000006f3c9001000000000000000,0x8,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,95],⟨[0,1,2],[5]⟩⟩,[(83382,.vote 0 1),(10690,.vote 7 8),(23,.late 5 8),(5905,.late 5 9)],0x1000000056b19598100000005f3c7e401000000054a2dec0100000004d847234100000004a093f401000000054ad6610100000004a13c690100000003f7a27101000000044574ed0100000003f6f9fc01000000034e087901000000034eb0ee0100000002a516f60100000002a3c60c0100000001fad489010000000151e306010000000001f95f01000000000150ea01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,95],⟨[0,1,2,5],[]⟩⟩,[(2117,.height 7),(2117,.height 8),(86398,.vote 0 1),(6703,.vote 3 4),(2664,.vote 7 8)],0x1000000034ff3320100000002d6d0740100000002d6d07401000000025dadb601000000031361d301000000029a3f150100000002211c5701000000025dadb60100000001e48af80100000001a7f9990100000001e48af801000000016b683a0100000000f2457c0100000000b5b41d01000000007922be0100000000b5b41d01000000007922be01000000000000000,0x404008,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,127],⟨[0,1,2],[5]⟩⟩,[(684,.height 7),(81006,.vote 0 1),(9542,.vote 4 5),(4042,.late 5 8),(4726,.late 5 9)],0x10000000842528151000000086de6a551000000079776db01000000074a5c6c0100000006c2b6800100000006c2b6800100000005b449fc0100000004a5dd780100000004c157fc010000000439b21001000000038569b80100000003b27bce0100000002a40f4a01000000021cd908010000000195a2c601000000010e6c8401000000010e6c8401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,127],⟨[0,1,2,5],[]⟩⟩,[(2224,.height 7),(2224,.height 8),(87269,.vote 0 1),(6094,.vote 3 4),(2190,.vote 7 8)],0x1000000037acee00100000002fb8cc00100000002fb8cc001000000027c4aa001000000033b2dd00100000002bbebb001000000023ca99001000000027c4aa00100000001fd08800100000001bd67700100000001fd088001000000017dc6600100000000fe84400100000000bee33001000000007f422001000000007f422001000000000000000,0x4008,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,175],⟨[0,1,2],[]⟩⟩,[(9700,.height 8),(62596,.vote 0 1),(15936,.vote 4 5),(212,.successor 4),(2067,.successor 5),(5778,.both 6 7),(3710,.successor 7)],0x1000000089b74b641000000087a18ac41000000076e6ef1c100000007fc361c4100000006b19ec341000000073289b1410000000623158141000000055aeaf2e1000000062b4875c100000005cd42c16100000004768a0f0100000002ad6f4fa100000002021b914100000004768723810000000358ecdb910000000156c0240100000002022536a10000000156ca2541000000000000000,0x4c088c00000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,191],⟨[0,1,2],[]⟩⟩,[(9295,.height 8),(71931,.vote 0 1),(7938,.vote 4 5),(1939,.successor 5),(5418,.both 6 7),(3479,.successor 7)],0x1000000084591fe410000000820963841000000071fe68cc100000007aa96b34100000006692e6d41000000070429b84100000005fa3b1b4100000005332ad3610000000600719c41000000059cea4961000000045547ff01000000029990ef2100000001f3259641000000047603f7310000000340005d51000000014ccb5001000000014cce9441000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,47,255],⟨[0,1,2],[]⟩⟩,[(8702,.height 8),(68533,.vote 0 1),(12340,.vote 4 5),(10425,.vote 6 7)],0x100000008c0b22a0100000008c0b22a0100000007c7bad00100000007c7bad00100000006cec3760100000007c7bad00100000006cec3760100000005d5cc1c0100000006cec3760100000005d5cc1c0100000004dcd4c20100000003e3dd680100000002eae60e0100000003e3dd680100000002eae60e0100000001f1eeb401000000000000000,0x80080008000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,3],⟨[0,1,2],[]⟩⟩,[(16225,.height 8),(19183,.vote 0 1),(12240,.vote 6 7),(36347,.vote 7 8),(221,.successor 5),(6003,.both 6 7),(9781,.nested 7 8)],0x1000000104afbc8e10000000fa387be210000000e31a976a10000000e417818210000000c24fc72610000000da2950ba10000000c185724610000000a152065110000000caac066410000000a9aea0e8100000008a452e7a100000005c2e9e8b1000000045227d6610000000399d65d910000000170ba880100000009175720e100000007b66212a100000007c630b421000000066212526100000006556d0461000000050a93891100000006e7d6464100000005905d32810000000452234fa100000002291794b10000000170b2c6610000000170bdc2e1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,63,5],⟨[0,1,2],[]⟩⟩,[(6872,.height 8),(65531,.vote 0 1),(4415,.vote 6 7),(16404,.vote 7 8),(93,.successor 5),(2543,.both 6 7),(4143,.nested 7 8)],0x100000006a15c722100000006e4bb26610000000602ee95a100000005ce5158a10000000524ae38e100000006019a0221000000051f5beae100000004451ff3d100000005224203c1000000047df1320100000003a90e342100000002709f84f100000001d4806ee1000000018673a2f1000000009c27960100000003d7f5386100000003443c72a100000002b40fe0e10000000342e7df2100000002aebd92e100000002229566d1000000025b66a50100000001d497722100000000ea3c8df1000000009c3142e1000000009c34ec61000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,7],⟨[0,1,2],[]⟩⟩,[(7021,.height 8),(69248,.vote 0 1),(3852,.vote 6 7),(12952,.vote 7 8),(95,.successor 5),(2598,.both 6 7),(4233,.nested 7 8)],0x100000006c62bad0100000006c45bcf0100000006244ee88100000005ee8cb38100000005413c6a4100000005e6654c81000000053bccd041000000045cd50061000000053ec22e810000000496e17f4100000003bd604441000000027e2bd92100000001dea92741000000018ee50f31000000009f87d80100000003566b9c8100000002c31d0a4100000002bdad7041000000022e798c610000000268860b4100000001dec8bc4100000000ef583d21000000009f997741000000009f95cdc1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,11],⟨[0,1,2],[]⟩⟩,[(8847,.height 8),(67730,.vote 0 1),(3802,.vote 6 7),(10895,.vote 7 8),(120,.successor 5),(3273,.both 6 7),(5333,.nested 7 8)],0x1000000086fdab661000000084d682191000000075c6f58d100000007c5e530e1000000069f33e821000000072fe939610000000632cbdc610000000566245f7100000006c25ec45100000005a28b4b9100000004907bbb7100000003243e1991000000025b35202100000001f6a6914100000000c9129c01000000043d1172e1000000037ae9782100000002bfa371b100000003c3fc7bc10000000308b25101000000025b2c0ee1000000012d8f939100000000c90fe82100000000c90c3ea1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,15],⟨[0,1,2],[]⟩⟩,[(6558,.height 8),(75176,.vote 0 1),(2723,.vote 6 7),(9074,.vote 7 8),(89,.successor 5),(2426,.both 6 7),(3954,.nested 7 8)],0x1000000063791208100000006247c81310000000571c4e361000000058a1cc50100000004e891d98100000005511aa6c100000004957a6cc100000003fdc8086100000004c5fa0c2100000004292daaa1000000035e0548610000000254255ca100000001bf1c1f4100000001748705d1000000009500880100000002949971410000000209bf9fe1000000023fe3530100000001bf3b34c100000000dfa408a100000000951b0f410000000095051641000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,21],⟨[0,1,2],[]⟩⟩,[(3521,.height 8),(66465,.vote 0 1),(19463,.vote 3 4),(3410,.vote 6 7),(3668,.vote 7 8),(48,.successor 5),(1303,.both 6 7),(2123,.nested 7 8)],0x100000003b32f8c6100000003b27fc461000000034dc3316100000002ea662e6100000002844a0b610000000313d57b21000000029fe993e100000002301aae510000000292216f81000000022ec46c8100000001e011a121000000014008dc7100000000f0032be100000000c80a65b1000000004ffe840100000001abdc2921000000015fef83e100000001181fe05100000000f016152100000000780c927100000000500623e1000000005009cd61000000000000000,0x200000120000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,23],⟨[0,1,2],[]⟩⟩,[(3721,.height 8),(67369,.vote 0 1),(17894,.vote 3 4),(3341,.vote 6 7),(4005,.vote 7 8),(51,.successor 5),(1377,.both 6 7),(2243,.nested 7 8)],0x100000003e90a7f2100000003e84fbaa1000000037dda4fa10000000314da6da100000002a8ef79a1000000032084e0e100000002c61a8421000000024ff4dbb100000002b77d1401000000024e7d320100000001fb52ede100000001523e479100000000fda7ee2100000000d371d00100000000549264010000000173d0f4210000000127f47db100000000fd9bc1e1000000007ed04d91000000005483262100000000549575a1000000000000000,0x1200000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,31],⟨[0,1,2],[]⟩⟩,[(2430,.height 8),(61996,.vote 0 1),(25431,.vote 3 4),(3444,.vote 6 7),(4638,.vote 7 8),(28,.successor 5),(773,.both 6 7),(1259,.nested 7 8)],0x1000000029d3d6c21000000029cd6e2210000000257510821000000021298422100000001cc455421000000021031062100000001caab2c21000000019093d37100000001d49f2101000000018fe65b0100000001576f236100000000eeab1cd100000000b57a7aa1000000008f1c06a1000000004301520100000000a60f3471000000008e6b2d61000000004727cfd1000000002f77d6a1000000002f7b8021000000000000000,0x1000000400000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,3,5,7,5,23,0,0,0,0,0] [0,0,1,3,5,11,31,63,31,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.all validated4)) (Vetted.join (Vetted.all validated5) (Vetted.all validated6))) (Vetted.join (Vetted.join (Vetted.all validated7) (Vetted.all validated8)) (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated12) (Vetted.all validated13)) (Vetted.join (Vetted.all validated14) (Vetted.all validated15))) (Vetted.join (Vetted.join (Vetted.all validated16) (Vetted.all validated17)) (Vetted.join (Vetted.all validated18) (Vetted.join (Vetted.all validated19) (Vetted.all validated20)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.all validated22)) (Vetted.join (Vetted.all validated23) (Vetted.all validated24))) (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.all validated26)) (Vetted.join (Vetted.all validated27) (Vetted.join (Vetted.all validated28) (Vetted.all validated29))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated30) (Vetted.all validated31)) (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34)))) (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.all validated36)) (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39)))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,7,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,39],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,55],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,7,63],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,3,5,11,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,43],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,63],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,65],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,67],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,69],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,71],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,75],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,79],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,85],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,87],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,95],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,107],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,111],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,1,127],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,5,11,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,15],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,5,11,21,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,21,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,43],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,85],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,87],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,21,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,23,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,23,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,43],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,87],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,23,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,43],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,63],false⟩ [⟨[0],[1]⟩],.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,3,5,7,5,23,0,0,0,0,0] [0,0,1,3,5,11,31,63,31,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,3,5,7,5],⟨[0],[1]⟩⟩,[(16952,.vote 3 4),(25313,.vote 4 5),(19352,.vote 5 6),(4370,.both 3 4),(8141,.both 4 5),(9787,.nested 5 6),(16085,.late 1 7)],0x10000000da9e3ac410000000cb2a441610000000be6e21de10000000dfe33dc210000000bec0144e1000000083c1cfea1000000075e5fe5a100000007b002c321000000062402d91100000003dd2d33a100000005b0ff8d810000000311f683f10000000312022b9100000001685fdc0100000007a8847e21000000064a81d4e100000003254051a10000000376e32f21000000029f133311000000010c6d7ba10000000325396201000000010c655a61000000010c6ead41000000000000000,0x313000440000,6⟩,
  ⟨⟨[0,0,1,3,5,7,7],⟨[0],[1]⟩⟩,[(33998,.vote 0 1),(15885,.vote 3 4),(14168,.vote 4 5),(9319,.vote 5 6),(3164,.both 3 4),(5895,.both 4 5),(7087,.nested 5 6),(10484,.late 1 7)],0x100000008980e060100000007f6e6de810000000772c230c10000000890fff3a10000000797bd86e1000000050d8d6b41000000048e4302a10000000463ef640100000003cbdc23b1000000024722b3e100000003cbd58e9100000001e5eedc9100000001e5e9b06100000000c260be01000000048e3a8ee1000000024720c8a100000001e5ea48b100000000c26137e1000000024716e74100000000c25e58e100000000c25a3581000000000000000,0x6480000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,11],⟨[0],[1]⟩⟩,[(42165,.vote 0 1),(20713,.vote 3 4),(16221,.vote 4 5),(13434,.vote 5 6),(844,.both 4 5),(1573,.both 5 6),(5051,.late 1 7)],0x10000000542fa59a100000004f5565e8100000004b277b8a100000004c06c9e31000000043338c84100000003917276a100000003047c8921000000029bffcce10000000228b7f4b100000001cf22b3e100000001af6fa5d1000000013550d121000000012dd3b11100000000cda0da2100000000c1bf7b31000000009b99fac10000000033e0ffa10000000033d7fb81000000000000000,0x218c0000000008c8c2000000001106000000002,8⟩,
  ⟨⟨[0,0,1,3,5,7,15],⟨[0],[1]⟩⟩,[(39345,.vote 0 1),(21240,.vote 3 4),(18690,.vote 4 5),(15278,.vote 5 6),(150,.both 4 5),(403,.both 5 6),(4893,.late 1 7)],0x100000005604c0301000000051515c52100000004d44e9c0100000004d8bdf291000000044d997e0100000003bc53ce010000000332a9cba1000000031a7c2dc10000000293f31b11000000021608346100000001994315d100000001150ae86100000001823a2c7100000001029d60e1000000002ad1a9010000000010cd72a1000000000936c3c1000000000000000,0x3916130a03c03c1c0007c9d0b601603e0000c000f821186038000e0002,10⟩,
  ⟨⟨[0,0,1,3,5,7,21],⟨[0],[1]⟩⟩,[(55335,.vote 0 1),(22886,.vote 3 4),(4279,.both 3 4),(2044,.successor 4),(1674,.both 5 6),(10985,.late 1 7),(2797,.slope 5 6)],0x100000006bc079f0100000006132d00a1000000058abe97b100000007111e9c01000000059fe0872100000003042e7a51000000028b51a62100000004d365bbc100000003922434a1000000018472a1c10000000397ef8041000000018a401d81000000029112ac010000000106d0d841000000037ef737b1000000029124fb810000000106df7e410000000106d7b161000000000000000,0x18548000000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,23],⟨[0],[1]⟩⟩,[(54081,.vote 0 1),(22661,.vote 3 4),(4570,.both 3 4),(2183,.successor 4),(1799,.both 5 6),(11731,.late 1 7),(2975,.slope 5 6)],0x10000000732de55b1000000067e8c299100000005ecda17d1000000078dd244910000000603858b41000000033a60ef9100000002b95999610000000554d32d7100000003d214eff100000001a0a1e72100000003d6855d7100000001a515f8f100000002bdd14f810000000118bc8d6100000002bdd14f810000000118bc8d610000000118b7b241000000000000000,0xc2a40000000,5⟩,
  ⟨⟨[0,0,1,3,5,7,31],⟨[0],[1]⟩⟩,[(61349,.vote 0 1),(28980,.vote 3 4),(2682,.vote 5 6),(51,.wait 5 6 5),(6938,.late 1 7)],0x1000000062f36787100000005c4a799c10000000568cd9b8100000005689530f100000004a238cc9100000003ea5b47410000000323fee2e100000003ea5b47410000000323fee2e10000000263af801100000003d9317901000000024f1daf01000000024f1daf01000000018a13ca010000000003312541000000000000000,0x100000000,6⟩,
  ⟨⟨[0,0,1,3,5,7,39],⟨[0],[1]⟩⟩,[(16265,.gap 3 5),(20556,.both 4 5),(17655,.successor 5),(5802,.late 1 4),(39722,.late 1 7)],0x10000002003d37e810000001d480fe3010000001aed5fc2810000001b9a4b56810000001b20bb86a100000010c0784a810000001070ed00010000001116f00b010000001070eff1c1000000076604a481000000163210df410000000c54b338e10000000c54b5ad0100000004eeaf12010000000c54b338e100000004eead1b8100000004eeaf1201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,47],⟨[0],[1]⟩⟩,[(18491,.vote 4 5),(2004,.successor 1),(3943,.wait 1 2 1),(2004,.gap 3 5),(23852,.both 4 5),(6567,.successor 5),(43140,.late 1 7)],0x100000020279820010000001cffd99a610000001b6ede5ce10000001bb46659a100000018d7c6bb6100000017d8c013010000001541a8718100000010422439e10000000d658f526100000009cf710881000000181825a641000000115f536ae10000000cb5c16d01000000082cb94e0100000005b9230781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,55],⟨[0],[1]⟩⟩,[(13599,.vote 3 4),(28800,.gap 3 5),(57601,.late 1 7)],0x1000000283be9580100000024c68208a100000021cbef05010000002503e885010000001e93ee320100000014ebfa5f0100000011b3f98c01000000202fe12e0100000019bfe6db010000000cdffbf901000000244ca67501000000134feef9010000001823e18f810000000cdff4a601000000066ff30001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,7,63],⟨[0],[1]⟩⟩,[(53624,.vote 3 4),(4746,.vote 4 5),(4012,.nested 0 1),(4012,.gap 3 5),(33605,.late 1 7)],0x10000001c5fefdf010000001c5fe9ac2100000019840f080100000019114644010000001635656d0100000012012a4a010000000eb280af0100000011e1aa53010000000f05c97c010000000a5ec5950100000013accd63010000000b44571d010000000c29e8a5010000000782e4be01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,3,5,11,1,1],⟨[0],[]⟩⟩,[(20805,.height 7),(1422,.vote 4 5),(29467,.vote 5 6),(16806,.vote 6 7),(241,.successor 2),(6564,.both 4 5),(10695,.nested 5 6),(14000,.nested 6 7)],0x100000015f24051c100000014b225c801000000131670714100000012a112f3a10000000ff2bf7a0100000010326b86810000000d4d5289610000000dbe3dd4410000000b762bbc01000000093be73d0100000009a21fad01000000079af56621000000049027da010000000b35413e410000000a7291c401000000092e18cc21000000086b6951e100000008fa2c4181000000073eaf9d4100000006234d14c1000000052454244100000003eff3f6410000000511f7d30100000003cd7edb210000000185629e010000000e57533bc10000000c3e34aa410000000bc8d72ca100000009dd3502010000000a1ce10e8100000007fa79606100000007a8b35c41000000062352930100000004abbf63010000000511f7d30100000003cd7edb210000000185629e0100000007a8b1314100000006e601b701000000062353bb41000000054d0d2801000000058cb93481000000042d02d56100000003188b82410000000255dc080100000001a0fa270100000002481740410000000185694481000000000000000,0xea240000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,1,2],⟨[0],[]⟩⟩,[(16990,.height 7),(11982,.vote 4 5),(30673,.vote 5 6),(14043,.vote 6 7),(189,.successor 2),(189,.successor 3),(5129,.both 4 5),(8207,.nested 5 6),(12599,.both 6 7)],0x10000001134c337b100000011ac660541000000100bd390810000000ef40b1e110000000d9ef56e910000000e434495210000000be2ad3e810000000a72b8c19100000008ea15025100000007219c6801000000078704fef100000005f14823710000000390c90a210000000992b93751000000081f5efde100000007d4de2d410000000689992c5100000007870e013100000005f14fa55100000004e6c621a100000003f648c61100000002f8a83c2100000003f634a1d100000002f89a808100000001303e21610000000b23104db10000000a1a9ce9a100000008521d2e0100000008ea2cfef10000000721b4b90100000004c13b8d810000000390e203e100000003f64a9ad100000002f8acd00100000001304cc761000000055969cc21000000042910743100000004c12045210000000390ce62e100000001c87b9b11000000013048752100000001c86b205100000001303d78a1000000000000000,0x38c6180000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,1,3],⟨[0],[]⟩⟩,[(16837,.height 7),(12252,.vote 4 5),(30912,.vote 5 6),(13925,.vote 6 7),(187,.successor 2),(187,.successor 3),(5083,.both 4 5),(8133,.nested 5 6),(12485,.both 6 7)],0x1000000110d14ea11000000114f1e4aa10000000fe6c9bf810000000ed19578310000000d8a674bb10000000e226d7a610000000bc75647810000000a5aa248b100000008d58713f100000007113396010000000775b8e0d100000005e3a7a6510000000388984e61000000097ca30ef1000000080c98e4a100000007c2d40ac1000000067a8340710000000775c1cc9100000005e3af157100000004db7e70e100000003ed27493100000002f1d7f8e100000003ed20927100000002f1d36501000000012d881a210000000a03213ce1000000083ecb2a0100000008d58904d1000000071135df0100000004b62ab88100000003889b47a100000003ed20927100000002f1d36501000000012d881a21000000054d00d461000000041f6ece9100000004b62ca96100000003889d90a100000001c4567731000000012d8b136100000001c450f8f1000000012d8769e1000000000000000,0xe31860000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,3,5,11,1,5],⟨[0],[]⟩⟩,[(15580,.height 7),(5684,.vote 4 5),(39040,.vote 5 6),(15790,.vote 6 7),(112,.successor 1),(224,.successor 3),(4563,.both 4 5),(7479,.nested 5 6),(11530,.both 6 7)],0x10000000ff75876410000000f80a194810000000e1a3c97e10000000dc01f00010000000bf2a300910000000c4646e7710000000a421c745100000009da4c9f310000000835e90ab1000000069180eca100000006965cf59100000005794f93010000000348c2d6c100000007f23841c10000000766181081000000069183ea11000000060563b8d100000006d9e12f7100000005793161510000000460f8ae3100000003a61f6ae100000002bc90378100000003913b415100000002bca71ae100000001183c104100000008c23115d10000000791b2bf91000000066d4a3b7100000005795c5e31000000046116d1d10000000348ccbbe100000002bcb96a6100000001184ab6410000000461063cd100000003d4e60b910000000348b83da100000002307c3b7100000001a45c0a310000000118374f610000000118499ee1000000000000000,0x1e9c1440800000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,1,7],⟨[0],[]⟩⟩,[(15305,.height 7),(15549,.vote 4 5),(32400,.vote 5 6),(13453,.vote 6 7),(165,.successor 3),(4493,.both 4 5),(7321,.nested 5 6),(11313,.both 6 7)],0x10000000f8a886b910000000fb08352110000000e4b81eda10000000d91f2b0910000000c65fdd4710000000cad8978810000000ac803a5c1000000097afc5c5100000008160240910000000678049ec1000000067d0710b10000000563ff2681000000033c0274e1000000089e529b51000000074979bee1000000071b6e2a4100000005edf60e8100000006bf83d4f10000000563fe6b010000000472f7dde10000000397fe2af100000002b201ae51000000038382411100000002b1fd1a71000000011400d1a1000000078bfa25210000000678005f41000000044fff62e1000000033c0229e100000002b1fd1a71000000011400d1a100000003c5f74771000000033bfdea61000000019dfd56d100000001140086a10000000113fcdd21000000000000000,0xf1870380000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,1,11],⟨[0],[]⟩⟩,[(15525,.height 7),(14001,.vote 4 5),(33948,.vote 5 6),(12838,.vote 6 7),(314,.both 2 3),(4592,.both 4 5),(7347,.nested 5 6),(11436,.both 6 7)],0x10000000f8782a0a10000000f7bff1ce10000000e0dbdca210000000d7e172a610000000c03a94ac10000000d38c844810000000b04aca581000000096b338e6100000007ef739c81000000069c68b80100000006fa63c62100000005825a1c21000000034e36708100000008eb14b56100000007fe58f1a1000000076eb251e100000006814d850100000006fa5e226100000005824fb5a10000000475e0db61000000038729fc4100000002c1282a8100000003ac342ce100000002c12cbe61000000011a1225810000000843769bc1000000069c640f81000000034e32478100000003ac342ce100000002c12cbe61000000011a1225810000000468371881000000034e2d9f01000000011a0dfc8100000001a7142141000000011a11a601000000000000000,0x1e31c38100000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,1,15],⟨[0],[]⟩⟩,[(14687,.height 7),(15031,.vote 4 5),(35625,.vote 5 6),(12544,.vote 6 7),(4344,.both 4 5),(6950,.nested 5 6),(10818,.both 6 7)],0x10000000ed114bc410000000ebc722c010000000d60b4db210000000ced8ef4a10000000b7d2f13810000000c425e4f410000000a6c75adc10000000901f95f610000000791997e4100000006411bc641000000064704a771000000053648e5f1000000032097b1c1000000089005107100000007a50eeaf10000000731e904710000000646f2def10000000686a9123100000005362a2c51000000045126e671000000036630c0f1000000029b1cc49100000003663d9231000000029b25ec51000000010ae21d410000000640ed38c10000000320756e81000000029b139cd1000000010ad37741000000032072d301000000010ace8001000000010ad5d301000000000000000,0x3c1c38780800000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,3,5,11,1,21],⟨[0],[]⟩⟩,[(12099,.height 7),(11947,.vote 4 5),(46289,.vote 5 6),(17161,.vote 6 7),(11,.successor 1),(17,.successor 2),(22,.successor 3),(451,.both 4 5),(4010,.nested 5 6),(7994,.both 6 7)],0x10000000dad6eb9610000000d847db8110000000c594225b10000000bad8c98010000000a6df400710000000acfafc4c1000000094735b421000000094e16443100000007c237d97100000006365a85210000000419fd8cd10000000397153021000000031e9b82c100000006254d0f0100000005a27b1181000000051f9f2df1000000049ccd3071000000051fae84310000000419ff8cb1000000041d6fafb100000003727211210000000296b30421000000020ebc0c91000000018be02901000000010c82a841000000051c0ba33100000004166e8c910000000310d28c610000000105963241000000020b490c710000000188770ef10000000105a627e1000000000000000,0x3da774d20742020000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,1,23],⟨[0],[]⟩⟩,[(12124,.height 7),(12723,.vote 4 5),(46030,.vote 5 6),(17906,.vote 6 7),(3623,.nested 5 6),(7594,.both 6 7)],0x10000000de85ee7310000000dbc38db410000000c8b3c04a10000000be5cb95f10000000aad4120a10000000b012881e1000000097c67b081000000097c67b08100000008079ef3410000000672e60dc1000000041cc17261000000039b26bc6100000003497442c100000006a48a142100000005a15dcfe100000005a15dcfe1000000049e318ba1000000051fcc41a1000000041c9ffd6100000004830242c1000000038fce12a100000002afdadcf1000000021662ec210000000194c836210000000123259441000000040c9b6c6100000003097551010000000103291a410000000184b4aac10000000103231c81000000000000000,0x1ed369a40e020400000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,1,31],⟨[0],[]⟩⟩,[(11666,.height 7),(12848,.vote 4 5),(46834,.vote 5 6),(17858,.vote 6 7),(3487,.nested 5 6),(7308,.both 6 7)],0x10000000d720052a10000000d22dba5410000000bfd6650410000000b77fe81c10000000a522458410000000a96b1170100000009209dc00100000009113fa241000000079b2c4b41000000063477120100000003f4d7b341000000037828c141000000032994288100000006e11b4bc100000005e7b7e98100000005e7b7e98100000004ee54874100000004ee54874100000003f4f1250100000004794c66c1000000037fe904810000000295e3c001000000020219e5c100000001856af3c100000001181a1f8100000002ec28b38100000000f95fe98100000000f968e081000000000000000,0xf69b4d207000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,1,43],⟨[0],[]⟩⟩,[(12052,.height 7),(10324,.vote 4 5),(45357,.vote 5 6),(16401,.vote 6 7),(109,.successor 1),(164,.successor 2),(219,.successor 3),(4467,.both 4 5),(3486,.nested 5 6),(7421,.wait 6 7 6)],0x10000000be754dfc10000000bfc5adc010000000ade7842e10000000a59dee2510000000950faf27100000009d5633cc10000000847eadee1000000073ee965b10000000635f6cfd1000000052cf0a161000000068e464601000000052cf82801000000031af80ec100000005b1617861000000052d03f8e100000004a86a9851000000042405c5d100000004a86e1021000000039f74cfa100000002967356710000000211ffddf1000000018d78cce100000003734e374100000002967e3a110000000108fcea01000000037350306100000002967fdf010000000108fe3ac1000000018d7dbf71000000010901aae1000000000000000,0xf01cb82e002000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,1,47],⟨[0],[]⟩⟩,[(1579,.height 6),(10570,.height 7),(10506,.vote 4 5),(46531,.vote 5 6),(16889,.vote 6 7),(160,.successor 3),(4354,.both 4 5),(3355,.nested 5 6),(5897,.wait 6 7 6),(160,.slope 1 2)],0x10000000bd0f991e10000000c070df9a10000000adc7249c10000000a723047610000000966c59f4100000009d1083021000000085b5b6201000000074fe7e3e100000006447d3bc1000000053912b741000000067da3352100000005391c3fc100000003223d1fc1000000058c55a001000000051d88c1c100000004b346bf61000000042d9681210000000497d9120100000003a7e6adc1000000029c732fa10000000216c2f161000000019112d6c1000000038c811cf1000000029c8d0791000000010b642601000000029ca1e0c1000000010b74d3c1000000010b731341000000000000000,0x3c072e0b8008000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,3,5,11,1,63],⟨[0],[]⟩⟩,[(5732,.height 6),(5732,.height 7),(17872,.vote 4 5),(50845,.vote 5 6),(19819,.vote 6 7)],0x10000000ccfe070010000000ccfe070010000000b87e398010000000b87e398010000000a3fe6c0010000000a3fe6c00100000008f7e9e80100000008f7e9e80100000007afed10010000000667f03801000000051ff36001000000047bf4f40100000003d7f68801000000051ff36001000000047bf4f401000000047bf4f40100000003d7f6880100000003d7f688010000000333f81c010000000333f81c01000000028ff9b00100000001ebfb4401000000028ff9b00100000001ebfb44010000000147fcd8010000000147fcd801000000000000000,0x3012180000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,1,65],⟨[0],[]⟩⟩,[(32398,.height 7),(12738,.nested 4 6),(36784,.nested 5 6),(18080,.successor 6)],0x100000023929f2a810000001cc3a86f810000001c8c39c30100000020fc2163410000001a6be1f4810000001585d45b81000000136e028ec100000016cbbe3201000000118ce4aa010000000c4e0b22010000000779098c81000000059623b90100000001d05812010000002c3ebb8e0100000024193e0e8100000029c7fdd40100000021c7fb0e810000001b86209801000000194bd172c10000001e025c9201000000176ab38e0100000010ad8fd0010000000b5342b1810000000872f817c100000003334854010000002102d16c810000001a17c5f9010000001ea3078d41000000182e221281000000132cba8581000000114b9ca0c1000000148dfe50010000000f6a7ebc010000000a46ff28010000000556a39e81000000038f17bf01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,1,67],⟨[0],[]⟩⟩,[(32110,.height 7),(12669,.nested 4 6),(36857,.nested 5 6),(18363,.successor 6)],0x10000002379231e410000001c99ec3b410000001c72db02c100000020edc16cf10000001a5c2bbd01000000156c92e741000000135cbe644100000016c44de601000000118319f3410000000c41e60081000000076002b041000000057fd67e8100000001bf7e1b010000002c5506578100000023e0883c010000002967ed63f1000000216821b4010000001b5501d36100000018fa7e5b410000001dd043dd010000001720d9ea4100000010716ff7810000000b193405c10000000843f57c6100000003129c12010000001a10ccb1c100000018304d7e0100000013259c9f41000000114bf82e410000000f7253bd410000000a4c37d381000000054f3c7a41000000038a285181000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,1,69],⟨[0],[]⟩⟩,[(32093,.height 7),(12454,.nested 4 6),(37072,.nested 5 6),(18381,.successor 6)],0x100000023615389810000001c8114fa810000001c5b041b0100000020f690d3c10000001a607797810000001554b4ac81000000135be2aa4100000016e23b080100000011994f60010000000c5063b801000000074815cf81000000056f92ad0100000001be8c68010000002d41e428c100000024ce666641000000296a876fc100000021673fdf810000001c5ae8a3c100000018f57c9e410000001de90350010000001732e95401000000107ccf58010000000b73ed1ec1000000082e3ba84100000003109b60010000001eb0679fc100000018356dbf81000000114bf82e4100000014b73130010000000f8964e4010000000a5b989801000000037ac78d01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,1,71],⟨[0],[]⟩⟩,[(31902,.height 7),(12397,.nested 4 6),(37131,.nested 5 6),(18569,.successor 6)],0x1000000234f5dc2410000001c6455f8410000001c4920a34100000020ed9be3910000001a566306810000001542e38441000000135081750100000016def81201000000119414dfc10000000c4931ad8100000007366946410000000560149c8100000001b36b49010000002ce9b7d5210000002480ffa42100000029218392910000002127cfa3810000001c1847732100000018bf7300010000001db064af010000001703066ac10000001055a826810000000b46d71121000000080e07556100000002faeb9e0100000018370cc981000000114c25f5010000000f8fb95fc10000000a5fd0ea810000000376b3d981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,1,75],⟨[0],[]⟩⟩,[(31104,.height 7),(12389,.nested 4 6),(37150,.nested 5 6),(19357,.successor 6)],0x1000000231d4c60410000001c050555c10000001c17445b0100000020be40ef010000001a270a0dc100000015113c55c100000013211bf92100000016b0b4cf010000001165bd78810000000c1ac6220100000007052c4b41000000052fbaae810000000184d775010000002b1b8b7cc100000022dfcecc8100000027e61c030100000020193076c10000001aa4121c4100000017dd8db7210000001ca2db380100000016222f36810000000fa18335010000000a48d34bc1000000079bdfb36100000002a02b32010000001308803ac1000000114d21ba210000000a612cd1010000000531320c410000000376215d81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,1,79],⟨[0],[]⟩⟩,[(31053,.height 7),(12137,.nested 4 6),(37402,.nested 5 6),(19408,.successor 6)],0x100000022ff57eb410000001be425cec10000001bf94fe60100000020c699c6410000001a2a2111c100000014f347e0c1000000131e30e72100000016d1d64101000000117ddbc9810000000c29e1520100000006e737d641000000051ac95a810000000181ec63010000002b608ac1a10000002327b9236100000027dcf26e41000000200db020c10000001aeee7852100000017cef65d210000001cb5655001000000162ea13f810000000fa7dd2f010000000a7d4448a1000000077e0c33e1000000029a550e01000000113b694a010000000a7333130100000003641b1b81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,11,1,85],⟨[0],[]⟩⟩,[(30256,.height 7),(14875,.nested 4 6),(34680,.nested 5 6),(20189,.successor 6)],0x100000023f20047c10000001ca9e325410000001cec502681000000201b5d68e100000019b84ee2c100000015e6a0054100000012ede59f210000001519cfc50100000010281855010000000b3660e50100000007db3fc2c100000005add083810000000152f205010000002aecf7a8c100000022e0b92c8100000026293cfce10000001ebfa01bc10000001ad47ab04100000016eea87d210000001a2120fe010000001428db33010000000e309568010000000abbfdb7c10000000788001d81000000024009d20100000013610388010000000e88c2a60100000009b081c401000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,3,5,11,1,87],⟨[0],[]⟩⟩,[(30212,.height 7),(14852,.nested 4 6),(34703,.nested 5 6),(20233,.successor 6)],0x100000023ed0409010000001ca2625e810000001ce753e7c10000002019e017b100000019b656bc4100000015e1a3c68100000012eb611721000000151a95860100000010280b83c10000000b3581818100000007d643840100000005a9a6d70100000001506d7d010000002ad65bb20100000022cca1bdc10000002618a47bb10000001eb1114d410000001ac2e7c98100000016e211d5210000001a15501701000000141ebc41c10000000e28286c810000000aaf73e101000000077ecd6101000000023b00c2010000000e8b3a5cc100000009b226e881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,11,1,95],⟨[0],[]⟩⟩,[(29879,.height 7),(14683,.nested 4 6),(34877,.nested 5 6),(20561,.successor 6)],0x100000023c61cedc10000001c68a443c10000001cc08843c1000000200d5d93f100000019a665508100000015baf399c100000012d77c0301000000151ed8d50100000010265f0c410000000b2de5438100000007afca45c10000000589821481000000013cf1b2010000002a2da69bc10000002236a82fc1000000259caacff10000001e4448ca810000001a3fa9c3c10000001683f5bb0100000019bcbc4f0100000013d2d8c4410000000de8f539810000000a51acebc10000000739faf88100000002152e240100000009be98f181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,11,1,107],⟨[0],[]⟩⟩,[(28172,.height 7),(13099,.nested 4 6),(36481,.nested 5 6),(22248,.successor 6)],0x100000022b3a05fc10000001af5568dc10000001bae7992c10000001fee7597310000001966d0758100000014a952c5c10000001272728881000000159c54db01000000106ba2fb410000000b3af11b81000000069f052bc100000004b287e68100000000d98d5c010000002655bce5010000001ebf21c401000000229a4c3e410000001b62faca81000000172886a30100000013cf08d08100000017b2157b0100000011efef47410000000c2dc9138100000008b222bf41000000063adbff210000000152f95801000000057d5ec7c100000003a8e9da81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,11,1,111],⟨[0],[]⟩⟩,[(28270,.height 7),(12362,.nested 4 6),(37216,.nested 5 6),(22153,.successor 6)],0x1000000226b13fc810000001ab24117810000001b65dae001000000201596d541000000197e80e9810000001460a1c3810000001278816fc1000000160bdaa90100000010c0bb0a010000000b759b6b0100000006562f8a810000000483e9160100000000df5c2d0100000026e01aa5c10000001f440c414100000022c9cf35010000001b7cf52e8100000017a7fddcc100000013d18ae7810000001836d5db010000001254e0f4010000000c72ec0d01000000086fe113c10000000606c55741000000015e047e01000000037432fb01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,11,1,127],⟨[0],[]⟩⟩,[(28271,.height 7),(14852,.nested 4 6),(34729,.nested 5 6),(22148,.successor 6)],0x100000023750643010000001bbc719f810000001c6fe4f4410000001fa58e90d100000019428031c1000000156ac3a5810000001277f1b2e100000014a70e54010000000fb51324410000000ac317f4810000000760810801000000053561370100000000df21950100000027678258010000001fcb2c8a410000002269a1a7d10000001b6f5ec9c1000000182ed6bc81000000140d9bcbe100000016d3ecec01000000114abd3d410000000bc18d8e8100000008f62b21010000000633d6d101000000015e5c6201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,11,2],⟨[0],[1]⟩⟩,[(28345,.vote 0 1),(5850,.vote 4 5),(22985,.vote 5 6),(4347,.nested 0 1),(266,.successor 2),(266,.successor 3),(7245,.both 4 5),(11592,.nested 5 6),(19103,.late 1 7)],0x10000000bc08255210000001099407ec10000000e21bc51e10000000a12bda2b10000000b496413710000000bf0c2c17100000009600aacd100000006b7255f9100000006b7255f91000000050960ad210000000598a100c100000004327e53e100000001adc86a01000000092ead4401000000078e0d4c2100000005e04899b100000006b737f56100000005096f8b610000000284b0569100000001adcfd9210000000284b0569100000001adcfd921000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,3],⟨[0],[1]⟩⟩,[(18919,.vote 0 1),(10651,.vote 4 5),(25948,.vote 5 6),(308,.successor 2),(308,.successor 3),(8377,.both 4 5),(13403,.nested 5 6),(22087,.late 1 7)],0x10000001065678a210000001132c97a41000000107fde71210000000de4ab88710000000d7be7adf10000000e8ee968210000000b7daff13100000008e33c07d100000007c3aa7a1100000005d2bbd32100000006786f74c100000004da4e91c100000001f0e7080100000008bc42512100000006cb4c573100000007c3c0cc2100000005d2ccf2e100000002e968e61100000001f0edc32100000002e96e645100000001f0f16ca1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,5],⟨[0],[1]⟩⟩,[(47372,.vote 0 1),(11483,.vote 3 4),(11792,.vote 4 5),(22859,.vote 5 6),(325,.both 4 5),(674,.wait 5 6 6),(5495,.late 1 7)],0x100000005f81d012100000005a3a5db81000000055ae66c2100000005642f7a5100000004c47ae4810000000420794221000000038511b8e1000000036f0e319100000002d954efd100000002444aa32100000001d023f2f1000000013f6785c100000001177a3581000000007a8989910000000066920e81000000003ea3186100000000289f9111000000001ea36a1100000000155638210000000013f6a821000000000000000,0x41e0f85f877f0f7be97befa6fbef4efbef5dfbf75efdfb5efdf57bf7cbdf4f7c47fff8000007ff9ffc0000000007ffe6fffbff2000000000000000000,24⟩,
  ⟨⟨[0,0,1,3,5,11,7],⟨[0],[1]⟩⟩,[(65294,.vote 0 1),(402,.vote 3 4),(21941,.vote 5 6),(146,.successor 3),(1341,.both 4 5),(2634,.both 5 6),(8242,.late 1 7)],0x10000000666bfe98100000005e80f28c1000000057f1f098100000005bea74db100000004d9be7d41000000048f24ae3100000003e1684541000000047529e13100000003b970be5100000002ea4a33e100000002af2b34d100000001f0b71281000000014bf85c41000000011e05f9f100000000cde70c21000000007b83d7b10000000052597b6100000000525f5b21000000000000000,0x8020c0000f0001009009000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,3,5,11,11],⟨[0],[1]⟩⟩,[(72838,.vote 0 1),(1237,.vote 3 4),(8252,.vote 5 6),(4750,.nested 5 6),(9955,.late 1 7),(2969,.slope 4 5)],0x100000005bf11048100000005260b826100000004a2406b8100000005352a4881000000041859af8100000003a7695501000000031d829901000000046b4a988100000003a36b9a8100000002fd861f0100000002d28d25010000000248a669010000000129d51e0100000000a9dbe3010000000054ea480100000000a9dbe30100000000fed4d10100000000a9e33601000000000000000,0x19004000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,15],⟨[0],[1]⟩⟩,[(72654,.vote 0 1),(1461,.vote 4 5),(17850,.vote 5 6),(3,.both 4 5),(5,.both 5 6),(8028,.late 1 7)],0x100000006c539b0e10000000649d30a6100000005df8adce100000005dfa6f83100000004f9f686c100000004f9e0576100000004144d14e100000005618437b1000000047beb5cb1000000039659814100000002b114056100000001cb7825e100000001cb19cc2100000000007afee1000000000025e90100000000002f2ce1000000000000000,0x4811020440603000,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,1],⟨[0],[]⟩⟩,[(13954,.height 7),(34354,.vote 3 4),(450,.vote 4 5),(37287,.vote 6 7),(8587,.nested 6 7),(5367,.slope 5 6)],0x10000000c9885e7c10000000c1daf5f410000000acbe07d810000000acbe07d8100000008ff3b1341000000073295a9010000000565f03ec10000000565f21381000000049935f78100000003994ad48100000005ff7b7f0100000004cc6329c100000003994ad48100000004cc68a80100000003ffac8c0100000002ffc1690100000001331a2a0100000006990315c10000000565eac0810000000565eac0810000000432d26b4100000002ffba160100000001cca1c0c100000001cca3958100000001331680810000000099896b8100000002662d010100000001cca1c0c10000000133168081000000026634540100000001cca73f0100000001331a2a01000000000000000,0x180e000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,21,2],⟨[0],[1]⟩⟩,[(51182,.vote 0 1),(14038,.vote 5 6),(14417,.vote 6 7),(3615,.nested 5 7),(4519,.wait 6 7 7),(12229,.late 1 8)],0x10000000ad0577d810000000a605565610000000998737ce100000009cdc410610000000895e00fc1000000081497bf81000000071204526100000008cb30a34100000007934ca2a1000000060f70e541000000050ce044c1000000040a4cd7a10000000307b96a8100000004147eda41000000035de4fea100000002866bfcf100000001029290410000000553789421000000050cdff3c1000000048b95cec1000000040a4d7e810000000389035981000000040a4ba9c10000000307b9348100000002052894010000000183de6f010000000102944a010000000183d8f0c1000000010290a081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,3],⟨[0],[1]⟩⟩,[(17486,.vote 5 6),(41598,.vote 6 7),(6920,.nested 5 7),(8651,.wait 6 7 7),(25345,.late 1 8)],0x100000016dd128d0100000015577c7da10000001450a876a100000014b6b67b61000000122a4c65010000001132d1e7010000000f0c75d56100000012905a69c10000001003f053610000000ce619c3c10000000af724c7c100000008d0c8b62100000006aa6ca48100000008ace2d5410000000717fa8fe1000000055fd3dc91000000025db4814100000009aafc310100000008b37a600100000007bbffe20100000006c47e110100000007bbf88f0100000005ccfc400100000003de07440100000002e685730100000001ef03a20100000002e66f7a0100000001eef4fc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,5],⟨[0],[1]⟩⟩,[(14937,.vote 5 6),(17912,.vote 6 7),(56,.wait 1 2 1),(832,.both 3 4),(832,.successor 4),(12155,.both 5 6),(20114,.nested 6 7),(33162,.late 1 8)],0x10000001c12cacee10000001a118b2321000000185ddddae10000001d2a4b016100000018ca586be100000014a8f423d10000001424022691000000196c736cd100000015cf59909100000011162e5ff10000000d3f19a9f10000000baa83567100000008bfe382e10000000baa7ea4f100000009b8bbce41000000074a8f37d100000002ea9cd001000000100a8959610000000d1fe52be10000000a35443b510000000e953ef9910000000baa99092100000008bff655a1000000045ffb4e7100000002eaa9e2e100000005d54150f1000000045ff051f100000002eaa28fe1000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,7],⟨[0],[1]⟩⟩,[(28061,.vote 3 4),(33384,.vote 6 7),(213,.successor 3),(213,.successor 4),(5805,.both 5 6),(11611,.wait 6 7 7),(20712,.late 1 8)],0x1000000128a1667a1000000114bb778a1000000103f9b3ea1000000115b8b3f810000000f2a20ec210000000d31a699e10000000b514758310000000bd69208510000000a9bde1531000000090ec18971000000093b94861100000007b65758b100000005e69d27a1000000072931b33100000005a3fbd8d10000000487579cf10000000247153741000000060dcc0f21000000047c07b271000000047c02d071000000035d0c7f510000000204a24e91000000015872b92100000002048c55910000000158641321000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,11],⟨[0],[1]⟩⟩,[(57134,.vote 0 1),(12719,.vote 5 6),(8757,.vote 6 7),(122,.both 2 3),(130,.successor 4),(3549,.both 5 6),(7229,.wait 6 7 7),(10361,.late 1 8)],0x100000009038075a10000000863b9f70100000007db123aa1000000082952d4810000000700ebaea100000006d039773100000005f61a0051000000074f6ee0f10000000627017e81000000051c2993a1000000044224a9110000000368135c71000000028e1676a1000000037a3b660100000002bed586210000000221051dd100000000da03b8c100000003682a943100000002fb0cf9b1000000028e1e696100000001b4197ed100000001470a0e9100000000da0f052100000000da005f21000000000000000,0x800000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,3,5,11,21,15],⟨[0],[1]⟩⟩,[(59063,.vote 0 1),(9097,.vote 3 4),(7947,.vote 5 6),(7512,.vote 6 7),(299,.successor 4),(2745,.both 5 6),(5393,.both 6 7),(7944,.late 1 8)],0x100000006b6507eb1000000063c3463b100000005d308e6b100000006630604510000000577307b5100000004f5870601000000049c77e07100000005ba677c2100000004ce90e70100000003f3d7400100000003236c676100000002a292f23100000001f9f0398100000002c3822d31000000022bfd1d3100000001a594fb5100000000a8a697a1000000024e30cdc100000001f9e3792100000000fcf2772100000000a8a30a4100000000a89d64a1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,21],⟨[0],[1]⟩⟩,[(49796,.vote 3 4),(2998,.vote 6 7),(14449,.nested 6 7),(246,.late 1 6),(23603,.late 1 8),(8908,.slope 5 6)],0x100000012ad911da1000000113ef9e74100000010033dd2a100000010033dd2a10000000d58ea87a10000000aae973ca1000000080443f1a100000007cd155b6100000006c72f756100000005c1498f61000000087f9aa6a100000006db2d41a1000000059e18c561000000082f2f300100000006d1fca801000000051d7d7e01000000020bcbcc010000000334d77f81000000022ef1998100000001290bb381000000020bc0cf8100000004179798010000000311b1b201000000020bcbcc01000000000000000,0x2180000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,23],⟨[0],[1]⟩⟩,[(49344,.vote 3 4),(3102,.vote 4 5),(9627,.vote 6 7),(11899,.both 6 7),(19642,.late 1 8),(6387,.slope 5 6)],0x1000000102f5263310000000f0165f7710000000dfd5c15310000000dfd5c15310000000bcb65c73100000009996f79310000000767792b3100000007f2b28e1100000006850f69b100000005678e0b11000000080c0f49c10000000690d4c4c10000000547a56da100000006fa0293f1000000057ec4f4e1000000043136005100000001ed1a07e1000000016d715de100000000b6b594e1000000016d715de10000000224335b01000000016d779201000000000000000,0x8820200000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,21,31],⟨[0],[1]⟩⟩,[(57615,.vote 0 1),(22420,.vote 3 4),(2692,.vote 6 7),(3050,.both 5 6),(5683,.both 6 7),(8540,.late 1 8)],0x10000000725b6e00100000006a27179810000000631620c010000000688a4ea010000000594501601000000052aa421e1000000045bfa6311000000052170b4710000000477d9672100000003a8dfcf61000000034df9a7e100000002b0e7b1e10000000232264ce100000003140c9351000000026b0c6a5100000001d4697de100000000bb613ee100000001d46cb23100000000bb63cf2100000000bb598c41000000000000000,0x40000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,43],⟨[0],[1]⟩⟩,[(34038,.vote 0 1),(35406,.vote 3 4),(23291,.vote 4 5),(3633,.late 1 7),(3633,.late 1 8)],0x100000006e6ff130100000006774ef04100000006171d4d0100000006171d4d0100000005473b8701000000047759c10100000003a777fb0100000003a777fb01000000033f87180100000002b4f09401000000033f87180100000002b4f094010000000207b46f010000000207b46f01000000019fc38c010000000137d2a90100000000cfe1c601000000019fc38c010000000137d2a90100000000cfe1c601000000000000000,0x102e0000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,21,47],⟨[0],[1]⟩⟩,[(36858,.vote 0 1),(34075,.vote 3 4),(22404,.vote 4 5),(3331,.late 1 7),(3331,.late 1 8)],0x100000006541c890100000005edb52cc10000000595829701000000059582970100000004d6e8a50100000004184eb3010000000359b4c1010000000359b4c10100000002fa67c801000000027b567c010000000339f06e01000000027b567c0100000001dc80dd0100000001dc80dd01000000017d33e401000000011de6eb0100000000be99f201000000011de6eb0100000000be99f201000000000000000,0x81700000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,21,63],⟨[0],[1]⟩⟩,[(51543,.vote 0 1),(35237,.vote 3 4),(5513,.vote 6 7),(3854,.late 1 7),(3854,.late 1 8)],0x100000007527c2a0100000006dc00bb810000000675f516010000000675f5160100000005996e020100000004bce6ee0100000003e05fda0100000003e05fda0100000003721c50010000000303d8c601000000044ea3640100000003721c50010000000295953c01000000022751b20100000001b90e2801000000014aca9e0100000000dc87140100000000dc871401000000000000000,0x1000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,85],⟨[0],[1]⟩⟩,[(14236,.vote 5 6),(24676,.gap 5 6),(5867,.late 1 6),(55220,.late 1 8)],0x10000002f223150010000002b77346361000000284e7ac3010000002bb852600100000024e49bd301000000217ac436010000001e10e54601000000284e737001000000217abce3010000001aa706560100000013d3571c010000001069782c010000000cff993c0100000020d2c466010000001d68ecc90100000017f63f6e810000000c57b6b8010000000da75e74010000000a3d86d70100000006d3af3a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,87],⟨[0],[1]⟩⟩,[(13714,.vote 5 6),(24731,.gap 5 6),(6046,.late 1 6),(55509,.late 1 8)],0x10000002f7acc6b010000002bc89de2e10000002899b222010000002c0a3b9d01000000252921540100000021b897d9010000001e48070b010000002899aacf0100000021b89086010000001ad7763d0100000013f66347010000001085d279010000000d1541ab01000000273f990f010000001d9aef8501000000181ba7d9010000000c68401e010000000a519c710100000006e112f601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,95],⟨[0],[1]⟩⟩,[(14220,.vote 5 6),(24263,.wait 5 6 5),(5357,.late 1 6),(56160,.late 1 8)],0x1000000304a3f5f210000002c98a65f41000000296a3b68210000002cb9aac42100000025d9a6cd2100000022cb5468410000001f3abfcd41000000292916292100000022491232210000001baa2b32410000001489128c0100000010f87df1010000000d67e956010000002b858120b100000021ef51a4b1000000189a3f1fd10000000c8d804001000000072118a641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,21,127],⟨[0],[1]⟩⟩,[(10328,.height 0),(51227,.vote 5 6),(38445,.late 1 8)],0x100000026ab484f0100000026ab4e0b21000000225f5cb801000000225f5cb8010000001e137121010000001e12bbdac100000019c7858a010000001e1371210100000019c7858a01000000157b99f301000000157b99f301000000112fae5c010000000ce3c2c501000000157b99f301000000112fae5c010000000ce3c2c5010000000897d72e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,3,5,11,23,1],⟨[0],[]⟩⟩,[(13453,.height 7),(33679,.vote 3 4),(40408,.vote 6 7),(7668,.nested 6 7),(4792,.slope 5 6)],0x10000000c4d3311810000000bdf8203810000000a9575d3810000000a9575d38100000008ddb895810000000725fb5781000000056e3e19810000000660f2ab0100000004a9356d0100000003b680db810000000605938e0100000004d6eff80100000003a84c620100000003e73b390100000002f486a781000000014b05360100000005e44d7d0100000004d212da0100000004d212da0100000003bfd8370100000002ad9d9401000000019b62f10100000002247c9901000000011241f6010000000089284e01000000022483ec01000000019b62f101000000011241f601000000019b4cf8010000000112335001000000000000000,0x603c0000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,11,23,2],⟨[0],[1]⟩⟩,[(45207,.vote 0 1),(16631,.vote 5 6),(16211,.vote 6 7),(151,.successor 3),(4117,.both 5 6),(6708,.nested 6 7),(10976,.late 1 8)],0x10000000a1e76322100000009d5b46c210000000918bc3e21000000092a3eaa21000000082484b62100000007aa6d563100000006b635ce310000000850000c510000000752ee666100000005dbf7306100000004cdbdf61100000003d9866e1100000002edf73421000000032e144ac1000000026295ce2100000000f437880100000005109ec42100000004cdc25a210000000453a6962100000003d98f3631000000035f73723100000003fc2c0a6100000002ff50986100000001f1175e110000000176fb9a110000000105882421000000016e57b01100000000f4405021000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,3],⟨[0],[1]⟩⟩,[(34700,.vote 6 7),(450,.successor 3),(12246,.both 5 6),(19954,.nested 6 7),(32650,.late 1 8)],0x10000001d05234b610000001b7b386e910000001a66911dd10000001911372ba100000016547c92e100000015c39b3f81000000121b609fa1000000151d4b0be1000000122c8475410000000e70c66d210000000e4a29d9e10000000b73ada06100000008b6f1cac1000000097592aa8100000007182ee3b100000002d67890010000000e4a356e410000000c77069cc10000000b73b9cca10000000997f6efa100000009c2ded2a1000000075899052100000005c6c029e1000000045b803861000000030a00aac10000000441b56fe100000002d679bfc1000000000000000,0x90000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,5],⟨[0],[1]⟩⟩,[(4384,.vote 5 6),(27263,.vote 6 7),(848,.both 3 4),(848,.successor 4),(12383,.both 5 6),(20491,.nested 6 7),(33784,.late 1 8)],0x10000001c9fc78ce10000001a987987e100000018dafea5e10000001c7f7a0ab100000018027470610000001512a37011000000134ec65911000000180983d8a100000013cc34f1910000000f974d65110000000d81f237b10000000be28721f100000008e9e394e100000009e7775741000000076d96f47100000002f8a1ae010000001053f33d210000000d5edf97e10000000a64e14f110000000da34df7a10000000ae24fe7910000000829b932110000000474f2eef100000002f8a038e10000000474f86d3100000002f8a3e261000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,7],⟨[0],[1]⟩⟩,[(15853,.vote 5 6),(31239,.vote 6 7),(366,.successor 3),(366,.successor 4),(9963,.both 5 6),(15941,.nested 6 7),(26271,.late 1 8)],0x10000001665ce736100000014d1fc86c10000001380a89061000000161da4f0a100000013a00b3b610000001086936751000000102978909100000013a4b794b100000011510295610000000dda6ddca10000000a9260dd71000000093c4b033100000006ed3c336100000007b2326a4100000005c5aab951000000024f165c010000000a63b1cb610000000814aa4e91000000093c34536100000006ed2ac8a10000000376931d31000000024f0f7b6100000003768d9ef1000000024f0bd1e1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,11],⟨[0],[1]⟩⟩,[(60295,.vote 0 1),(12791,.vote 5 6),(10087,.vote 6 7),(4308,.wait 6 7 7),(4308,.late 1 6),(8212,.late 1 8)],0x10000000a74e7d68100000009b474e781000000090eb49e81000000097e65b5010000000818327d0100000007b4110c0100000006bd8eea810000000887e393810000000721b05b8100000005c70cc90100000004d08b510100000003da092f8100000002e3870e010000000347a82a4100000002684553c100000000f682cb0100000003da05e001000000035ec5240100000002e384680100000001ed02f0010000000171c2340100000000f681780100000000f6817801000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,15],⟨[0],[1]⟩⟩,[(61055,.vote 0 1),(10983,.vote 5 6),(7956,.vote 6 7),(365,.successor 4),(3353,.both 5 6),(6586,.both 6 7),(9701,.late 1 8)],0x1000000083240ae41000000079d22ad61000000071cb46f4100000007cc8c1f8100000006ac8e8981000000060e35359100000005a17769f100000006d4e930b100000005deb4bf2100000004d399d72100000003d502acf10000000337af51110000000269ca2d6100000002a7075ba10000000202e0c61100000000cdf0c44100000002d0acbb110000000269c78a610000000134d5667100000000cde8a4e100000000cdf640a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,21],⟨[0],[1]⟩⟩,[(48268,.vote 3 4),(6568,.vote 6 7),(13897,.nested 6 7),(22582,.late 1 8),(8685,.slope 5 6)],0x1000000120deeb8c100000010b2d13a810000000f87db36c10000000f87db36c10000000d01c7b4c10000000a7bb432c100000007f5a0b0c100000009e17273c100000006ecd6216100000005d2f35981000000088abe84c100000006fd25d9c100000005d2f35981000000067888440100000004da66330100000001f0f5ae0100000003e206d34100000001f107fd8100000000f88d268100000001f107fd8100000002e970850100000001f0f5ae01000000000000000,0x90000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,23],⟨[0],[1]⟩⟩,[(10085,.vote 0 1),(45621,.vote 3 4),(5960,.vote 6 7),(11795,.nested 6 7),(19167,.late 1 8),(7372,.slope 5 6)],0x10000000f52f865410000000e2c5920a10000000d2e9918410000000d2e9918410000000b0a39cb4100000008e5da7e4100000006c17b314100000007c140cae100000005f13ec82100000004f1792e81000000074006364100000005ee910d4100000004f1792e81000000057e18f001000000041e92b40100000001a5d4480100000001a5d09e8100000000d2e67a8100000001a5d09e810000000278be6c0100000001a5d44801000000000000000,0x4480000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,31],⟨[0],[1]⟩⟩,[(56728,.vote 0 1),(21807,.vote 3 4),(2930,.vote 6 7),(3273,.both 5 6),(6098,.both 6 7),(9163,.late 1 8)],0x100000007ab1e2d21000000071e453c0100000006a4f65c2100000007029a872100000005fc72b621000000058b17d83100000004ad5c67d100000005bdba424100000004cb47223100000003ed33aa41000000038b9cf4d100000002e3194ed1000000025b1d16610000000298382e6100000001f697f95100000000c906ef4100000001f6a2542100000000c90f37e100000000c90c3ea1000000000000000,0x400000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,43],⟨[0],[1]⟩⟩,[(75259,.vote 0 1),(13671,.vote 3 4),(2404,.vote 4 5),(4333,.late 1 7),(4333,.late 1 8)],0x10000000795e406010000000710aece41000000069df458010000000719ec2f010000000621fc81010000000553a63d01000000045bb68f0100000004d7ae660100000003dfbeb801000000033a74440100000003dfbeb801000000033a744401000000026bd7330100000001efdf5c010000000173e7850100000000f7efae0100000001efdf5c010000000173e7850100000000f7efae01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,3,5,11,23,47],⟨[0],[1]⟩⟩,[(70746,.vote 0 1),(15790,.vote 3 4),(5418,.vote 4 5),(4023,.late 1 7),(4023,.late 1 8)],0x100000007a4aea50100000007290129c100000006be7bfb0100000006be7bfb0100000005d849510100000004f216a701000000040be3fd01000000047efd52010000000398caa80100000002ff538c0100000003e586360100000002ff538c01000000023f7ea90100000001cc65540100000001594bff0100000000e632aa0100000001594bff0100000000e632aa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,63],⟨[0],[1]⟩⟩,[(52066,.vote 0 1),(33377,.vote 3 4),(6796,.vote 6 7),(3880,.late 1 7),(3880,.late 1 8)],0x1000000075f21780100000006e7d96a0100000006811d880100000006811d880100000005a319980100000004c515a80100000003e711b801000000045613b00100000003780fc00100000003090dc801000000045613b00100000003780fc001000000029a0bd00100000001bc07e001000000014d05e80100000000de03f00100000000de03f001000000000000000,0x84000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,87],⟨[0],[1]⟩⟩,[(14979,.vote 5 6),(26559,.gap 5 6),(2673,.late 1 6),(55790,.late 1 8)],0x10000002d6ff2520100000029ed4afd6100000026e74e85010000002a2ba4150100000023a3004801000000205eaab8010000001d1a5c7b0100000026e755d801000000205eb20b0100000019d60e3e01000000134d631e01000000100914e1010000000cc4c6a4010000001cce00240100000017c13f51010000000c7854540100000009cd00b0010000000688ab2001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,23,95],⟨[0],[1]⟩⟩,[(15503,.vote 5 6),(26014,.wait 5 6 5),(2008,.late 1 6),(56475,.late 1 8)],0x10000002e58686d410000002ad572652100000027cf3224410000002af0e966410000002467b31d41000000218bcbc7810000001e244cc08100000027896a5f4100000021003416410000001abccdb98100000013edbf5d0100000010864056010000000d1ec14f010000002175e4ace1000000184a3a16210000000c9f86820100000006cf0e5c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,23,127],⟨[0],[1]⟩⟩,[(9545,.height 0),(54922,.vote 5 6),(35533,.late 1 8)],0x100000023bd772f0100000023bd7215210000001fc4dbb8010000001fc4dbb8010000001bcc4041010000001bcc40410100000017d3a4ca010000001bcc40410100000017d3a4ca0100000013db09530100000013db0953010000000fe26ddc010000000be9d265010000000fe26ddc010000000be9d2650100000007f136ee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,1],⟨[0],[]⟩⟩,[(14083,.height 7),(20653,.vote 0 1),(13975,.vote 5 6),(37683,.vote 6 7),(5086,.wait 5 6 5),(8520,.nested 6 7)],0x10000000d84c7f6410000000d0ae6ca410000000bb4ec67410000000c466f61410000000a7693d24100000009f2b6fc8100000008b45e67810000000b0816cc4100000009383b3d41000000077605d2810000000637b3960100000004f95b010100000003bb026c01000000031bcc5e21000000013e514201000000074d31ac41000000061c7ebe4100000006ae01b841000000057d4eca4100000004f971f481000000045a420081000000060ed1c44100000004de1ed64100000003bb120c81000000027cbfd00100000001dd8fdc01000000013e5fe801000000013e523c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,2],⟨[0],[1]⟩⟩,[(36573,.vote 6 7),(11651,.wait 5 6 5),(19516,.nested 6 7),(32260,.late 1 8)],0x10000001cfcc12f810000001c4d5294010000001a16a56881000000192cbac2510000001635c2d85100000015b8452031000000120a5db1e10000001554be29f100000012455dbaf10000000e3e13f1910000000e3e1670010000000b64dec001000000088ba71001000000071f08b99100000002d937b0010000000ec99c06210000000dff8ab2a10000000c3d7ff0510000000b64dcc141000000097eb6a1e100000009b9b6aaf1000000071f08b99100000005b26f60010000000445d3880100000002d937b00100000002d935b141000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,3],⟨[0],[1]⟩⟩,[(30481,.vote 6 7),(9348,.wait 5 6 5),(19798,.nested 6 7),(5174,.late 1 6),(35198,.late 1 8)],0x10000002380d0943100000021327a8b510000001fa99a97510000001ed6e398c10000001af50734910000001a3eedb42100000015ccc013010000001a22dfde81000000162d6dbb010000001135db56010000001135eb0a010000000dc4bcc3810000000a538e7d01000000089ae7a5c1000000037131f00100000011039a3f010000000ee8d86c910000000dc4a0d2010000000b792a43010000000bd9d7eb01000000089ade7e0100000006e2553a010000000529bfeb8100000003712a9d01000000037120fb01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,5],⟨[0],[1]⟩⟩,[(26645,.vote 6 7),(13475,.wait 5 6 5),(22571,.nested 6 7),(37309,.late 1 8)],0x100000020079e74210000001dca215a410000001bdc332d210000001e8e5ee69100000019af9d31e100000017b33c0ad100000014dd280c2100000019ee411f110000001521651bd10000001078b294310000000f35c7dc810000000d2d532ac100000009e1fd0081000000083c5b2a91000000034b50ac0100000011611c36910000000e2802d7e10000000afb3608210000000e66a6c5110000000b3f7317d1000000083c68e63100000004f1097cc1000000034b5ba881000000034b5ea941000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,7],⟨[0],[1]⟩⟩,[(3200,.vote 0 1),(16480,.vote 5 6),(33795,.vote 6 7),(318,.successor 4),(8665,.both 5 6),(14119,.nested 6 7),(23422,.late 1 8)],0x10000001413fa632100000012abf371e10000001175de892100000013ca3a61e100000011880217210000000ee9fb50710000000e8e091b31000000117f675e410000000f4f6147810000000c79d320e100000009895259d10000000851349e11000000063cf1c9210000000532b97b410000000214526a010000000936b86f210000000746e8a831000000080840d481000000063cdbe2e1000000031e66951100000002144cf521000000021441f8a1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,11],⟨[0],[1]⟩⟩,[(44249,.vote 0 1),(21017,.vote 6 7),(6380,.wait 5 6 5),(10687,.nested 6 7),(17666,.late 1 8)],0x10000000f6846ffd10000000e5edefb910000000d74fe14510000000d66f345810000000b722703410000000be4e3d1f100000009e116e3c10000000b61f22621000000096884802100000007cca677e100000007ccade701000000063d5849c100000004ae02ac8100000003e6506ec1000000018f577201000000063d4aa6810000000533108dc100000003e64bdae1000000031ea791010000000256fdacc1000000018f53c881000000018f4f4d01000000000000000,0x40000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,15],⟨[0],[1]⟩⟩,[(62207,.vote 0 1),(10957,.vote 6 7),(184,.successor 4),(4998,.both 5 6),(8144,.nested 6 7),(13510,.late 1 8)],0x10000000b94c8a9c10000000ac51e05810000000a124277c10000000a50460d0100000008d050ac01000000089638d321000000079889bb2100000008aa61b4a1000000072d1f2aa100000005ff21e26100000005802d4ee100000004cc2952e100000003991911c100000002ff90f13100000001330b840100000003ff672f2100000002ff85186100000001cc8c88e100000001330209c100000001330209c1000000000000000,0x20000,4⟩,
  ⟨⟨[0,0,1,3,5,11,31,21],⟨[0],[1]⟩⟩,[(38535,.vote 0 1),(36660,.vote 3 4),(2405,.vote 6 7),(6893,.nested 6 7),(11200,.late 1 8),(4308,.slope 5 6)],0x100000008e04ad9210000000834223121000000079fdb9921000000079fdb9921000000065f6c5921000000051efd192100000003de8dd921000000058a17c4d1000000043a7e87c100000002cf6c0ee100000004287ba12100000003634d1d2100000002cf6c0ee10000000268315c8100000000f672d20100000002684aff010000000171c7b241000000007b44658100000000f685218100000000f6817801000000000000000,0x44800000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,23],⟨[0],[1]⟩⟩,[(51496,.vote 0 1),(23741,.vote 3 4),(4587,.vote 6 7),(3826,.both 5 6),(6122,.nested 6 7),(10229,.late 1 8)],0x1000000089643c6c100000007f9080fe100000007719c57c100000007df12cdc100000006ba6b5ec1000000064a9bfed1000000055782616100000006d04e1ca100000005d77065210000000497168be100000003fb9a64210000000344696b2100000002c10dd041000000024b86b21100000000eb01220100000003166cff21000000024b93b6e100000000eb0b8c4100000000eb043941000000000000000,0x400000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,31],⟨[0],[1]⟩⟩,[(67720,.vote 0 1),(9466,.vote 5 6),(5512,.vote 6 7),(3281,.both 5 6),(5250,.nested 6 7),(8772,.late 1 8)],0x1000000075d26af2100000006d65059a100000006622ea32100000006c00d662100000005c5155a21000000056e1cd9f100000004d10390f1000000067bdab5c10000000580e2a9c100000004b9442ce1000000036a603c5100000002cd46f351000000025ca0f6a100000001f7d64d8100000000c987cc01000000025cacc8e100000000c9915ea100000000c98a0ba1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,43],⟨[0],[1]⟩⟩,[(85282,.vote 0 1),(7060,.late 1 7),(7458,.late 1 8),(199,.slope 6 7)],0x10000000b3f1375010000000a5fea46c1000000099fb673010000000a3ac5e241000000089a9e7151000000080059710100000006f9ac9181000000089dc82d0100000006fe6b2b01000000055f0e29010000000660fc6f01000000055590f60100000004002cb881000000026f0b8301000000019f5d0201000000033eba0401000000026f0b8301000000019f5d0201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,47],⟨[0],[1]⟩⟩,[(86117,.vote 0 1),(6914,.late 1 7),(6951,.late 1 8),(18,.slope 6 7)],0x10000000b5bcb05010000000a8694f8a100000009cf06440100000009cf3e6b0100000008427d685100000008423289a100000006b5a9ae010000000842c8470100000006b619fc0100000005296bb10100000006b539600100000005288b150100000003de6a24810000000253106d01000000018cb59e010000000252fa7401000000018ca6f801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63],⟨[0],[1]⟩⟩,[(87243,.vote 0 1),(702,.vote 6 7),(6027,.late 1 7),(6027,.late 1 8)],0x10000000a09e3c0710000000956d61bc100000008b7412c0100000008a885dd7100000007544244010000000768c5bb01000000060584e801000000074360fa0100000005ea82d8010000000491a4b601000000062e08000100000004d529de01000000037c4bbc0100000002054d33010000000158de22010000000158de2201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,3,5,7,5,23,0,0,0,0,0] [0,0,1,3,5,11,31,63,31,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated40) (Vetted.all validated41)) (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44)))) (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47))) (Vetted.join (Vetted.all validated48) (Vetted.join (Vetted.all validated49) (Vetted.all validated50)))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H2_R1.H3 := by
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
