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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,11,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,11,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,3,5,15,15],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,3,5,11,31,63,31,0,0,0,0] [0,0,1,3,5,15,15,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31],⟨[],[0]⟩⟩,[(1894,.height 6),(8349,.height 7),(77020,.vote 1 2),(12737,.vote 6 7)],0x10000000a99cb7201000000084faf8001000000084faf8001000000072aa187010000000760d19901000000063bc3a0010000000605938e010000000516b5a7010000000671f3b201000000054ce5b9010000000427d7c00100000003bb779c0100000002cc99b50100000001ddbbce01000000006c602401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,43],⟨[],[0]⟩⟩,[(8150,.height 5),(53845,.height 7),(15158,.vote 5 6),(22848,.gap 5 6)],0x10000002f969b8f0100000028a8ea9e010000002c1fc6c001000000253215cf0100000021bb39ad010000001e4464de0100000021bb4100010000001acd900f0100000013dfd7cb01000000106902fc010000000cf22e2d010000001d5b55c80100000017b471ba810000000c09091e010000000a6494660100000006edb84401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,47],⟨[],[0]⟩⟩,[(7572,.height 5),(54427,.height 7),(15623,.vote 5 6),(22378,.wait 5 6 5)],0x1000000305c29b3c1000000296e5b76c10000002cc73bd0c100000025d96d93c100000022bc9b2c810000001f27ad498100000022447fb0c10000001b92bf66810000001468e2cd0100000010d3f4ea010000000d3f070701000000215b3d8aa100000018293fe2610000000c2a5682010000000729dc9981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,63],⟨[],[0]⟩⟩,[(43944,.height 7),(56056,.vote 5 6)],0x10000002c333b38010000002749fbc0010000002749fbc0010000002260bc4801000000222a519e010000001d777cd0010000001d777cd001000000188e3d5801000000188e3d580100000013a4fde0010000000ebbbe680100000013a4fde0010000000ebbbe680100000009d27ef001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,0],⟨[],[0]⟩⟩,[(47420,.height 7),(7695,.wait 5 6 5),(44885,.nested 6 7)],0x10000002a7b54456100000023f1b83d4100000023e764f6310000001d59a79e710000001d8d4801c100000016eae41be100000016c196ffa10000001048803601000000175763b50100000011a5ce3a410000000bf438bf810000000303b86a4100000000910dca0100000027a60f53610000002164fa3041000000215aa6e9310000001b157076710000001b4910d9c100000014ef33d8e100000014c5e6bca10000000e9556d80100000015a43a5701000000103b2bc1410000000ad21d2b8100000001e19cd641000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,0],⟨[0],[]⟩⟩,[(26321,.height 6),(48249,.vote 5 6),(9506,.wait 4 5 4),(15923,.nested 5 6)],0x100000015492045a10000001581f844f1000000121f079fb100000011b8a45d110000000eb82414810000000ee8476d010000000b9ed983810000000b9edcf101000000094be451c100000006f8ebb28100000005cf6bf5610000000252fa74010000000da53dfdc10000000b6bca92810000000c360e74f100000009fc9b09b1000000094bd9e30100000007bf34b88100000007ef58110100000005cf67618100000004a5ed9501000000037c722fc10000000252f6ca810000000252f58381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,1],⟨[],[0]⟩⟩,[(47287,.height 7),(7760,.wait 5 6 5),(44952,.nested 6 7)],0x1000000275137200100000023ce9e6f01000000214129b0010000001d39caed010000001d6ddaf40100000016ce9dd70100000016a4f76b01000000102f60ba01000000173733f601000000118acdff010000000bde68080100000002f0e6800100000000859c1a0100000021755ffa010000001b235a85010000001b576a8c0100000014fafb7c0100000014d15510010000000e9e8c6c0100000015a65fa801000000103cc7be010000000ad32fd40100000001e5ae4c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,2],⟨[],[0]⟩⟩,[(7184,.height 5),(34932,.height 7),(30881,.vote 6 7),(7946,.wait 5 6 5),(19057,.nested 6 7)],0x10000002396686a410000001ee1759e4100000021124f81f10000001bd50e4d3100000019dbbc7141000000167918640100000016e5d8a54100000011bdea6f4100000010ad4a3b810000000e318546410000000aa5237f8100000008def5fe61000000038c5ff20100000012e0cfb9f10000000f69be7e310000000bd3f88e010000000c40b8cf4100000008defa92410000000552956941000000038c639b81000000038c64d981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,3],⟨[],[0]⟩⟩,[(4136,.height 5),(35554,.height 7),(29844,.vote 6 7),(10152,.wait 5 6 5),(20314,.nested 6 7)],0x100000021bf1102010000001d4f86c4010000001e861158610000001aa7d325e100000018b27a93c10000001592fe468100000015edd88dc1000000110840cf410000000fe5a97f010000000da033bc810000000a3825e30100000008841e2f8100000003680a30010000000ebbaf7de10000000b5adfb6810000000bb5b9fdc10000000884275741000000051c1a4481000000036811830100000003680df601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5],⟨[],[0]⟩⟩,[(19392,.height 7),(25396,.vote 5 6),(45283,.vote 6 7),(3712,.wait 5 6 5),(6217,.nested 6 7)],0x10000001387d9afc1000000115d0a6fc1000000119ac645010000000f6ff705010000000f68a90a810000000d7b959fc10000000d82e39a410000000b8e8235010000000aa62ed50100000008b91b6a4100000006cc07ff8100000004c287ea0100000002f1e12a0100000003a1246281000000032d018cc100000002b8deb70100000001d08b5701000000015c68814100000000e845ab8100000000e8536001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,7],⟨[],[0]⟩⟩,[(12965,.height 7),(59821,.vote 1 2),(14426,.vote 6 7),(176,.successor 4),(4797,.both 5 6),(7816,.nested 6 7)],0x10000000b1d17732100000009aa28f42100000009e324910100000008753f2201000000083d80fa61000000074a0cd27100000006e30a6ab100000005c1393ed10000000547471891000000049a8776910000000373eae72100000002e09c9f610000000126a0ce0100000003d62a687100000002e0a73bd100000001b9f573910000000126a94b210000000126a94b21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,11],⟨[],[0]⟩⟩,[(14123,.height 7),(65733,.vote 1 2),(6236,.vote 6 7),(2917,.both 5 6),(8559,.nested 6 7),(2432,.slope 5 6)],0x10000000bc437116100000009ee7c5ef10000000a0e3f0b41000000087a2f1a410000000838db659100000006cf36adf100000007401ab401000000057b1761e1000000056dd4fe510000000472ce4c5100000003bb21e8a1000000031be4c521000000013e5fe8010000000384fd2f01000000025f29d0e1000000013e6218a1000000013e571c21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,15],⟨[],[0]⟩⟩,[(10432,.height 7),(73482,.vote 1 2),(6306,.vote 6 7),(164,.both 5 6),(6019,.nested 6 7),(3598,.slope 5 6)],0x1000000089c3477a1000000064747f7a100000006471bd301000000051ca59301000000051d824a2100000003f2b3c0e100000003f2032e6100000002f34a9f2100000004233b1d81000000036466938100000002d0f771010000000249956fa100000000fc838e01000000008525a00100000000d7f0550100000000d7f3fe81000000000000000,0x814040000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,3,5,11,31,63,31,0,0,0,0] [0,0,1,3,5,15,15,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.all validated1)
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.split [.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,11,31,63,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,43],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,127],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,63,255],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]],.leaf ⟨[0,0,1,3,5,11,31,95],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,31,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]],.leaf ⟨[0,0,1,3,5,11,43],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,11,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,43],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,47,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,11,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,43],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,11,63,127],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩]]],.split [.leaf ⟨[0,0,1,3,5,15,3],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,5,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,15],false⟩ [⟨[0,1,2],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,5,21,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,149],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,151],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,213],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,215],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,21,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,5,23,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,151],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,215],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,23,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,5,31,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,159],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,223],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,31,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,5,47,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,175],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,239],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,47,255],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,5,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[11]⟩,⟨[0,1,2,3,5,7,11],[15]⟩,⟨[0,1,2,3,5,7,11,15],[21]⟩,⟨[0,1,2,3,5,7,11,15,21],[]⟩],.split [.leaf ⟨[0,0,1,3,5,15,5,63,63,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,47],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,63],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,255],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,319],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,383],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,447],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,63,511],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,15,5,63,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,127],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,191],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,63,255],false⟩ [⟨[0,1,2],[]⟩]],.leaf ⟨[0,0,1,3,5,15,5,69],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,85],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,7,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,21],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,23],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,31],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,47],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,63],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,71],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,87],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,7,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.leaf ⟨[0,0,1,3,5,15,11,3],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,5],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,7],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,11],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,15],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,21],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,23],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,31],false⟩ [⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,47],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,63],false⟩ [⟨[0,1,2],[5]⟩,⟨[0,1,2,5],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,75],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,79],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,95],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,111],false⟩ [⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,3,5,15,11,127],false⟩ [⟨[0,1,2],[]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,3,5,11,31,63,31,0,0,0,0] [0,0,1,3,5,15,15,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,63,31],⟨[0,1,2],[]⟩⟩,[(2430,.height 8),(61996,.vote 0 1),(25431,.vote 3 4),(3444,.vote 6 7),(4638,.vote 7 8),(28,.successor 5),(773,.both 6 7),(1259,.nested 7 8)],0x1000000029d3d6c21000000029cd6e2210000000257510821000000021298422100000001cc455421000000021031062100000001caab2c21000000019093d37100000001d49f2101000000018fe65b0100000001576f236100000000eeab1cd100000000b57a7aa1000000008f1c06a1000000004301520100000000a60f3471000000008e6b2d61000000004727cfd1000000002f77d6a1000000002f7b8021000000000000000,0x1000000400000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,43],⟨[0,1,2],[3]⟩⟩,[(18103,.vote 0 1),(35540,.vote 4 5),(6793,.vote 7 8),(6185,.both 6 7),(12034,.nested 7 8),(20009,.late 3 9),(1336,.slope 6 7)],0x10000001196955721000000102fc1fd010000000f5a1f0c210000000f5a1f0c210000000d1da8c1210000000d5bbcce010000000c52d719610000000a236260b10000000d9549dbb10000000b02c0a731000000088a3a9751000000065b444dd100000005590ff1a10000000474e029c100000001c8554a0100000007581f58b100000005a9c0c9310000000415655e5100000001c8655da100000001c85e0aa1000000000000000,0x4000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,43],⟨[0,1,2,3],[5]⟩⟩,[(48215,.vote 0 1),(23621,.vote 4 5),(4457,.vote 7 8),(3258,.both 6 7),(7221,.nested 7 8),(11973,.late 5 9),(1255,.slope 6 7)],0x10000000a824f8d01000000092bc2ae010000000873b8392100000007d535cf01000000089c20e8c100000007459409c100000005f5e10be10000000744884a6100000006725fd48100000004f5e0ac0100000003cab550e1000000032fc691c100000002a7cfea51000000010fe96001000000038cd77a610000000342a3b481000000024e193c01000000010ff3d1c1000000010ff02841000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,43],⟨[0,1,2,3,5],[]⟩⟩,[(2176,.height 6),(3917,.height 8),(83735,.vote 0 1),(3498,.vote 3 4),(1231,.vote 6 7),(3701,.vote 7 8),(1741,.nested 7 8)],0x100000004f5bcb8110000000492739ec100000003df123bc1000000047768670100000003c915f001000000031ac379010000000418f468e1000000035e2e142100000002a367bf6100000001d929c2c100000001758ca9810000000137478001000000007c830001000000026529e8e100000001e8a51421000000016c203f61000000007c86a981000000007c830001000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,47],⟨[0,1,2],[3]⟩⟩,[(29216,.vote 0 1),(29592,.vote 4 5),(6786,.vote 7 8),(5799,.both 6 7),(10455,.nested 7 8),(17416,.late 3 9),(735,.slope 6 7)],0x10000000f52de6aa10000000e1a8b45c10000000d6097d2a10000000d6097d2a10000000b6e513aa10000000bb93bcfa10000000ad2aa32a100000008ec9561510000000b5f17a83100000009b798bd710000000792ee0591000000058b4babf100000004aaeef9e100000003e3b94531000000018e4fc601000000050ca96b7100000003af269691000000018e4f6de1000000018e447161000000000000000,0x80000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,47],⟨[0,1,2,3],[5]⟩⟩,[(52761,.vote 0 1),(17222,.vote 4 5),(5262,.vote 7 8),(4694,.both 6 7),(7511,.nested 7 8),(12550,.late 5 9)],0x10000000b0f60490100000009a851570100000008e7685ac1000000084142650100000009520e4c4100000007eaff5a41000000068dcf5421000000079b308201000000072ac3998100000005a1b97201000000040236a32100000003610b8c4100000002d0d5db310000000120557a0100000003c9c32b8100000002d0e3c10100000001206098410000000120559bc1000000000000000,0x100000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,47],⟨[0,1,2,3,5],[]⟩⟩,[(1242,.height 6),(2235,.height 8),(83441,.vote 0 1),(9530,.vote 3 4),(1056,.vote 6 7),(1503,.vote 7 8),(993,.nested 7 8)],0x100000002ff6406c1000000029be9b7c100000002386f68c100000002969ce801000000023322990100000001cfa84a0100000002578f3e6100000001fb2f2c2100000001909aa061000000010e007bc100000000d529178100000000b1ab66010000000047115c01000000011c29f8c100000000d51e1b010000000047065f810000000047115c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,63],⟨[0,1,2],[3]⟩⟩,[(60081,.vote 0 1),(9962,.vote 6 7),(21385,.vote 7 8),(27,.both 6 7),(42,.nested 7 8),(8503,.late 3 9)],0x1000000097c6bcc6100000008e3ef5c71000000088925f761000000088925f7610000000795e0226100000008067229c10000000795e0226100000006a2a8d65100000007975cc44100000006a416ef4100000005b13b13a100000004bc001a7100000003c9db76e100000001e77595c100000001e4246e010000000004cdc9a10000000001929ae10000000001a893e1000000000000000,0x80000020000000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,63],⟨[0,1,2,3],[5]⟩⟩,[(71155,.vote 0 1),(4213,.vote 6 7),(5358,.vote 7 8),(3655,.both 6 7),(5848,.nested 7 8),(9771,.late 5 9)],0x1000000089c5e7e610000000784d18d6100000006eea01841000000066d449c610000000784d18d61000000066d449c61000000055d6744110000000676fb417100000005f59fc59100000005174607f1000000031eee30b100000002a176df6100000002313c50b100000000e079d20100000002a189b22100000000e0833b6100000000e0833b61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,63],⟨[0,1,2,3,5],[]⟩⟩,[(1740,.height 6),(3132,.height 8),(84733,.vote 0 1),(5509,.vote 3 4),(1153,.vote 6 7),(2342,.vote 7 8),(1392,.nested 7 8)],0x100000004310e260100000003a7e5d801000000031a46f60100000003971a8701000000030bb6ef01000000028053570100000003301f008100000002a4bb688100000002234ca481000000017a577801000000012ab0d80100000000f8e8b4010000000063904801000000012a63f08100000000639048010000000063904801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,95],⟨[0,1,2],[3]⟩⟩,[(62339,.vote 0 1),(32870,.vote 3 4),(2060,.late 3 8),(2508,.late 3 9),(224,.slope 7 8)],0x10000000432dac2a100000003eca369a100000003b029baa1000000032e5c900100000002aac7aaa100000002e5799f0100000002a8fff00100000002264ee80100000002ae572001000000022ba6180100000001a8f51001000000019e46b0010000000136b5040100000000c4098c010000000082b1080100000000c4098c010000000082b10801000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,95],⟨[0,1,2,3],[5]⟩⟩,[(87426,.vote 0 1),(3948,.vote 7 8),(4313,.late 5 8),(4313,.late 5 9)],0x1000000073af055010000000644259f0100000005a97480c1000000054d5ae9010000000644259f01000000054d5ae901000000045690330100000004c8c318410000000456903301000000035fc57d0100000003db2ad80100000002e4602201000000017230110100000000f6cab601000000017230110100000000f6cab601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,95],⟨[0,1,2,3,5],[]⟩⟩,[(1950,.height 7),(1950,.height 8),(86439,.vote 0 1),(7653,.vote 3 4),(2007,.vote 7 8)],0x10000000344d9660100000002d544f2010000000265b07e0100000002d544f2010000000265b07e0100000001f61c0a010000000265b07e0100000001f61c0a01000000018687960100000001be51d001000000014ebd5c0100000000a75eae01000000006f94740100000000a75eae01000000006f947401000000000000000,0x102000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,127],⟨[0,1,2],[5]⟩⟩,[(87296,.vote 0 1),(3710,.vote 7 8),(4497,.late 5 8),(4497,.late 5 9)],0x100000006d191f4010000000789e72d01000000068895270100000005e74a95210000000587432101000000068895270100000005874321010000000485f11b0100000004fd0336410000000485f11b0100000003849f150100000004054818010000000303f612010000000181fb090100000001015206010000000101520601000000000000000,0x802,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,63,127],⟨[0,1,2,5],[]⟩⟩,[(2060,.height 7),(2060,.height 8),(87504,.vote 0 1),(6772,.vote 3 4),(1603,.vote 7 8)],0x100000003d4ee2a0100000003740e5c0100000002fe2e940100000002884ecc0100000002fe2e940100000002884ecc0100000002126f040100000002884ecc0100000002126f0401000000019c8f3c0100000001d77f200100000001619f580100000000b0cfac010000000075dfc8010000000075dfc801000000000000000,0x82000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,191],⟨[0,1,2],[]⟩⟩,[(4041,.height 8),(70792,.vote 0 1),(16808,.vote 3 4),(3648,.vote 6 7),(843,.successor 5),(2355,.both 6 7),(1513,.successor 7)],0x100000003ef2d2ec100000004074b7fc10000000393ae54c1000000035546dae100000002c98b5ee1000000030cebe7e100000002994ebce10000000242c3a751000000027c375cc10000000220b882c100000001fa6abca1000000012165267100000000d90ae0e10000000169a3d1910000000090a740010000000090a89ae1000000000000000,0x480240000801200000,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,255],⟨[0,1,2],[3]⟩⟩,[(36916,.vote 0 1),(37131,.vote 6 7),(3664,.successor 1),(1832,.successor 3),(20457,.late 3 9)],0x1000000138d720b01000000138d7bbf91000000117894780100000011789478010000000f63b6e50100000011789cc9a10000000f63b6e5010000000d4ed952010000001000f4cd010000000db7ad42010000000b6e65b70100000009251e2c0100000006dbd6a10100000006dbd6a10100000004928f1601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,255],⟨[0,1,2,3],[5]⟩⟩,[(57790,.vote 0 1),(24599,.vote 6 7),(2486,.successor 2),(1243,.successor 4),(13881,.late 5 9)],0x10000000d301d04410000000bc5856d010000000bc0317c110000000a599304010000000bc913d3810000000a5f80598100000008f5ecdf810000000a4db9d2a100000008e424df01000000077a91650100000006348dec0100000004a76a710100000004a76a7101000000031a46f601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,31,63,255],⟨[0,1,2,3,5],[]⟩⟩,[(5614,.height 8),(86617,.vote 0 1),(7769,.vote 6 7)],0x10000000504f150010000000504f1500100000004645326010000000504f15001000000046453260100000003c3b4fc01000000046453260100000003c3b4fc01000000032316d201000000028278a80100000001e1da7e0100000001e1da7e0100000001413c5401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,95],⟨[0,1,2],[3]⟩⟩,[(66194,.vote 0 1),(10764,.vote 5 6),(7448,.wait 5 6 5),(15594,.late 3 8)],0x10000000ab0d0ad010000000a9634274100000009c7c197010000000906a7ac01000000081d98960100000009ad25114100000008deb281010000000734898001000000056262360100000004795320010000000390440a0100000006a20fc781000000037c4bbc0100000001d2274a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,3,5,11,31,95],⟨[0,1,2,3],[5]⟩⟩,[(74571,.vote 0 1),(6396,.vote 5 6),(110,.successor 1),(2992,.both 2 3),(857,.successor 4),(4596,.wait 5 6 5),(1714,.successor 6),(8765,.late 5 8)],0x100000005db3bd581000000051a65f4810000000548316c4100000004b85bea0100000004b8532d81000000042887028100000004289064010000000308ee272100000002791da30100000001e9521d01000000035fe4b4410000000193762201000000011fa73b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,95],⟨[0,1,2,3,5],[]⟩⟩,[(5131,.height 7),(79116,.vote 0 1),(9939,.vote 5 6),(792,.successor 4),(2857,.both 5 6),(1374,.successor 6),(792,.slope 2 3)],0x10000000347b5aaa100000003294bf1f100000002d193e3f100000002fad5564100000002955a55410000000279db9ae100000001ca5d3b510000000172a52d51000000011aed0ba100000001e816fac100000000d6fa2e0100000000af7e9aa1000000000000000,0x1018e00,8⟩,
  ⟨⟨[0,0,1,3,5,11,31,127],⟨[0,1,2],[3]⟩⟩,[(61826,.vote 0 1),(33882,.vote 3 4),(46,.vote 5 6),(4246,.late 3 8)],0x100000003cbd51001000000038a90cdc100000003525a6e0100000002d9dc7b810000000260b61401000000029994e8c100000002615e890100000001e7e3e701000000025f652a0100000001e5ea8801000000016c6fe601000000016c6fe60100000000f2f54401000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,3,5,11,31,127],⟨[0,1,2,3],[5]⟩⟩,[(79351,.vote 0 1),(11121,.vote 5 6),(1345,.successor 2),(673,.successor 4),(7510,.late 5 8)],0x10000000630384d81000000056c98f501000000056c96620100000004a8f99c81000000056c82fc0100000004a8e74d0100000003e54b9e0100000003e55b32c10000000321be9501000000025e144001000000028496a60100000001adb9c401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,127],⟨[0,1,2,3,5],[]⟩⟩,[(4382,.height 7),(81593,.vote 0 1),(284,.vote 3 4),(13741,.vote 5 6)],0x1000000036d971601000000036d97160100000002f0385c01000000036d97160100000002f0385c010000000272d9a2010000000272d9a20100000001f57ae80100000001781c2e0100000001781c2e0100000000fabd7401000000000000000,0x808080,7⟩,
  ⟨⟨[0,0,1,3,5,11,43],⟨[0,1,2],[]⟩⟩,[(5098,.height 6),(51307,.vote 0 1),(22277,.vote 3 4),(20602,.vote 4 5),(667,.both 4 5),(49,.slope 2 3)],0x1000000046ce22aa10000000471175d7100000003df3c518100000003502edda100000002bb8639a1000000028a23b9f1000000020cc4fff100000001923439e1000000018a229df10000000175a703c10000000123b5bc01000000003d7499f10000000028f8a3e1000000000000000,0x1a600d30000,6⟩,
  ⟨⟨[0,0,1,3,5,11,47,3],⟨[0,1,2],[]⟩⟩,[(31039,.height 7),(16380,.vote 4 5),(21963,.vote 6 7),(422,.successor 3),(11484,.both 4 5),(18712,.nested 6 7)],0x10000001b395ecc8100000017c14f97410000001747930a410000001877fe5a810000001486320d8100000010a0f25fc10000000f0362cac10000000c4200b881000000160c6df52100000010de25b0e10000000abd19880100000006e377e36100000002c15b4a010000000ed343ff810000000c4225e2410000000d729132810000000ae1728a8100000006bf50ecc1000000055e9c7f810000000dc85c172100000009fac177e1000000053a62f40100000002c16b0581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,47,5],⟨[0,1,2],[]⟩⟩,[(18858,.height 7),(27486,.vote 4 5),(34798,.vote 6 7),(170,.successor 1),(341,.successor 3),(6952,.both 4 5),(11395,.nested 6 7)],0x10000000fda8622410000000fc52313410000000e1a38ea010000000e2f608f010000000c6f1ade410000000ac419edc10000000919211e81000000076e1221c10000000cbe7beba10000000a3c2d2c6100000006851b4281000000042b96b5c100000001ab094a010000000843794641000000076e13c20100000006987a5b4100000004ed796ac1000000041805408100000003427ae8c1000000061095f361000000032f08ae8100000001ab08e101000000000000000,0x40100000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,3,5,11,47,7],⟨[0,1,2],[]⟩⟩,[(16076,.height 7),(26808,.vote 4 5),(34951,.vote 6 7),(2352,.successor 3),(6572,.both 4 5),(4220,.successor 5),(9021,.nested 6 7)],0x10000000e5e9932410000000c222e32810000000c9db657c10000000ccac33f810000000b09e76941000000086eaa1b0100000007e2913cc1000000064ed056c100000009a36e24c100000007e28b4a4100000004bb247d8100000003f13a95e10000000193b0ba01000000064ef36fc10000000584fcde4100000003277f0ec1000000025d9685c100000003f15179410000000193c309810000000193b15781000000000000000,0x401000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,11],⟨[0,1,2],[]⟩⟩,[(22857,.height 7),(46566,.vote 4 5),(13139,.vote 6 7),(111,.both 4 5),(17328,.nested 6 7)],0x1000000140ccc76610000001409db3a91000000117f168c910000001372b8dd210000001068d6ae210000000eed8062310000000c62bbb4310000000a54234b610000000a716b73f100000007649809210000000750239401000000014a022ec1000000013c5f36010000000e813c05210000000c15897121000000073d3544610000000753abf09100000004e50820c100000004d76528010000000006d17c61000000000000000,0x82000,4⟩,
  ⟨⟨[0,0,1,3,5,11,47,15],⟨[0,1,2],[]⟩⟩,[(10244,.height 7),(56456,.vote 0 1),(2965,.vote 4 5),(18357,.vote 6 7),(4448,.both 4 5),(2061,.successor 5),(5469,.nested 6 7)],0x100000007f7fa0d810000000782126b8100000006dc3f3f8100000008b1a9c901000000076c2ec5c1000000052532d781000000047f5fab810000000444fc3e41000000068f0e61a1000000055626b4610000000333b2878100000002ab10678100000001113a4a0100000003bc6f4cc10000000199ea854100000002ab14fb6100000001113df3810000000111393c01000000000000000,0x200000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,21],⟨[0,1,2],[]⟩⟩,[(2852,.height 6),(2852,.height 7),(48862,.vote 0 1),(18876,.vote 3 4),(17422,.vote 4 5),(9137,.vote 6 7)],0x100000005bcbc180100000005bcbc180100000005198ac001000000047659680100000003d328100100000003d3281001000000032ff6b801000000028cc5600100000002de5e0c01000000023b2cb40100000001e994080100000000f4ca040100000000a33158010000000197fb5c01000000014662b00100000000f4ca040100000000a3315801000000000000000,0x40080000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,23],⟨[0,1,2],[]⟩⟩,[(3054,.height 6),(3054,.height 7),(49452,.vote 0 1),(17664,.vote 3 4),(17358,.vote 4 5),(9419,.vote 6 7)],0x10000000624c2f4010000000624c2f401000000057602a00100000004c7424c01000000041881f801000000041881f8010000000369c1a40100000002bb0150010000000312617a010000000263a12601000000020c40fc010000000106207e0100000000aec05401000000015d80a8010000000106207e0100000000aec05401000000000000000,0x204000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,31],⟨[0,1,2],[]⟩⟩,[(2970,.height 6),(2970,.height 7),(63207,.vote 0 1),(9556,.vote 3 4),(11687,.vote 4 5),(9609,.vote 6 7)],0x100000005f980bc0100000005f980bc01000000054f8ee00100000004a59d040100000003fbab280100000003fbab28010000000351b94c0100000002a7c7700100000002fcc05e010000000252ce820100000001fdd5940100000000feeaca0100000000a9f1dc0100000000feeaca0100000000a9f1dc01000000000000000,0x1000010000,6⟩,
  ⟨⟨[0,0,1,3,5,11,47,43],⟨[0,1,2],[]⟩⟩,[(6906,.height 6),(6906,.height 7),(29669,.vote 3 4),(42234,.vote 4 5),(7851,.vote 6 7),(6433,.both 4 5)],0x10000000cc58c0ce10000000cee2148510000000b5570188100000009af37d4e100000008240db8e1000000067050efd1000000059d3386d100000004d79d31a100000009ed7f153100000007b7cf5a0100000004a17e540100000003dbe61401000000018b2a1c01000000054c00c13100000003dbe61401000000018b2a1c01000000018b278da1000000000000000,0x62c53000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,47],⟨[0,1,2],[]⟩⟩,[(6006,.height 6),(6006,.height 7),(5486,.vote 0 1),(29275,.vote 3 4),(40468,.vote 4 5),(7164,.vote 6 7),(5595,.both 4 5)],0x10000000b1b705fa10000000b3ebc3e7100000009db4dc581000000086c1b57a1000000071470d3a100000005997708f100000004e1df85f100000004360bf7e100000008a25265e100000006b658d5d10000000406ff8c01000000035b2e8bd10000000157aa8401000000035b2e8bd10000000157aa84010000000157adebe1000000000000000,0x31314c000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,63],⟨[0,1,2],[]⟩⟩,[(3924,.height 6),(3924,.height 7),(32936,.vote 0 1),(22747,.vote 3 4),(32586,.vote 4 5),(3883,.vote 6 7)],0x100000007e4cc380100000007e4cc3801000000070443c0010000000623bb4801000000054332d001000000054332d0010000000462aa5801000000038221e00100000003f2661c010000000311dda40100000002a19968010000000150ccb40100000000e088780100000000e0887801000000000000000,0x344000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,111],⟨[0,1,2],[]⟩⟩,[(14933,.height 7),(26264,.vote 3 4),(58749,.vote 4 5),(54,.both 4 5)],0x10000000f02b86e410000000f030fa3e10000000d57b603010000000bac3f50410000000a0102c14100000009fd5a63e10000000853a956e100000006aa155bc100000006b6ab8f81000000050a0090610000000501b5ad01000000035d1b6d810000000356791e0100000000035127c1000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47,127],⟨[0,1,2],[]⟩⟩,[(19017,.height 7),(20108,.vote 3 4),(60876,.vote 4 5)],0x10000001320ba03010000001320ba03010000001100a558010000000ee090ad010000000cc07c02010000000cc07c02010000000aa0675701000000088052ac010000000aa0675701000000088052ac0100000006603e010100000006603e01010000000440295601000000000000000,0x4200000,5⟩,
  ⟨⟨[0,0,1,3,5,11,63,3],⟨[0,1,2],[]⟩⟩,[(19758,.height 7),(59603,.vote 4 5),(2381,.vote 6 7),(18258,.nested 6 7)],0x1000000135cefd4810000001152923e8100000010a510850100000010a51085010000000ded3135810000000ce8026a810000000b3551e601000000087d7296810000000b3551e601000000087d72968100000005c59347010000000055d4a80100000011dab2e0810000000f4dbde5010000000f4dbde5010000000cc0c8e9810000000a33d3ee0100000007a6def2810000000a33d3ee0100000007a6def2810000000519e9f701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,63,5],⟨[0,1,2],[]⟩⟩,[(16485,.height 7),(36630,.vote 4 5),(39559,.vote 6 7),(7327,.nested 6 7)],0x10000000fe611418100000010605993c10000000e544db1810000000deb7d6b010000000c4841cf410000000c4841cf410000000a3c35ed0100000008302a0ac100000009d365a68100000008302a0ac100000006241e2881000000020c066401000000072a3cd1c10000000624342181000000051e2b7141000000051e2b7141000000041822c10100000003121a10c100000003121a10c1000000020c116081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,63,7],⟨[0,1,2],[]⟩⟩,[(12166,.height 7),(28918,.vote 0 1),(22244,.vote 4 5),(31266,.vote 6 7),(5407,.nested 6 7)],0x10000000bbbbc4c810000000b7b4771c10000000a933a89810000000a45e1830100000009107b944100000008c3228dc1000000078dbc9f01000000060afda9c10000000740639881000000060afda9c100000004883eb4810000000182c0ca01000000048837618100000003c6d8d14100000003057a410100000002441bb0c100000002441bb0c10000000182bd2081000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,3,5,11,63,11],⟨[0,1,2],[]⟩⟩,[(16217,.height 7),(16188,.vote 0 1),(27916,.vote 4 5),(32472,.vote 6 7),(7207,.nested 6 7)],0x10000000f1a753b810000000f1a753b810000000d4a7c60810000000e18ae05810000000c1528c1410000000b7a83858100000009aa8aaa81000000080e1e38c10000000a11a37d01000000080e1e38c1000000060a98f48100000002038e6c01000000060a7455810000000508b6474100000003053a2ac10000000406f8390100000003053a2ac100000002037c1c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,63,15],⟨[0,1,2],[]⟩⟩,[(9867,.height 7),(61510,.vote 0 1),(8502,.vote 4 5),(15735,.vote 6 7),(4385,.nested 6 7)],0x100000009307d8c8100000008dc4ef36100000008040cb5010000000854ebd5010000000759fcf0c100000006fbe56a8100000005e199598100000004e6aa754100000005e199598100000004e6aa754100000003ad0137810000000139aebc010000000310195ec100000001d6759f4100000001d6759f410000000139a3bf81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,63,21],⟨[0,1,2],[]⟩⟩,[(2652,.height 7),(42446,.vote 0 1),(26205,.vote 3 4),(19940,.vote 4 5),(8318,.vote 6 7),(439,.nested 6 7)],0x100000002e70b1dc100000002e70b1dc1000000029b2b49c1000000024f4b75c100000002036ba1c10000000209b34c4100000001baafa301000000016babf9c100000001b14423410000000165644f41000000011ca85081000000007ea0fe01000000004e7fd341000000003ecca901000000002f197ec1000000001f665481000000000000000,0x8002027e0000000020000000200000,11⟩,
  ⟨⟨[0,0,1,3,5,11,63,23],⟨[0,1,2],[]⟩⟩,[(2714,.height 7),(42615,.vote 0 1),(26203,.vote 3 4),(20119,.vote 4 5),(7751,.vote 6 7),(599,.nested 6 7)],0x100000002f30f49c100000002f30f49c100000002a5695bc10000000257c36dc1000000020a1d7fc1000000020a1d7fc100000001c0c05f01000000016ed1a3c100000001b3e5f7410000000166400941000000011ce2e88100000000790572010000000055b0090100000000404406c1000000002ad80481000000000000000,0x400404000000010000000100000,8⟩,
  ⟨⟨[0,0,1,3,5,11,63,31],⟨[0,1,2],[3]⟩⟩,[(35665,.vote 0 1),(24168,.vote 4 5),(19091,.vote 6 7),(6485,.nested 6 7),(14591,.late 3 8)],0x10000000d96c2be810000000bd631dd410000000bf54f11810000000c23b175410000000a823dc841000000097392f3e100000008b267b781000000073f566e4100000008840553c100000006e291a6c1000000056f805d8100000001cfd43c0100000002b7c3d84100000001cfd7e581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,63,31],⟨[0,1,2,3],[5]⟩⟩,[(51027,.vote 0 1),(19914,.vote 4 5),(12687,.vote 6 7),(5037,.nested 6 7),(11334,.late 5 8)],0x10000000a8e401f810000000949fb6d8100000008bfca7f010000000829bdc1410000000805b6bb8100000006c172098100000005a1345d4100000005ef330f8100000005592651c10000000438e8a5810000000168513601000000021c6956410000000168463981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,63,31],⟨[0,1,2,3,5],[]⟩⟩,[(5901,.height 7),(81698,.vote 0 1),(792,.vote 3 4),(8986,.vote 6 7),(2623,.nested 6 7)],0x1000000043da431c10000000420ba7601000000037b06b8e1000000042d3c5d81000000038468268100000002ee56cac10000000371a54b4100000002c8d114410000000232bfb88100000000bb91940100000001196ad8c100000000bb9c9081000000000000000,0x4,6⟩,
  ⟨⟨[0,0,1,3,5,11,63,43],⟨[0,1,2],[]⟩⟩,[(4269,.height 6),(4269,.height 7),(84723,.vote 0 1),(266,.vote 3 4),(1193,.vote 4 5),(5281,.vote 6 7)],0x100000006e4ec118100000006d2eef74100000005e3631d0100000005fde8aa0100000004f891968100000005b9a5140100000004c55ee60100000003d118b80100000004c55ee60100000003d118b80100000002dcd28a0100000000f4462e0100000001e88c5c01000000016e69450100000000f4462e01000000000000000,0x80002,6⟩,
  ⟨⟨[0,0,1,3,5,11,63,47],⟨[0,1,2],[]⟩⟩,[(3833,.height 6),(3833,.height 7),(80829,.vote 0 1),(3109,.vote 3 4),(3452,.vote 4 5),(4942,.vote 6 7)],0x100000006bfe6878100000006cec71f8100000005dfaaf70100000005e97b2c0100000004dcc61c010000000523f4c4010000000448a14e01000000036d4dd8010000000448a14e01000000036d4dd8010000000291fa620100000000db5376010000000148fd310100000000db537601000000000000000,0x400002,6⟩,
  ⟨⟨[0,0,1,3,5,11,63,63],⟨[0,1,2],[3]⟩⟩,[(42681,.vote 0 1),(21450,.vote 4 5),(12017,.vote 6 7),(7339,.nested 6 7),(16513,.late 3 8)],0x10000000f2c84a5410000000d30dd66810000000d5413d2410000000d5413d2410000000b7ba2ff410000000a7dcf5fe100000009a3322c4100000007cac1594100000009a3322c4100000007cac159410000000626cea281000000020cf0c401000000020ced1a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,63,63],⟨[0,1,2,3],[5]⟩⟩,[(55886,.vote 0 1),(19763,.vote 4 5),(4970,.vote 6 7),(5964,.nested 6 7),(13418,.late 5 8)],0x10000000c546c6f010000000ad48811010000000a064773410000000954a3b3010000000954a3b30100000007d4bf55010000000654daf70100000007067eb7410000000654daf70100000004ff9f020100000001aa85740100000001aa941a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,11,63,63],⟨[0,1,2,3,5],[]⟩⟩,[(3171,.height 6),(3171,.height 7),(85356,.vote 0 1),(3453,.vote 3 4),(4849,.vote 6 7)],0x100000004a377b3010000000440ad2c01000000038b3afa010000000440ad2c01000000038b3afa0100000002d5c8c801000000038b3afa0100000002d5c8c801000000022056960100000000b572320100000000b5723201000000000000000,0x4,5⟩,
  ⟨⟨[0,0,1,3,5,11,63,127],⟨[0,1,2],[3]⟩⟩,[(39955,.vote 0 1),(33680,.vote 4 5),(3722,.successor 1),(1861,.successor 3),(20782,.late 3 8)],0x1000000115529160100000011552d90810000000f37d38b010000000f37d38b010000000d1a7e00010000000d1a81d6c10000000afd28750100000008dfd2ea010000000b9ce39201000000094a4fa80100000006f7bbbe0100000004a527d401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,63,127],⟨[0,1,2,3],[5]⟩⟩,[(48263,.vote 0 1),(33095,.vote 4 5),(2207,.successor 2),(16435,.late 5 8)],0x10000000df43ea1010000000c3d9b5e810000000c1dfa9be10000000a86f81c010000000b05413601000000092f0bad010000000758d6240100000008718f89e100000006da8d0a010000000582a09b0100000003ac6b1201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,3,5,11,63,127],⟨[0,1,2,3,5],[]⟩⟩,[(5969,.height 7),(91532,.vote 0 1),(2499,.vote 3 4)],0x1000000044824cb010000000400a592010000000355df4f010000000400a592010000000355df4f0100000002ab190c010000000355df4f0100000002ab190c01000000020052c90100000001558c8601000000000000000,0x4,6⟩,
  ⟨⟨[0,0,1,3,5,15,3],⟨[0,1,2],[]⟩⟩,[(6393,.height 6),(65004,.vote 0 1),(1351,.vote 3 4),(25714,.vote 5 6),(21,.successor 3),(577,.both 4 5),(940,.nested 5 6)],0x100000004790ebac1000000046e0b145100000003bd3fbb8100000003b86b43e100000002fdd1628100000003e0458dd1000000034132e5d100000002937d3da1000000017ee8b141000000013805ee0100000000ad8b8f21000000008dbf86e10000000077325e7100000000589b741100000000352412d100000000237161a100000000237161a1000000000000000,0x3801181e01381e0338702,9⟩,
  ⟨⟨[0,0,1,3,5,15,5,3],⟨[0,1,2],[]⟩⟩,[(9410,.height 7),(16591,.vote 4 5),(32262,.vote 5 6),(32288,.vote 6 7),(67,.successor 3),(1823,.both 4 5),(2970,.nested 5 6),(4589,.both 6 7)],0x10000000935ee36610000000915205171000000083fde3311000000082abc9621000000073c57650100000006b53a82f100000005c8d6277100000004c54f7d0100000003f9cc9c3100000002be426f610000000431f01b01000000034cc7a3910000000314cd86d100000002f3760fc1000000023f0a02d100000001fce38ca100000001fcecb461000000012728e921000000037221a8c1000000030fa61a0100000002fa847d11000000029fb3c08100000001bfc6f781000000014fd4c1a10000000117e65561000000006ff09d210000000187dbf411000000014fe1e92100000000a7ed6eb1000000006ff38761000000006ffada61000000000000000,0x1e0e787800008004000004000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,5],⟨[0,1,2],[]⟩⟩,[(11066,.height 7),(4600,.vote 4 5),(38420,.vote 5 6),(35592,.vote 6 7),(73,.both 1 2),(78,.successor 3),(2123,.both 4 5),(3459,.nested 5 6),(4590,.nested 6 7)],0x10000000a8c3597010000000ac875cfd10000000987a3cb510000000956500051000000086250225100000008562c6c91000000071a7d223100000005ded37e6100000004e461431100000003677f0701000000043aa1b49100000003f96241c100000003b831614100000002f9c6aab100000002b889e5310000000272310071000000027235945100000001728f4801000000041321a0910000000390b49f91000000030e5337a1000000028bef4c91000000020987a631000000018725a6610000000145fb0f11000000008260770100000002099fc49100000001c862ff11000000018731d2a10000000104cde79100000000c3967cb1000000008264b86100000000826861e1000000000000000,0x1ebdb1081020040000000280000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,7],⟨[0,1,2],[]⟩⟩,[(8248,.height 7),(17719,.vote 4 5),(34807,.vote 5 6),(33889,.vote 6 7),(38,.successor 3),(1029,.both 4 5),(1677,.nested 5 6),(2592,.both 6 7)],0x10000000870245221000000086881b7b1000000079c232af1000000078540678100000006b595d5610000000669557611000000058fe3915100000004a95ba1a10000000399f5ee6100000002dc568e010000000383b6e96100000002aa4b7791000000028a9ee12100000002a673e99100000001eca307d100000001ccfbd74100000001ccf48441000000014e8a440100000001bab4f8f1000000017b6cc56100000000fcffa35100000000bdbcd5a1000000009e14efa1000000003f42060100000000dd4de3f100000000bda6b361000000005eda9451000000003f38c9a1000000003f352021000000000000000,0x3c1e3c0f00000080002000000020000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,11],⟨[0,1,2],[]⟩⟩,[(4986,.height 7),(55149,.vote 0 1),(21324,.vote 5 6),(14883,.vote 6 7),(719,.both 4 5),(1150,.nested 5 6),(1790,.both 6 7)],0x1000000048377c8310000000496fe08f10000000404ec00b100000003f3b673c100000003704fbaa100000003c6833551000000034071717100000002bfa65921000000022d74836100000001a8f57a41000000028bf6af810000000205e2dbd1000000018515b3b100000001f1644ef1000000018165a7710000000116adab810000000116bc518100000000be67a0c10000000100f32bd100000000dcc0431100000000846f76e1000000006e64b561000000002c2638c1000000006e60b531000000002c230561000000002c2a5861000000000000000,0xf3ac301e4383800000000f74301c00018000300000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,15],⟨[0,1,2],[]⟩⟩,[(4415,.height 7),(56445,.vote 0 1),(21871,.vote 5 6),(15075,.vote 6 7),(431,.both 4 5),(690,.nested 5 6),(1074,.both 6 7)],0x100000003f9ddb8a1000000040e1dc1f10000000387b3b7a10000000377807d01000000030473dd210000000389be2c11000000031090e3f1000000029a8dcba100000001f14b68e100000001a1dedbc1000000022a10a14100000001b0e54191000000013ae411b100000001cd657d31000000016176dfb100000000f8b2720100000000f8a3cc0100000000c3b0c34100000000847247d1000000004f7b81e10000000042349001000000001a7d5541000000004238f2b1000000001a80d761000000001a798461000000000000000,0x79d30e01e4380f02088000000001e72c8701e000000f000000001c000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,21,3],⟨[0,1,2],[]⟩⟩,[(11638,.height 8),(3902,.vote 4 5),(31674,.vote 5 6),(14667,.vote 6 7),(20147,.vote 7 8),(538,.successor 4),(2790,.nested 5 6),(5848,.both 6 7),(8797,.both 7 8)],0x10000000c649fb1b10000000c8a16b6210000000b383085710000000b0014eca100000009d04334110000000ac4d96601000000095ab99e8100000007cb9a75e10000000574de890100000004ad5c24a100000006863d0db1000000061b2c7e71000000055f7882a1000000056d6d2b4100000004efdcd31100000003e5c958b1000000031e349ce10000000256ac406100000005f644c4a100000004efeb863100000003e5d598a100000001f2eb86a1000000033bc17621000000029931d53100000001f2e5852100000000c78f9721000000081b09f28100000007526291d1000000071a46f901000000064e3d0c0100000005d8b3767100000004ad5c196100000002ba67f8110000000256ad5f410000000381f8ea110000000308c9bd4100000002992e0db100000001f2e25ee1000000012b4da31100000000c78d1221000000031e45b7010000000256b4e30100000000c7933b01000000012b55a38100000000c78e6d01000000000000000,0xfd08101e718f1c4e0320000000800100000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,5],⟨[0,1,2],[]⟩⟩,[(18257,.height 8),(25635,.vote 5 6),(10473,.vote 6 7),(18294,.vote 7 8),(364,.successor 4),(4724,.nested 5 6),(9900,.both 6 7),(12353,.nested 7 8)],0x1000000124c5e5d4100000013cbcf6001000000112818b5810000000ff557e6810000000e84620b010000001279dfe6810000000fd62bcc410000000d3277b201000000093cf4b60100000007eb0f7d810000000b37e802010000000a56981381000000085bca7fc1000000093d166701000000085bc50181000000069948aa4100000005476a670100000003f58a4f010000000a10043481000000085ba1d98100000006992b5e41000000034c8c876100000005477d72010000000466341b01000000034ca53f810000000151d460010000000c89bf50010000000a8ef2d5810000000894265b010000000be0ba068100000009e5f01c4100000007eb263201000000049e8d660100000003f5925d810000000699720c0100000005b830c38100000004664d5fc100000005478aa101000000046647e181000000034cb5ba4100000001fad777010000000151e18f01000000069933ca8100000005475aa7c100000003f58185010000000151cf3f8100000002a3c60c0100000001fad489010000000151e30601000000000000000,0x38065840000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,7],⟨[0,1,2],[]⟩⟩,[(4238,.height 6),(7451,.height 8),(7755,.vote 4 5),(36944,.vote 5 6),(18266,.vote 6 7),(16487,.vote 7 8),(222,.successor 4),(2601,.nested 5 6),(1503,.both 6 7),(4533,.both 7 8)],0x10000000c2b41cb410000000c1a44a3410000000aeb5d37c10000000aff818a8100000009d6baa8810000000a19673ea100000008b867a281000000074457864100000005164dc311000000045c374dc1000000063bb6c92100000005b156d9a100000005164f0331000000052e28e5a1000000049a40b61100000003a2352f5100000002e8321691000000022e20d0c1000000059e1196f1000000049a19bf1100000003a212c07100000001d108b1a10000000313177da1000000026c1ecdf100000001d116f78100000000ba08a4210000000749320321000000068a51b9a1000000057340bff1000000045c34f5c1000000028b2f84a1000000022e1d6161000000034539aec100000002e834d101000000026c29248100000001d11f950100000001171c7c4100000000ba0f888100000002e80a6231000000022e065c4100000000b9fe506100000001170e994100000000ba09bb81000000000000000,0x7e00003ce671e393180c800000000000008000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,21,11],⟨[0,1,2],[]⟩⟩,[(8681,.height 8),(8751,.vote 4 5),(36352,.vote 5 6),(20073,.vote 6 7),(13287,.vote 7 8),(1996,.nested 5 6),(4183,.both 6 7),(6678,.both 7 8)],0x10000000a0a95cd7100000009e228a7f1000000090248fc510000000946a702710000000857511e41000000085addd1c1000000073496da81000000061c5adb2100000003fdede21100000003b3b6fce100000004c7378d61000000044687376100000003fe02c0e10000000415fc17f100000003954bc1f10000000302c187410000000251bb78f100000001d9d6f8a1000000044bbb45a10000000383ad08f100000002c9a9c4210000000164ca32e1000000025829f6d100000001d779a0d10000000164d442b1000000008eb2c1c10000000635cfd8d1000000058dd3558100000003e18fd421000000020a7c3bf100000002079eb7a10000000251e63591000000019e02a2e100000000ecfc949100000000bc71752100000001ac3b74c1000000008ebbcd61000000008ec3da01000000000000000,0x30001f0003c6470e110a0600000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,15],⟨[0,1,2],[]⟩⟩,[(8771,.height 8),(8536,.vote 4 5),(36527,.vote 5 6),(20022,.vote 6 7),(13665,.vote 7 8),(1937,.nested 5 6),(4061,.both 6 7),(6482,.both 7 8)],0x10000000a279ff7d10000000a054b52f100000009226d873100000009523148d1000000087b46edc1000000087eb9ca410000000757388ac1000000063d58bfe10000000424f306b100000003d31357a100000004ed1f5bc100000004665c750100000004161f60c1000000043744233100000003b0813c71000000031d5e3df1000000027190605100000001f35976e1000000045806d541000000038bf521f100000002cd84e3410000000173117a710000000272df3d5100000001ec1c56910000000172fae471000000009e3d2f41000000056415018100000003c46402e100000001fb1ce15100000001f85bc9e10000000240543cf10000000191c547d100000000e5f76a3100000000b6df1861000000019fc6b9c1000000008a9d9921000000008a8b8781000000000000000,0x1600f8001e3238718840600000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,21],⟨[0,1,2],[]⟩⟩,[(8813,.height 8),(5755,.vote 3 4),(14017,.vote 4 5),(31607,.vote 5 6),(16789,.vote 6 7),(9929,.vote 7 8),(2317,.nested 5 6),(4857,.both 6 7),(5917,.nested 7 8)],0x10000000b4ca5e0410000000bb2d2e9510000000a8ca78ff100000009887c2b3100000008a7210d41000000091033176100000007c4bc8241000000067945ed2100000003b5ec4fb100000003e258c2e1000000066b188d7100000005a70d2cb1000000041ef66b3100000004880b482100000004198bd9f1000000033c965681000000022dcab91100000001f125222100000004efc639c10000000419b212a1000000033cb63071000000019e58ce410000000296e27c81000000022864f6c1000000019e4b43e100000000a5b5e00100000005d3a5b76100000004db0a124100000003e26e6d2100000001f13722e10000000296e5fea100000002286a39f1000000019e4fa68100000000a5b96221000000033cc02ee10000000297013ad100000001f14246c100000000a5c45ea1000000014b73130100000000f8964e4100000000a5b98981000000000000000,0x303c0003ca3b88a901c000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,21,23],⟨[0,1,2],[]⟩⟩,[(7025,.height 8),(22901,.vote 3 4),(19303,.vote 4 5),(21248,.vote 5 6),(11577,.vote 6 7),(7655,.vote 7 8),(1696,.nested 5 6),(3554,.both 6 7),(5041,.both 7 8)],0x100000008f2fb3241000000094165f8c10000000864cea421000000076101ec4100000006ab9ffae100000006cfc5dfc100000005ebb5518100000004f27151a1000000030d31ad2100000002ffe951e1000000051c79b341000000047c83fe41000000033c98944100000003775eb0810000000321c142f1000000027ffe5ea100000001cd51b3e10000000186b0022100000003bbb8bf010000000314464031000000026f32e821000000013ffc7d1100000002134d61a100000001a87c827100000001400aca010000000086b9f1a1000000038d70923100000002d7898b21000000016bbb7d0100000001943fc651000000012f2d829100000000793c1ee100000001e51e2621000000016bd52e810000000079433f4100000000b5f6080100000000794eb001000000000000000,0x470059a5d8a35220e00004e0c9b110002381aa3b2430c48300000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,31],⟨[0,1,2],[]⟩⟩,[(7248,.height 8),(10542,.vote 4 5),(36000,.vote 5 6),(22622,.vote 6 7),(16013,.vote 7 8),(1248,.nested 5 6),(2615,.both 6 7),(3710,.both 7 8)],0x100000008d99cefa100000008dfb16331000000081e8b9ae100000007fc3217d1000000073b410b81000000074e0db7410000000662f5f381000000057fab642100000003df2021910000000399e173e100000004bce64ea1000000042b0b70a100000003a8cafb610000000419045bb10000000387297db10000000300464c81000000027cce0a31000000020d5b13a100000003d4504a610000000315d97bb1000000025f2fe16100000001801593a1000000029c0cb591000000020a31d7910000000180242df100000000da0c94c10000000217791121000000010bbbb5a100000000df26d8a1000000005941ea21000000010bb352c1000000005937e1610000000059439001000000000000000,0x7a70003b2a4ef1a4a900839800180000300000002000000400000008000000000010000000000000000000008000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,47],⟨[0,1,2],[]⟩⟩,[(6557,.height 8),(8303,.vote 4 5),(39537,.vote 5 6),(24808,.vote 6 7),(15963,.vote 7 8),(304,.wait 4 5 4),(1582,.both 6 7),(2947,.both 7 8)],0x100000008292931910000000828f709d1000000077316b981000000076acc676100000006b357fdc100000006b35d5b6100000005f39d48310000000533dd3501000000045260dea100000003b45d0ea10000000395498f410000000336b3b14100000002d81dd341000000030625671100000002a78f89110000000248f9ab1100000002b51c0b01000000021712dd61000000033bf0391100000002acc3cdb1000000021d976251000000018b2b9a0100000001e7d25b7100000001893c7d71000000012aa69f7100000000daf5c6e1000000015404a69100000001237bba010000000091b599d10000000061274fa100000000612d1ac1000000000000000,0x1dafe3641009a4934fa8249e440360030000c00000e000000bc0000000c0000000000100000000000000000000000005e000000000000000000000000000000,13⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,21,63],⟨[0,1,2],[]⟩⟩,[(2242,.height 7),(3308,.height 8),(15688,.vote 3 4),(14702,.vote 4 5),(31236,.vote 5 6),(19057,.vote 6 7),(12646,.vote 7 8),(1121,.both 6 7)],0x10000000769b9d5f1000000077327b53100000006d202d361000000062c2701f1000000058fb90fc100000005946fff6100000004f0efa5c1000000044d6f4c21000000037e13287100000003066e98e1000000041692cdd10000000397dbd6d1000000029a6de8d100000002db5b71a1000000027cb6eda1000000021e1269a1000000023bc964d100000001bf6de5a100000002ca37ffb100000002492590e100000001c81322110000000142ae150100000001d9369401000000017a921001000000011bed8c0100000000bd49080100000000ce9380e10000000044dbd5a10000000044dbd5a1000000000000000,0x7d01e9ca1dd10940037001802000e8400000e9344a001400000060000000000c00000000000000380000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,69],⟨[0,1,2],[]⟩⟩,[(16631,.height 7),(23283,.height 8),(40130,.vote 5 6),(13304,.nested 5 6),(6652,.successor 6)],0x100000021f379e751000000243e44d1010000001efa27a1010000001cbf37f6010000001966be26010000001e33e2cb010000001966b944010000001471e99781000000101bbeb6010000000c641c8c010000001b426a9c010000001966a0da010000001471e99781000000164d99b7010000001471cff50100000010ba43c4010000000c641c8c01000000094b1569010000001471de9b0100000010ba43c4010000000d02a8ed010000000593733f010000000ede5cb6010000000c6401b101000000094b03198100000003b7a22a010000001295f78d01000000101b9ef9010000000c640693010000000ede5cb6010000000c6401b101000000094b0319810000000593733f0100000003b7a22a01000000076f27080100000005935d460100000003b7938401000000000000000,0x6008800000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,71],⟨[0,1,2],[]⟩⟩,[(16618,.height 7),(23266,.height 8),(40173,.vote 5 6),(13295,.nested 5 6),(6647,.successor 6)],0x100000021ecef8181000000243751f2610000001ef43394c10000001cb9a9d7810000001961d6a7c10000001e2e1bc2310000001961da5141000000146df998a1000000101891b9010000000c61ab8c010000001ef44b62810000001961e8f741000000146e04952100000019620028c1000000146e17cf0100000010b72741c10000000c61b7c10100000009494ba581000000146e01d60100000010b7189bc10000000d002f618100000005925ced010000001018bc72810000000c61cbe541000000094959612100000003b6f2620100000010189d51c10000000c61b242c10000000c61b5ec4100000009494711a10000000592559a0100000003b6e3bc0100000005926614c100000003b6eeb881000000000000000,0xc011000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,79],⟨[0,1,2],[]⟩⟩,[(16286,.height 7),(22800,.height 8),(41370,.vote 5 6),(13029,.nested 5 6),(6514,.successor 6)],0x1000000213f1d9f21000000237dc2e5210000001e5599c6410000001c267b9e8100000018dfc7fa410000001d93759c1100000018dfc932c100000014054872e10000000fc61fc4010000000c223dc1010000001ef11e1761000000197b4594a100000014056d11e10000001a35a995810000001562e5b71100000010618988410000000c224ed8010000000919bb2201000000140543df01000000106164e9410000000cbd85f3810000000575c8080100000010618c47610000000cbda5fea10000000919bfb5e100000003a3e474010000000c225456410000000919bfb5e10000000575d6ae0100000003a3e4740100000003a3e81d81000000000000000,0x60088000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,85],⟨[0,1,2],[]⟩⟩,[(16572,.height 7),(23225,.height 8),(40245,.vote 5 6),(13305,.nested 5 6),(6652,.successor 6)],0x100000021db4ae7810000002426dcb0a10000001ee58509410000001ca9fe9c810000001954df90410000001e20ac1f51000000195600dec10000001463aeb561000000104c625f010000000c58e574010000001bd5979c8100000019f9c4b2c100000015c910458100000016457b77c10000001469a88e0100000010b0546e410000000cf7004e810000000942b71381000000146639a60100000010b045c8410000000cfa51ea81000000058e6a2f010000000edb4208810000000c5f28d8c10000000946f3f9e100000003b4508e010000000edb3362810000000c5f12dfc10000000946e1aa6100000003b441e801000000076f4ba701000000059378bd4100000003b7a5d381000000000000000,0x3004400000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,21,87],⟨[0,1,2],[]⟩⟩,[(16559,.height 7),(23195,.height 8),(40337,.vote 5 6),(13273,.nested 5 6),(6637,.successor 6)],0x100000021d16c0c81000000241b4db4a10000001edbea8a410000001ca1f6f281000000194d6a62410000001e16e6e6d1000000194e07dac1000000145d9a4fe10000001049021d010000000c565728010000001f1e5d290100000019eef424c100000015c1c0ef01000000195107ad410000001460ca0c0100000010aa7e4a410000000cf43288810000000940b66181000000145efc9f0100000010aa8cf0410000000cf61d4181000000058d3de401000000100e1565810000000c59ad09c1000000094304e56100000003b374d4010000000c59c302c100000009431734e100000003b3837a01000000059009d54100000003b55be381000000000000000,0x6008800000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,95],⟨[0,1,2],[]⟩⟩,[(16271,.height 7),(22779,.height 8),(41425,.vote 5 6),(13017,.nested 5 6),(6508,.successor 6)],0x1000000213746c9210000002375648fa10000001e4e72b8410000001c1fd8668100000018d9ea83410000001d8c7c54d100000018d9ebbbc100000014008ff3e10000001000784a010000000c1f61550100000020084dee310000001ad2692b91000000155dd9ad610000001a2f7b8d81000000155ddad251000000105dacc3410000000cba9e8b01000000091795d10100000014008b6001000000105d8824410000000cba84e88100000005747e7101000000105daf82610000000cbaa4f3a100000009179a64e100000003a308ba0100000009179a64e100000003a308ba0100000003a30c6381000000000000000,0x60088000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,111],⟨[0,1,2],[]⟩⟩,[(14472,.height 7),(17152,.height 8),(60335,.vote 5 6),(5360,.nested 5 6),(2680,.successor 6)],0x10000001a395bcaa10000001a446f140100000017313ba4010000001695538801000000137f91cc01000000162810570100000012eb5494010000000f9e9f76010000000e0468d0010000000ac850a001000000170856e40100000013fa400c010000001003943001000000130c8e70010000000ff6ccb4010000000c879694010000000ac850a00100000008163c78010000000e5115b8010000000bf3595c0100000009959d000100000004da2448010000000b14fd880100000008b7412c01000000065984d001000000033c18300100000004da244801000000033c183001000000000000000,0xe0090000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,127],⟨[0,1,2],[]⟩⟩,[(11711,.height 7),(18741,.height 8),(62949,.vote 5 6),(2468,.nested 5 6),(1234,.successor 6),(2898,.slope 7 8)],0x100000018db75690100000017a368280100000015a1653e0100000015a561c001000000127319c501000000140735eb0100000011974c3d010000000ebd5fe3010000000db84888010000000a58421a01000000145f792201000000121c8ac0a10000000eaf6b220100000010c346e5010000000e45813dc10000000b263445010000000a9e7c9e01000000075a8d98010000000cced171010000000ad496b70100000008da5bfd0100000004e5e68901000000098ae26b010000000790a7b10100000005966cf7010000000343ef06010000000343ef0601000000000000000,0xe001210000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,149],⟨[0,1,2],[]⟩⟩,[(25637,.height 8),(15056,.vote 5 6),(8033,.vote 5 7),(7407,.successor 4),(9876,.nested 5 6),(20699,.both 6 7),(13292,.successor 7)],0x100000018688972310000001b95b438f100000017742dc4a100000014abca0e51000000131463f04100000019c0b41481000000159d28c5a100000011799d76c10000000b097e24d1000000093286d901000000108e4d32f10000000dcbea3cf10000000b098746f10000000f2d04e2a10000000c6aa67db100000009a84818c10000000584c15af100000004238b4ee1000000150a129c510000001179acafa10000000dcbd7f8b100000006e5ebfc510000000b098bd80100000009329f340100000006e5f7670100000002c262f6010000000dcbd367a10000000b097502b10000000847169dc100000002c259d3e10000000584c5ec01000000042394710100000002c262f601000000000000000,0x22200,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,151],⟨[0,1,2],[]⟩⟩,[(25617,.height 8),(15076,.vote 5 6),(8072,.vote 5 7),(7401,.successor 4),(9868,.nested 5 6),(20683,.both 6 7),(13282,.successor 7)],0x10000001863a2ddb10000001b92298af1000000176f74dca100000014a8fcb8d10000001311e5e1c100000019bbad5c810000001598f1b5a10000001176360ec10000000b07464fd10000000930bec101000000108ae453f10000000dc913d9f10000000b07435ff10000000f2a036ea10000000c68317cb100000009a65f8ac10000000583a26bf10000000422bba6e10000001598eb589100000011763129a10000000dc919b9b100000006e48cdcd10000000bf28766010000000930b6ec0100000006e489310100000002c1d07a010000000b07493fb10000000845774dc100000002c1d369e10000000422b8b70100000002c1d07a01000000000000000,0x22200,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,159],⟨[0,1,2],[]⟩⟩,[(25327,.height 8),(24018,.vote 5 6),(7317,.successor 4),(9757,.nested 5 6),(20449,.both 6 7),(13132,.successor 7)],0x1000000181ce1ec410000001b4234f9b1000000172b77442100000014a734d3010000001314b98e910000001971284f81000000155a634421000000114398b7b10000000ae73e23710000000916142201000000105afe20d10000000da12747110000000ae7506d510000000ecc5bfb710000000bfe90d9a100000009162f90d10000000573a2b9d10000000416c336a100000015ce96d69100000011b7d921010000000da11b6b7100000006d08244010000000c4446d3e1000000098a6ffa2100000006d099206100000002b9cdb201000000082d7b70c100000002b9cdb7a100000002b9e00181000000000000000,0x210,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,21,191],⟨[0,1,2],[]⟩⟩,[(19755,.height 8),(34990,.vote 5 6),(6975,.vote 5 7),(15251,.vote 6 7),(4120,.successor 4),(11514,.both 6 7),(7394,.successor 7)],0x100000014b715c311000000161a4d0be1000000135704fdc1000000123ad8c3810000001093bcefa100000014b8b4aec100000011f56a95810000000f32207c410000000b0d2cd36100000009ab8c49c10000000b0d3763210000000975410d6100000007afd27d8100000009ab9aefc10000000849f239a100000006b1f56b5100000005869cb7210000000424f817410000001093ab0ce10000000dd062fec10000000b0d1af0a100000006e834235100000006e841570100000005869aac010000000424f4010100000002c34d560100000002c342c641000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,213],⟨[0,1,2],[]⟩⟩,[(52668,.height 8),(2188,.vote 5 6),(30096,.nested 5 6),(15048,.successor 6)],0x10000003059a4c20100000036a81e6c010000002e3f7c34010000002933e7ac0100000025d6d9fc010000003273cd50010000002a0b2b180100000021a288e0010000001505958c0100000010d14470010000003273cd50010000002a0b2b180100000021a288e0010000002a0b2b180100000024701448010000001c0772100100000010d14470010000000c9cf354010000002ac6f74401000000250c93c2010000001c84a4d8010000000c9cf3540100000021a288e0010000001c077210010000001505958c010000000868a2380100000010d14470010000000c9cf354010000000868a23801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,215],⟨[0,1,2],[]⟩⟩,[(52831,.height 8),(1884,.vote 5 6),(30189,.nested 5 6),(15095,.successor 6)],0x1000000307ffdf52100000036d37df0010000002e642f5841000000295495c2c100000025f4e0c081000000329bd78e810000002a2c88f6c100000021bd3a5f01000000151643910100000010de9d2f81000000329ba7f3010000002a2c60ae4100000021bd1969810000002cfc26f811000000248cdf7f410000001c1d979e4100000010de8ae0010000000ca6e828010000002d8bfaa1610000002513b419410000001c89765d410000000ca6f6ce01000000248ce01b810000001c1d98d6c10000001516322be1000000086f4570010000000ca6eda641000000086f491981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,223],⟨[0,1,2],[]⟩⟩,[(52894,.height 8),(1768,.vote 5 6),(30225,.nested 5 6),(15113,.successor 6)],0x1000000308ecc3da100000036e43a9b010000002e7258d541000000296133bdc10000002600770f8100000032ab4aa2810000002a3968dcc100000021c7871701000000151cb3840100000010e3c38b8100000032ab1b07010000002a3940944100000021c76621810000002dd7c62bf100000025282734c10000001c262ce24100000010e3b13c010000000caac4ed010000002e59f03a6100000025a1a1d6c10000001c8b6869410000000caad3930100000026005704610000001d8e7c91a1000000151ca21ee10000000871d89e010000000871dc4781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5,21,255],⟨[0,1,2],[]⟩⟩,[(37002,.height 8),(62998,.vote 5 6)],0x10000002537b8ae010000002537b8ae01000000211515f001000000211515f0010000001cf2733201000000211515f0010000001cf273320100000018cfd0740100000014ad2db601000000108a8af8010000001cf273320100000018cfd0740100000014ad2db60100000018cfd0740100000014ad2db601000000108a8af801000000108a8af8010000000c67e83a010000001cf273320100000018cfd0740100000014ad2db6010000000c67e83a0100000014ad2db601000000108a8af8010000000c67e83a010000000845457c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,3],⟨[0,1,2],[]⟩⟩,[(16807,.height 8),(24529,.vote 5 6),(12422,.vote 6 7),(21072,.vote 7 8),(335,.successor 4),(4348,.nested 5 6),(9114,.both 6 7),(11372,.nested 7 8)],0x100000011a3ae14110000001196a004e10000000fcb433fc10000000f53907d810000000d5d38f8a100000010393f8d810000000e943859810000000c262ef5410000000881246a61000000074a1c2cc10000000a81c851a10000000984321b2100000007b1b94e8100000008bb2e252100000007b1ac8241000000061307625100000004dc0e1e2100000003a507a64100000007b1c642c10000000613177aa100000003098bbd51000000040ca4dc0100000003097ba5010000000136fe42010000000af537a91100000009b84bf5c1000000094099338100000007e5c0cfa1000000091cc03081000000074a35ed410000000440aa836100000003a52166c10000000543c160e1000000040cbe8881000000040cb82c6100000003098bbd5100000001d292792100000001370b224100000004dc1938a100000003a514868100000001370b224100000001d27d63010000000136fe4201000000000000000,0x38065820000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,23,5],⟨[0,1,2],[]⟩⟩,[(18232,.height 8),(26292,.vote 5 6),(10035,.vote 6 7),(18139,.vote 7 8),(363,.successor 4),(4717,.nested 5 6),(9886,.both 6 7),(12335,.nested 7 8)],0x10000001245f5b2f100000013c4cf1de100000011220c31810000000fefc4a8c10000000e7f4945210000001249f669810000000fd0c2cd810000000d2dfb54c10000000939c36c6100000007e86c63410000000c42a997210000000a52f62d210000000858e0fa010000000a296b69210000000858e49e8100000006970bedf10000000545a06d2100000003f4404b410000000858bc38010000000696e4f241000000034b7956f10000000464af4fc1000000034b84db6100000001516dd6010000000c84f304e10000000a8ae703810000000890db02210000000bb2d13b8100000009e2548a8100000007e843fcc1000000049cc2ff6100000003f422e14100000007006d082100000005b5f964a10000000464977801000000058c715d410000000464a17da1000000034b7956f100000001fa0dd6210000000151649f410000000545745d2100000003f4161f01000000015159a2c100000001fa144641000000015162d981000000000000000,0x7865840000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,7],⟨[0,1,2],[]⟩⟩,[(14937,.height 8),(28939,.vote 5 6),(13932,.vote 6 7),(19823,.vote 7 8),(298,.successor 4),(3865,.nested 5 6),(8100,.both 6 7),(10107,.nested 7 8)],0x10000000ef8856d610000000fa1acf4810000000e096973c10000000d0e6c47410000000be09102810000000e6b0de9810000000cf4e01e010000000acc0c6f81000000078ee02001000000067a6512810000000956b37861000000087546e9c100000006d6a3d18100000007c294b28100000006d699714100000005660acba10000000451a18101000000033d2ff90100000006d690a74100000005660378a100000002b2f64aa100000003996169c100000002b306c56100000001145ff40100000008a389afc10000000704e138810000000819305401000000067a8c9f8100000003c7904a01000000033d45368100000004adf713c1000000039983f581000000039979954100000002b31ae9a1000000019eb19f0100000001147011010000000451a81881000000033d3c6c810000000114651481000000019eab65410000000114724381000000000000000,0xf0393820c00000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,11],⟨[0,1,2],[]⟩⟩,[(8508,.height 8),(8686,.vote 4 5),(36583,.vote 5 6),(20224,.vote 6 7),(13588,.vote 7 8),(1927,.nested 5 6),(4038,.both 6 7),(6446,.both 7 8)],0x100000009e1ec934100000009b252bd7100000008ddc3cea1000000091c9962c10000000831e7138100000008093cd9610000000715980781000000060369948100000003f42227a100000003a8d4610100000004fd45793100000004387800f100000003eec78e3100000004387800f10000000389b662f100000002fa620821000000024f79152100000001d8139a01000000037156f53100000002ba1914710000000161978b2100000001d403bdf10000000161a911110000000091193ac100000005fe8e9fa1000000055c68edc100000003bf04a98100000001f849da0100000001f588b0c1000000023d4d1181000000018fa2f54100000000e4ba024100000000b5e12481000000019d613c010000000089c667c10000000089d46c81000000000000000,0x2c0000f801e323870a4281800000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,23,15],⟨[0,1,2],[]⟩⟩,[(8630,.height 8),(8457,.vote 4 5),(36814,.vote 5 6),(20177,.vote 6 7),(13897,.vote 7 8),(1867,.nested 5 6),(3913,.both 6 7),(6246,.both 7 8)],0x10000000a09098d5100000009dfa482210000000906ed6f7100000009336d3351000000085f3caac10000000837d570210000000740b542c1000000062bfdb3e100000004220502f100000003ce04f2a100000005285fdde1000000045ea6a1a1000000040c366fe1000000045ea6a1a100000003aa4a4a910000000319e7b7f100000002744fd69100000001f595fbe1000000037cb50d9100000002c019cae1000000017243f5f100000001ec1e07b10000000172469b5100000000a2aeb1c10000000531d3320100000003a142ece100000001e8a194d100000001e5f8dd61000000022b739471000000018332fb9100000000dd9b1a3100000000b038986100000001909923c1000000008587aca1000000008589ca81000000000000000,0x2e003e0078c8e4e31080c000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,21],⟨[0,1,2],[]⟩⟩,[(8256,.height 8),(9043,.vote 3 4),(15149,.vote 4 5),(29992,.vote 5 6),(15861,.vote 6 7),(9436,.vote 7 8),(2171,.nested 5 6),(4550,.both 6 7),(5543,.nested 7 8)],0x10000000ac6a39be10000000b2b0618610000000a25b8b94100000008ee3a1be1000000081b1dfb01000000086a690d810000000747078c010000000610833cc10000000379dd5be100000003a37a9e410000000603639e41000000054bb7f70100000003dc60a88100000004ad061c4100000003d74652a1000000030842fdf1000000020a8ad02100000001d1ba324100000003d755278100000003084f5a01000000018420cf3100000002058ad841000000018426c2a1000000009b3d3601000000056236ff81000000048c74190100000003a38e64c100000001d1c2fc41000000028dafdf4100000002058eb0a1000000018429f6f1000000009b3fc641000000026d14e32100000001d1cf1201000000009b436fc100000000e8ec4bc1000000009b483281000000000000000,0x60781e68ec454860000000200020000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,23],⟨[0,1,2],[]⟩⟩,[(7655,.height 8),(11550,.vote 3 4),(15975,.vote 4 5),(29004,.vote 5 6),(15584,.vote 6 7),(8863,.vote 7 8),(2013,.nested 5 6),(4218,.both 6 7),(5139,.nested 7 8)],0x100000009fddad0210000000a5aed2ba10000000968a5afc10000000847d50621000000078416b801000000078416b80100000006bf6fb381000000059f87c04100000003392bcaa1000000035fb7d9c100000005938125c100000004e92e3e010000000394886e81000000040c7e2241000000038fcbb1e100000002cfd5c3d100000001e497f46100000001afe314c1000000038fa5bf8100000002cfb624810000000167d8c85100000001dfea46c10000000167ef3fe1000000008ff778010000000437961781000000035fa9e04100000001afd171c100000001dfe549e10000000167eb17d1000000008ff424c1000000023fbf96e100000001afcd7201000000008fe9284100000000d7f8b241000000008ffb2181000000000000000,0xc1c0794bb8a35201c000000080000042000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,23,31],⟨[0,1,2],[]⟩⟩,[(7092,.height 8),(10398,.vote 4 5),(36303,.vote 5 6),(22888,.vote 6 7),(16329,.vote 7 8),(1152,.nested 5 6),(2413,.both 6 7),(3424,.both 7 8)],0x100000008b53c72c100000008ba9aa3a100000007fd1127e100000007dd5d6f31000000071fc670c100000007189332c1000000064ca1b4c1000000056f56fda100000003e3662fb10000000397f4976100000004d2d50e910000000423c4299100000003a00689910000000423c429910000000380f9802100000002feb51d6100000002855c7c910000000212f7f1210000000301343a61000000024d1c87d1000000017f3c4461000000020a4b3f01000000017f5a610100000000e048f40100000001ee332da100000000f719bb6100000000cdfebb61000000005266092100000000f701124100000000524da921000000005265c001000000000000000,0x1f4e00766a4ef8d25a4090730003000006000000c000000c0000000600000000000060000000000000000000000c0000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,47],⟨[0,1,2],[]⟩⟩,[(6372,.height 8),(8253,.vote 4 5),(39533,.vote 5 6),(25128,.vote 6 7),(16496,.vote 7 8),(270,.both 4 5),(1379,.both 6 7),(2569,.both 7 8)],0x100000007ff6b15f100000007f5f99001000000074ccc26510000000746fcff110000000694b8214100000006826e4e6100000005d940e4b100000005200a2ce10000000447dbb55100000003ab5757c100000003db8d67e1000000035047ad3100000002ed789bb1000000033fb1e67100000002c0def131000000025d7e865100000002ba0f6f11000000021d8630c100000002a0227251000000021144e041000000018766926100000001a203b7b1000000013d809a1100000000e469f2a1000000012868e42100000000fe197fe1000000007f0690810000000054b24b810000000054b4e8e1000000000000000,0xf69fdd909d249b5fc50927e11006c006000180002f8000002fc000000178000000000005c000000000000000000000000005f80000000000000000000000000000000,14⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,63],⟨[0,1,2],[]⟩⟩,[(1670,.height 7),(4230,.height 8),(10499,.vote 4 5),(37965,.vote 5 6),(27064,.vote 6 7),(17738,.vote 7 8),(835,.both 6 7)],0x1000000076f566b410000000772d96e2100000006c92bc96100000006c4c805d1000000061dbca341000000061dbca3410000000574efbf4100000004c89fd86100000003fba4b1510000000370000aa100000004297bf571000000039892ca71000000031f8d5871000000039892ca7100000003096b20e1000000029065aee100000002a687e6710000000217603ce1000000027df526a100000001eb4a7a3100000001589fcdc100000001e415c801000000016b10560100000000f20ae4010000000099df5ea100000000334a74e100000000334a74e1000000000000000,0x7f644fd3c99be349690037e003f04007e0c2007800001e000000780000000000000f0001020040000000000000000f0001010000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,69],⟨[0,1,2],[]⟩⟩,[(16684,.height 7),(23358,.height 8),(39937,.vote 5 6),(13347,.nested 5 6),(6674,.successor 6)],0x1000000220f73c4d100000024abbd83e10000001f13b86dc10000001cd6e73181000000197bb3bfc10000001f13b7d181000000197bb287410000001482c9f7210000001028f680010000000c6e4987010000001e4c9aeb01000000197b807ac10000001482a55821000000197b807ac100000014829eef8100000010c7f9e5c10000000c6e3870010000000952aa540100000010c81e84c10000000d0d6e7e8100000005980e72010000000c6e31b9410000000952a5c02100000003baaa880100000013e38387e10000001028db08c10000000c6e32f1c10000001028da6c810000000c6e31b9410000000952a5c0210000000597ffcc0100000003baaa88010000000597fa4dc100000003baa6de81000000000000000,0x602200000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,23,71],⟨[0,1,2],[]⟩⟩,[(16657,.height 7),(23320,.height 8),(40034,.vote 5 6),(13326,.nested 5 6),(6663,.successor 6)],0x100000022013a6951000000249c6fab210000001f06bd10810000001ccad80901000000197109a5810000001f06be490100000019710c1681000000147a33c8c10000001022311a010000000c691214010000001f06be490100000019710c1681000000147a33c8c10000001a0ff2cc81000000147a409a0100000010c11697810000000c69121401000000094ecd8f0100000010c11697810000000d07f3e8010000000595ae89010000000c691f8181000000094ed6b6c100000003b91f0601000000102240f8810000000c691d10810000000c691f8181000000094ed6b6c10000000595ae890100000003b91f06010000000595b9858100000003b9265901000000000000000,0x602200000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,79],⟨[0,1,2],[]⟩⟩,[(16312,.height 7),(22836,.height 8),(41279,.vote 5 6),(13049,.nested 5 6),(6525,.successor 6)],0x1000000214cba528100000023da17acc10000001e620bcf410000001c3205b88100000018ea012a410000001e6209fa8100000018e9fd80c1000000140d8229610000000fcc997b010000000c273a9c010000001efd817a6100000019857c53a1000000140d772ce10000001ae36bfd91000000156b66d6d100000010680f74410000000c272e6701000000091d60f88100000010681e1a410000000cc2c2488100000005780aa5010000000cc2a7bba1000000091d533ce100000003a552aa010000000c2733e541000000091d658c61000000057811f80100000003a561500100000003a5565381000000000000000,0x602200000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,85],⟨[0,1,2],[]⟩⟩,[(16630,.height 7),(23282,.height 8),(40132,.vote 5 6),(13304,.nested 5 6),(6652,.successor 6)],0x100000021f3101c01000000248d2a92010000001ef9cd4c010000001cbedb300100000019667006010000001ef9cd4c0100000019667006010000001471ab5601000000105aef78010000000c63ebb8010000001f393d88010000001a05089c0100000015d682a78100000019667006010000001471ab560100000010ba17d2010000000d02844e01000000094af0ca0100000010ba17d2010000000d02844e0100000005935d46010000000c63ebb801000000094af0ca0100000003b7938401000000101b7f3c010000000c63ebb801000000094af0ca0100000003b793840100000005935d460100000003b7938401000000000000000,0x301100000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,87],⟨[0,1,2],[]⟩⟩,[(16601,.height 7),(23241,.height 8),(40237,.vote 5 6),(13281,.nested 5 6),(6640,.successor 6)],0x100000021e3bd2d21000000247ca8b3110000001eebcdec410000001cb1df3681000000195af2bd410000001eebce8881000000195af3f5c100000014686adde100000010538dd2010000000c5e529d010000001f8a59b10100000019f977cb4100000015ccc955e100000019f977cb41000000146895e58100000010b2a5b1410000000cfcb57d010000000946cac70100000010b28112410000000cfc9bda810000000590d16b010000000c5e6a6ac10000000946cf5ae100000003b5eab6010000000c5e6a6ac10000000946cf5ae100000003b5eab6010000000590e58f4100000003b5ee5f81000000000000000,0x301100000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,95],⟨[0,1,2],[]⟩⟩,[(16301,.height 7),(22821,.height 8),(41318,.vote 5 6),(13040,.nested 5 6),(6520,.successor 6)],0x1000000214703835100000023d3e48ea10000001e5ccc6d010000001c2d31260100000018e5b5ec010000001e5cc9fc0100000018e5b10a01000000140a0ead8100000010081a64010000000c252b44010000002055fe42810000001adee613d10000001567cf6bc10000001adee3c9e10000001567cad7e100000010654ad6010000000cc0a0a101000000091be0730100000010654ad6010000000cc091fb0100000005772045010000000cc086fe81000000091bce238100000003a4c02e01000000091bce238100000003a4c02e0100000003a4b18801000000000000000,0x602200000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,111],⟨[0,1,2],[]⟩⟩,[(11103,.height 7),(17938,.height 8),(67541,.vote 5 6),(3418,.slope 7 8)],0x100000016b8007c0100000016b8007c01000000137921d901000000148e207e01000000114f41db01000000137921d901000000103a4336010000000dcb2563810000000cb201f4010000000a2e92b701000000132fbf3a010000000ff0e097010000000cb201f4010000001027f3b6010000000ce91513010000000a2e92b70100000009732351010000000728b3248100000009bc85f001000000081d1a480100000004de42f801000000067daea00100000004de42f801000000033ed7500100000004de58f101000000033ee5f601000000000000000,0x7012100000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,127],⟨[0,1,2],[]⟩⟩,[(10493,.height 7),(18819,.height 8),(66525,.vote 5 6),(4163,.slope 7 8)],0x100000016ee5c800100000016ee5c800100000013a7bd000100000014bf4780010000001178a8000100000013a7bd000100000010611d80010000000dec25e0010000000d7bbb8e010000000a24e7210100000013a7bd000100000010611d80010000000d7bbb8e0100000010351008c10000000cee7088c10000000a24e721010000000a4d6b71810000000706cbf18100000009d3de800100000008308ec00100000004e9ef4001000000068d3f000100000004e9ef400100000003469f800100000003469f8001000000000000000,0x700420000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,23,151],⟨[0,1,2],[]⟩⟩,[(23876,.height 8),(24825,.vote 5 6),(3708,.vote 6 7),(1011,.wait 1 2 1),(6245,.successor 4),(9108,.nested 5 6),(18736,.wait 6 7 6),(12491,.successor 7)],0x1000000164b190e8100000019b1edd64100000015a1753d01000000131b69fb0100000011d043590100000015a1a93e41000000145be6f401000000108aadbd010000000a2ddf910100000008e83b4f010000000f8408cc410000000cb94da1010000000a2dd92b010000000b07110e410000000b070c3201000000087b954b010000000516f03f0100000003d13d5701000000101df4c8010000000cb9564d01000000065cab2681000000087b843401000000065ca32701000000028b7476010000000a2de1d70100000007a26a2e01000000028b7adc0100000003d12eb101000000028b747601000000000000000,0x840,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,159],⟨[0,1,2],[]⟩⟩,[(24163,.height 8),(26390,.vote 5 6),(5015,.vote 6 7),(5631,.successor 4),(9009,.nested 5 6),(18532,.wait 6 7 6),(11261,.successor 7)],0x100000016aaaae3e1000000195adac30100000015944550c1000000136db89e4100000011cdafde8100000015941616010000001451e404c1000000108b55e5810000000a4084fa0100000008fe39a7010000000f494ea4010000000cc4e96e410000000a408438810000000b67ba70810000000b67b89bc100000008a27c66410000000537b9cd0100000003f57d20010000001100bcab210000000d0b3b80e100000006c04b444100000009739b402100000006c04a526100000002e2422401000000078d20a981000000028460790100000002845fb781000000000000000,0x4200,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,191],⟨[0,1,2],[]⟩⟩,[(17920,.height 8),(36623,.vote 5 6),(18894,.vote 6 7),(6204,.wait 1 2 1),(3393,.successor 4),(10179,.wait 6 7 6),(6786,.successor 7)],0x100000010f5fb5b31000000156cffc0c1000000116b9e3d210000000f0fd6ffe10000000eee88128100000012aa279ac1000000102d1263210000000daffc388100000009f45bbd4100000008b5cfe3410000000a3a1e26810000000777471c010000000638bb420100000007774629010000000638bb420100000004fa2f680100000004fa2f680100000003bba38e010000000c716d4bc100000009f45721210000000638b76a9100000004fa2f680100000003bba38e01000000027d17b401000000027d14a141000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,215],⟨[0,1,2],[]⟩⟩,[(51968,.height 8),(3488,.vote 5 6),(29696,.nested 5 6),(14848,.successor 6)],0x10000002fb522800100000035ee2700010000002da221000100000028a7b7000100000025561b000100000031c8240001000000297c1e0001000000213018000100000014be0f000100000010980c000100000031c8240001000000297c1e000100000021301800010000002c4020000100000023f41a00010000001ba814000100000010980c00010000000c7209000100000024ed9530010000001c6fa9c0010000000c720900010000001ba814000100000014be0f0001000000084c0600010000000c72090001000000084c060001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,223],⟨[0,1,2],[]⟩⟩,[(51985,.height 8),(3456,.vote 5 6),(29706,.nested 5 6),(14853,.successor 6)],0x10000002fb91e65c100000035f2ac3a010000002da5f2c88100000028ab1aeb81000000255939570100000031cc515601000000297f97e4810000002132de730100000014bfc6740100000010996b900100000031cc515601000000297f97e4810000002132de73010000002cd18243010000002484c8d1810000001baa68ec8100000010996b90010000000c7310ac0100000025593d00810000001c7029ec810000000c7310ac010000001d0c890d4100000014bfcf9bc1000000084cb5c801000000084cbd1b01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5,23,255],⟨[0,1,2],[]⟩⟩,[(36523,.height 8),(63477,.vote 5 6)],0x100000024bc61f90100000024bc61f90100000020a773880100000020a77388010000001c9285170100000020a77388010000001c92851701000000187d96a6010000001468a835010000001053b9c4010000001c92851701000000187d96a6010000001468a83501000000187d96a6010000001468a835010000001053b9c4010000001053b9c4010000000c3ecb5301000000187d96a6010000001468a835010000000c3ecb53010000001053b9c4010000000c3ecb53010000000829dce201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,3],⟨[0,1,2],[]⟩⟩,[(18650,.height 8),(23927,.vote 5 6),(10364,.vote 6 7),(19759,.vote 7 8),(4787,.nested 5 6),(9848,.wait 6 7 6),(12666,.nested 7 8)],0x10000001378aaa261000000135b25bb8100000011637e3dc100000010ea2857410000000eb6a679010000001204b9d201000000100d1254410000000d603a8f81000000095cf6ef8100000008068b06010000000bcd6156110000000a910d87c100000008789c2f4100000009fe19f66100000008b1ac08a100000006b00dd3e10000000559abfc81000000040340130100000006b01fdc2100000003581238010000000358000c2100000001566840010000000c1d6d42610000000ab374fdc10000000a3a1f174100000008b1d159010000000a083d34410000000806998f8100000004ae8a0f81000000040352460100000005e2a0a7c10000000475636f4100000004ae7348a100000003580933e10000000201a75c8100000001566f930100000004034ad68100000001567320010000000156649681000000000000000,0x7065840000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,31,5],⟨[0,1,2],[]⟩⟩,[(17912,.height 8),(25753,.vote 5 6),(10708,.vote 6 7),(18805,.vote 7 8),(357,.successor 4),(4634,.nested 5 6),(9713,.both 6 7),(12119,.nested 7 8)],0x100000011f3ddfd81000000136c0800f100000010d51964610000000fa82afb410000000e3e2ac7d100000011e34430f10000000f60c312610000000cf2aec0a100000009104d8eb100000007c4d2e9e10000000c23bc80710000000a3268c731000000083349e6810000000a1e70f4110000000841ac57510000000679548761000000052de3689100000003e26a26210000000679576051000000033cb04401000000033ca8d741000000014b7a66010000000c4ce6cff10000000a5bb56661000000086a83fcd10000000b69e032f1000000098d1c476100000007c4c528a100000004882129b100000003e263b7e100000006f5d2e87100000005aa3c62310000000450dab4810000000596448f11000000045f3d2551000000033ca2886100000001f1316991000000014b755a2100000003e2651a41000000014b7903a1000000014b731301000000000000000,0x7196100000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,7],⟨[0,1,2],[]⟩⟩,[(14155,.height 8),(30295,.vote 5 6),(13903,.vote 6 7),(20449,.vote 7 8),(282,.successor 4),(3662,.nested 5 6),(7676,.both 6 7),(9578,.nested 7 8)],0x10000000e2fd971e10000000ed01bccc10000000d4d3c5a010000000c5f6ab8810000000b415938410000000d99c7c9410000000c270b32810000000a3b6f2581000000072992f4c10000000623a6288100000008fb3a52a1000000080ece1441000000067ae51c01000000077606e321000000068645ef21000000051da584e10000000417b9ea410000000311ca6481000000051db21481000000028ed47661000000028ec7e6c10000000105e5e601000000082fbedc0100000006a6cead41000000078c80a7810000000623d78d810000000394ee4fc10000000311f47681000000047a296f410000000369336a010000000374943d21000000028ee6c5e10000000188fb2b410000000105fe98810000000311dbc4010000000105f745810000000105ed3901000000000000000,0x1e1c9c183000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,11],⟨[0,1,2],[]⟩⟩,[(10761,.height 8),(6980,.vote 4 5),(33470,.vote 5 6),(17066,.vote 6 7),(15608,.vote 7 8),(214,.successor 4),(2784,.nested 5 6),(5835,.both 6 7),(7281,.nested 7 8)],0x10000000c49cd83e10000000c2f9ec1610000000b0cd8fc410000000b9115b7710000000a4f7015a10000000a22f8d91100000008d509802100000007c77337e10000000571f19d9100000004aae264a100000006e6a8772100000006145157110000000571efd23100000005781e4d01000000048dbe4d0100000003e3b75db1000000031c8e2231000000025572216100000003e39e24b100000001f1cf125100000001f1d1680100000000c720900100000007ad72e77100000006cf5d8da100000004aaf0f7e100000002b8ffa591000000025580b4a1000000031c8e223100000001f1e5f5b1000000012abcba3100000000c731016100000002555df3c100000000c71eb1e100000000c7209001000000000000000,0xf073338490600000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,15],⟨[0,1,2],[]⟩⟩,[(10150,.height 8),(8156,.vote 4 5),(36241,.vote 5 6),(17590,.vote 6 7),(12664,.vote 7 8),(202,.successor 4),(2626,.nested 5 6),(5504,.both 6 7),(6867,.nested 7 8)],0x10000000bb98030c10000000ba0380d010000000a99333e410000000aca2bc6c100000009fd079e81000000098f98f7410000000854a051c10000000756587e810000000522cb45410000000467058f010000000695a174d100000005bbf968a10000000522d01e8100000005289c59a1000000044b8dc62100000003ab3004e100000002ef53ccc10000000233861e8100000003ab2c3f4100000001d59ab38100000001d599e54100000000bbdad201000000069a5d5c010000000466ed368100000002914d6641000000023375190100000002ef417d4100000001d58cf7e10000000119b0bfc100000000bbd07a8100000002337bc70100000000bbd4240100000000bbd37f01000000000000000,0x140781cc6388903000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,31,21],⟨[0,1,2],[]⟩⟩,[(7480,.height 8),(11535,.vote 4 5),(36725,.vote 5 6),(19604,.vote 6 7),(15224,.vote 7 8),(1670,.nested 5 6),(3500,.both 6 7),(4264,.nested 7 8)],0x1000000092f0eba410000000938c2b4b10000000877e032410000000842045ac1000000077f51370100000007b4f44b4100000006ad25810100000005acb2de81000000038ea80d41000000038e5cfa810000000523a7dc810000000466d05b0100000003a9f8d981000000048779dde100000003bb628d6100000002f6a764a100000002337c51c100000001e779b38100000002a5eb5d01000000017b516861000000017b55fc4100000000b8056001000000041cd96b4100000003710d510100000002cc9d5e8100000001664cda810000000203670de10000000193526d61000000012a99f4a100000000776ef381000000016650840100000000776ef3810000000077729d01000000000000000,0x3000f81f323b8c5000e2000000000000000000200000000000000000000000000000000000008000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,23],⟨[0,1,2],[]⟩⟩,[(7269,.height 8),(11387,.vote 4 5),(36296,.vote 5 6),(20769,.vote 6 7),(15474,.vote 7 8),(1559,.nested 5 6),(3267,.both 6 7),(3980,.nested 7 8)],0x100000008f50ef7b100000008fc176d910000000841dcf071000000080f9676910000000751a40e41000000074ac554d100000006853fd821000000058da9e2e1000000038b7fa15100000003830312a1000000050035c2d100000004513691110000000398ba2c51000000043adb254100000003ad12260100000002ed38ae310000000237079a7100000001e7de66e1000000028d5084510000000176969d110000000176a2112100000000bc32b60100000003365ba521000000029cdf0ae1000000014e6af0a100000001787a04010000000116b9e731000000006f78fae1000000014e741a41000000006f78fae1000000006f822481000000000000000,0xc0781e647788a030000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,31],⟨[0,1,2],[]⟩⟩,[(6633,.height 8),(10874,.vote 4 5),(37260,.vote 5 6),(22164,.vote 6 7),(16593,.vote 7 8),(1146,.nested 5 6),(2403,.both 6 7),(2927,.nested 7 8)],0x10000000833bff411000000084e3ff1f100000007833a68010000000782b784d100000006d231f8c100000006b834de1100000005ed2f5421000000053c26e4e1000000039d2fbd910000000372219ba100000004b38ccaf100000004118b6771000000036f8a03f1000000040914cac1000000036713674100000002df0f1e7100000002591c8cb100000001fa143561000000023c9d7ef1000000016f9d4311000000016f88bec100000000d40f1c0100000001ebea74e100000000f5f447a100000000cce958710000000051f5fd6100000000f6087cc10000000052084ce10000000051f7e301000000000000000,0xf4f03f394ef889400362006200188000040000004000000040000000000008000000000000000000000008800000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,31,47],⟨[0,1,2],[]⟩⟩,[(1778,.height 7),(1701,.height 8),(50610,.vote 0 1),(954,.vote 4 5),(23804,.vote 5 6),(12161,.vote 6 7),(8042,.vote 7 8),(61,.both 4 5),(889,.both 6 7)],0x100000003dff12ce100000003d72464d100000003795ebe710000000383f58cd100000003228cd8410000000358743f0100000002f4cb7db100000002932226410000000213ce463100000001c7d1cfe10000000200338fe100000001b6ee4731000000016dd4c74100000001b22ed2010000000169d3df0100000001237855e100000001453ffa7100000000f94598a1000000011748a3b100000000bdecc141000000008ec39c21000000006154fe0100000000bf24cd3100000000a3d2d5e10000000051eb7f7100000000369b9ca100000000369b9ca1000000000000000,0x1afc59000b2273e10124101a0034000d90d944d001a20034400000000000000800000000001afc5d400b1135f0c20990006800a0006c858200000000030000017840000000000000006fe1a805892800010004000010000007200000000000003920000000000000000001000000000000,13⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,63],⟨[0,1,2],[]⟩⟩,[(1240,.height 7),(2058,.height 8),(48142,.vote 0 1),(2335,.vote 4 5),(23600,.vote 5 6),(13639,.vote 6 7),(8366,.vote 7 8),(620,.both 6 7)],0x100000003ffa7028100000003e4ea2fd10000000395d8d90100000003b1d553410000000354c7d10100000003537a0d4100000002f3d10381000000029575bd81000000021c3d194100000001d3882281000000023108c7c100000001e46a85c10000000197cc43c100000001e46a85c10000000197cc43c1000000014c7bc581000000015ceb05c100000001119a8781000000010fd9a0c100000000c1ed9b0100000000b0a3ba010000000075c27c01000000007240ae810000000026158f810000000026158f81000000000000000,0x7d9001e9aa1de2254006f001f0d8c01fa43f4f4e077e003f460c01fa21010000080000e0000000000000fd9003d3c4de8c0b000de003e8d1803f487d12f001f000f8003800003d00040080000000007d90365303c007a001f4000003800007a00000000000007a0000000000000000002000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,31,69],⟨[0,1,2],[]⟩⟩,[(16607,.height 7),(23249,.height 8),(40216,.vote 5 6),(13285,.nested 5 6),(6643,.successor 6)],0x100000022029de3f100000024da9578610000001f2e110ec10000001cb48fb081000000195d59f9410000001f8d1611e100000019fbb7a921000000146a5940610000001015bf11010000000c5f7ee8010000001e28a96911000000195d47a9c1000000146a4e43e10000001ab9a5ab8100000015ce96fd7100000010b40541410000000c5f72b30100000009479431810000000cfdd6cb8100000005915c940100000009478675e100000003b633f401000000142671166100000010550df9c10000000c5f78314100000010b412fce10000000cfdd5e121000000094798c561000000059163e70100000003b6429a0100000003b6379d81000000000000000,0x30440000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,71],⟨[0,1,2],[]⟩⟩,[(16585,.height 7),(23219,.height 8),(40294,.vote 5 6),(13268,.nested 5 6),(6634,.successor 6)],0x100000021f7397a6100000024ce3a31410000001f239c6c010000001caaf188010000001954d7a1010000001f8282db0100000019f3025a01000000146381d901000000101056ca010000000c5b5674010000001ee45822010000001954d7a101000000146381d9010000001b56e27a4100000015c761f94100000010ae8183010000000c5b567401000000094480d7010000000cf9812d01000000058f808101000000094480d70100000003b5005601000000104f9b14010000000c5b5674010000000cf9812d01000000094480d701000000058f80810100000003b500560100000003b5005601000000000000000,0x30440000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,79],⟨[0,1,2],[]⟩⟩,[(16338,.height 7),(22873,.height 8),(41184,.vote 5 6),(13070,.nested 5 6),(6535,.successor 6)],0x10000002175ac80010000002441d3a2a10000001eacd476810000001c3d9acf0100000018f43885810000001f0a4ffb4100000019900662c10000001415bcca410000000fd31814010000000c2c39e8010000001f0a4ffb4100000019900662c10000001415bcca410000001b636ffa8100000015e9266201000000106edcc9810000000c2c39e80100000009212b6e010000000cc8024701000000057a4d4201000000092122464100000003a6de2c010000000c2c2eeb810000000921224641000000057a4d420100000003a6de2c0100000003a6d6d901000000000000000,0x60840000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,85],⟨[0,1,2],[]⟩⟩,[(16468,.height 7),(23055,.height 8),(40717,.vote 5 6),(13174,.nested 5 6),(6587,.successor 6)],0x100000021b9d49ec1000000248bae95310000001eeb508e810000001c77215f0100000019270d37810000001f498a814100000019c41876c1000000143ea66c4100000010322610010000000c45059001000000206b75e9810000001b2571154100000015a0002fc10000001a80885501000000159ffde5d10000001090561f810000000ce212a4010000000933c42c010000000ce20b5101000000058575b4010000000933bb044100000003ae4e7801000000109050a1410000000ce205d2c10000000933bb044100000003ae4e780100000003ae472501000000000000000,0x30420000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,87],⟨[0,1,2],[]⟩⟩,[(16432,.height 7),(23005,.height 8),(40843,.vote 5 6),(13146,.nested 5 6),(6573,.successor 6)],0x100000021a70feec100000024776186c10000001eda21a1810000001c6747c10100000019190fac810000001f38290ac100000019b5c6b14100000014336457c1000000102915c0010000000c3e27c0010000002098c5e6e10000001b16632bb10000001593ffad410000001b166450b1000000159401f7310000001087270c810000000cdadcf001000000092e9dd0010000000cdae4430100000005825eb001000000092ea6f7c100000003ac3f20010000000cdae9c141000000092ea6f7c100000003ac3f200100000003ac467301000000000000000,0x30420000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,95],⟨[0,1,2],[]⟩⟩,[(16156,.height 7),(22618,.height 8),(41838,.vote 5 6),(12925,.nested 5 6),(6462,.successor 6)],0x10000002116238f7100000023da5059a10000001e553dbbc10000001becf50e8100000018acf348410000001eb1b04c610000001947078ea100000013dc5ed0e10000000fe3842e010000000c097219010000002051e704c10000001ad36781d1000000153730d3a10000001b157053c100000015aac0430100000010401032410000000ca3968c0100000009072264010000000ca37ce981000000056a9f9601000000090726f7e1000000039c742801000000090726f7e1000000039c742801000000039c77d181000000000000000,0x60840000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,111],⟨[0,1,2],[]⟩⟩,[(10033,.height 7),(18845,.height 8),(66716,.vote 5 6),(4406,.slope 7 8)],0x10000001799a205210000001783809b210000001455195f010000001470a3aa0100000011366ee001000000142bc9ee8100000010f19524810000000db7605a810000000c0fa5030100000009efed1e0100000012840e97010000000f49d9cd010000000c0fa50301000000106456b2010000000d2a21e80100000009efed1e0100000008d570390100000006d65fb401000000081183f90100000004d74f2f0100000004d74f2f01000000033a34ca0100000004d74f2f01000000033a34ca01000000000000000,0x182100000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,31,127],⟨[0,1,2],[]⟩⟩,[(9572,.height 7),(19649,.height 8),(65740,.vote 5 6),(5039,.slope 7 8)],0x100000017e1582ca100000017caf345d10000001492dfd30100000014aebe1a01000000116ab91b01000000146912688100000011250d69810000000de1086a810000000d3e25710100000009f271a60100000013c1fea2a1000000107f48e3810000000d3e257101000000107a7ba4010000000d3676a50100000009f271a6010000000a05a6a40100000006c1a1a5010000000829fa2e0100000004e5fc820100000004e5fc82010000000343fdac0100000003440c5201000000000000000,0x60840000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,159],⟨[0,1,2],[]⟩⟩,[(19473,.height 8),(32754,.vote 5 6),(11963,.vote 6 7),(4538,.successor 4),(7261,.nested 5 6),(14935,.wait 6 7 6),(9076,.successor 7)],0x1000000124457d091000000146ef698c10000001163fcf8e10000000fa84abf210000000e5903590100000010604c28c10000000e58fd24e10000000d5558bd010000000843101941000000073f657d410000000bf54df8410000000a4a7ae141000000084323d48100000007f93437c100000006f587c70100000006f585f241000000043475bb010000000330cb1f010000000a8302bb010000000570bd31510000000570d5db610000000252ebce010000000615e32e010000000207452641000000020758e181000000000000000,0x10200000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,191],⟨[0,1,2],[]⟩⟩,[(17496,.height 8),(46152,.vote 5 6),(27997,.vote 6 7),(8356,.wait 6 7 6)],0x1000000110eee24410000001146fdd1010000000f3c009d810000000f0f2746810000000d31036a0100000010417e75010000000e368141810000000c2b840e01000000091b090301000000081589a701000000087c01c2d1000000076fadcc01000000065a3e5c01000000078795ea010000000682168e01000000057c97320100000005050e9c0100000003ff8f40010000000af926cd81000000077123eec100000005ddb1980100000003e9211001000000020afbaf01000000000000000,0x1000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,223],⟨[0,1,2],[]⟩⟩,[(48314,.height 8),(10275,.vote 5 6),(27608,.nested 5 6),(13804,.successor 6)],0x10000002c5a66130100000032236842010000002a6cbaae0100000025cbec220100000022b60d1a010000002e48117801000000269163e4010000001edab650010000001348b1f2010000000f6d5b28010000002e48117801000000269163e4010000001edab6500100000029239dc001000000216cf02c0100000019b64298010000000f6d5b28010000000b92045e010000001aff5f86010000000b92045e010000001348b1f20100000007b6ad940100000007b6ad9401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5,31,255],⟨[0,1,2],[]⟩⟩,[(34459,.height 8),(65541,.vote 5 6)],0x100000022a8eb490100000022a8eb49010000001ecf0a08010000001ecf0a08010000001af528c7010000001ecf0a08010000001af528c701000000171b47860100000013416645010000000f678504010000001af528c701000000171b4786010000001341664501000000171b47860100000013416645010000000f678504010000000f678504010000000b8da3c30100000013416645010000000b8da3c3010000000b8da3c30100000007b3c28201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,3],⟨[0,1,2],[]⟩⟩,[(19112,.height 8),(14152,.vote 4 5),(8825,.vote 5 6),(25177,.vote 7 8),(213,.successor 3),(5807,.both 4 5),(4250,.nested 5 6),(9584,.wait 6 7 6),(12879,.nested 7 8)],0x100000013b30809a100000011181f38e1000000117259be110000001183b67d410000000f5b6e64e10000000d323c6e710000000bdfab9c3100000009c8b454a10000000a8b2a1151000000070b6d2ba10000000b093908510000000b2d68569100000009c8d0b161000000079f9ebaf100000006ff619cb1000000059abe0921000000070b7c7711000000043e1654810000000645042391000000037ba2e581000000037bb230f10000000164a7b6010000000cbbc18f210000000b2d671e910000000b3ec3ddc100000009c8cfa06100000006ff60b2b1000000059abd4621000000065d32ef51000000038fc9e4a1000000059ac97e9100000004e885b46100000002d16a7ab1000000021f1ac221000000038fd930110000000174c6e881000000037bb1cf710000000164a768010000000164b3a461000000000000000,0x700001181800080000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,5],⟨[0,1,2],[]⟩⟩,[(14975,.height 8),(13315,.vote 4 5),(18158,.vote 5 6),(6615,.vote 6 7),(21078,.vote 7 8),(4465,.wait 4 5 4),(3572,.nested 5 6),(7730,.wait 6 7 6),(10091,.nested 7 8)],0x100000010fdf6c76100000011772440410000000fd3fa69410000000f365d9d610000000e0c613f410000000d195c48810000000b7632718100000009ae994781000000094755c5d1000000068cb4ec8100000009d31f388100000008bbaa154100000007a434f201000000068cc0a84100000005754b8501000000045dd661c100000005754aea510000000346613e8100000004e97efde100000002ba98776100000002baa61231000000011776f8010000000aea5a704100000009d2ec154100000008bb7dba4100000007a4097081000000068c9b158100000005752cba8100000005753561d1000000034650048100000004e987dc81000000045dce354100000003d2148e0100000002baa04441000000022ee69d0100000001a32cf5c100000002baa17e510000000117734e8100000002ba951d91000000011769678100000001177449c1000000000000000,0xe004c31c000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,47,7],⟨[0,1,2],[]⟩⟩,[(13738,.height 8),(11388,.vote 4 5),(24058,.vote 5 6),(10816,.vote 6 7),(16130,.vote 7 8),(154,.successor 3),(4187,.both 4 5),(3227,.nested 5 6),(7059,.wait 6 7 6),(9243,.nested 7 8)],0x10000000fa9d8b5a10000000ef91074d10000000e915584b10000000e1668d6610000000d0f837e610000000b814f63310000000a8c8bb691000000090abd6e61000000088a227d210000000607285a4100000007f0d798110000000809b0ad91000000070872ace1000000057a3e91b100000005060eeab10000000404d4a8210000000505fe607100000003039a8481000000048554a1b10000000282f3f6910000000282ff2351000000010134ba01000000090ab385b100000008097bdc6100000006071e71910000000505ea86610000000505e9f22100000003038a2c410000000404ddc59100000003843a21e1000000020270bcb10000000181d0d7210000000282fa8f7100000001013110810000000282ef48e10000000101280b41000000010130fbe1000000000000000,0x1c0c98606000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,11],⟨[0,1,2],[]⟩⟩,[(11227,.height 8),(10157,.vote 4 5),(32405,.vote 5 6),(14737,.vote 6 7),(15262,.vote 7 8),(3636,.both 4 5),(1684,.successor 5),(3568,.wait 6 7 6),(7324,.nested 7 8)],0x10000000c254a3d810000000bd80f43c10000000af54ddcc10000000c83ba1f010000000b572e738100000009333401410000000850729a4100000007d9e73281000000076a4fdaa1000000053bf8660100000005bcd025c10000000549b6d0c1000000061b3f798100000003f745074100000003842bb241000000037d485c81000000045cacc321000000029dfe8e0100000003ecfc2bc1000000022e4e3d81000000022e58a22100000000df54da0100000007b767700100000006fa863181000000045c93ca81000000045ca6dfa1000000029df9d801000000030d967e81000000014ef43b81000000022e58a22100000000df54da01000000022e52bea100000000df50240100000000df587481000000000000000,0xe0c430381c0020420000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,15],⟨[0,1,2],[]⟩⟩,[(10709,.height 8),(11167,.vote 4 5),(34406,.vote 5 6),(16261,.vote 6 7),(11992,.vote 7 8),(3468,.both 4 5),(1607,.successor 5),(3404,.wait 6 7 6),(6986,.nested 7 8)],0x10000000b95c455010000000b4c1c0bc10000000a73ceca410000000b8bf078010000000ad1379f8100000008c67ae54100000007ee2da3c1000000077d1d1481000000071291bc2100000004fe092d010000000578f2c741000000050b2bc04100000005d31ad00100000003c85e15c1000000035a970ec100000003540cba0100000004290b54a1000000027f026d0100000003bea8d7c1000000021499bcc100000002149276e100000000d508220100000006a80ef5810000000428fc8c810000000428f54521000000027ef0c70100000002e97e5901000000013f786501000000021476ffa100000000d4f22901000000021497dea100000000d50c750100000000d506a381000000000000000,0x318860300010c004108000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,47,21],⟨[0,1,2],[]⟩⟩,[(1573,.height 6),(1573,.height 7),(3265,.height 8),(19652,.vote 4 5),(37610,.vote 5 6),(19085,.vote 6 7),(17242,.vote 7 8)],0x1000000078b04d201000000078b04d20100000006d399410100000006d3994101000000061c2db001000000061c2db0010000000564c21f0100000004ad568e01000000039be8ff01000000033e7f6c010000000483bd240100000003f9529201000000036ee80001000000036ee8000100000002e47d6e01000000025a12dc01000000022d11dd0100000001cfa84a0100000001dd861801000000015a0a6d0100000001183cb90100000000bad3260100000002760df201000000021c0bf40100000001c209f601000000010e05fa0100000000e104fb0100000000b403fc01000000008702fd01000000005a01fe01000000005a01fe01000000000000000,0x7b9e1e073e658073cf32c380b88f3f3963c001e0000b8840f3f3963c001e00000003c00000100000000000400000000000000200000000000000000000000000000000000008000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,23],⟨[0,1,2],[]⟩⟩,[(1527,.height 6),(1527,.height 7),(3266,.height 8),(19479,.vote 4 5),(37646,.vote 5 6),(19252,.vote 6 7),(17303,.vote 7 8)],0x10000000773ac42010000000773ac420100000006bedb320100000006bedb3201000000060a0a2201000000060a0a2201000000055539120100000004a0680201000000039436c8010000000336c5e201000000047ac8a90100000003f1a7ae01000000036886b301000000036886b30100000002df65b801000000025644bd01000000022a94a80100000001cd23c20100000001d9ae35010000000156d27381000000011852b20100000000bae1cc01000000020c40fc0100000001b4e0d2010000000106207e0100000000aec054010000000083103f010000000057602a010000000057602a01000000000000000,0x7b9e39f32c039e79961c05c479f9cb1e000f00005c479f9cb1e000f000000f0000100000000000200000000000000080000000000000000000000000000000010000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,31],⟨[0,1,2],[]⟩⟩,[(2466,.height 7),(3244,.height 8),(18201,.vote 4 5),(37539,.vote 5 6),(20062,.vote 6 7),(17299,.vote 7 8),(1189,.both 6 7)],0x100000006ef66d0f100000006f53c52c1000000064f5ef5b1000000064a5ecf9100000005a98198a100000005a98198a10000000503a43b91000000045dc6de81000000036edbe86100000003120c246100000004458d281100000003c4345d110000000342db92110000000342db921100000002c182c711000000024029fc11000000021e21082100000001c151442100000001c1dcda31000000014352d72100000001166f4c0100000000b99f8801000000017748be8100000000e52d8c6100000000701b2811000000004e1234210000000049092421000000000000000,0x7b99b31300e79f3131c0173cfcf31d1c008e000b9e7e798e8e004f0002780000a00000020000000800000000000004000000000000000000000000000000100000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,47,47],⟨[0,1,2],[]⟩⟩,[(5908,.height 8),(11570,.vote 4 5),(40242,.vote 5 6),(21609,.vote 6 7),(16124,.vote 7 8),(1263,.both 4 5),(1263,.both 6 7),(2021,.nested 7 8)],0x1000000071dba0e4100000007018f4cd1000000067a0264a1000000069b7cf87100000005fa6d380100000005a4e0b011000000051d53c7e100000004986ec8e1000000048e65d0a10000000384052621000000040937b38100000003a8753181000000034faa6b1100000002fa1de32100000002995b6121000000023b40c85100000002ee02c3d1000000020a6d69e100000002365e1c210000000176ff17f10000000176ff17f100000000de6a7a010000000183f125a100000000e8c5b82100000000c1f892d1000000004d9875e100000000c1f3fef1000000004d94cc61000000004d94cc61000000000000000,0x1833cc4c03b3c83502fcd941b80b00bf36506b01600b00080000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,63],⟨[0,1,2],[]⟩⟩,[(371,.height 7),(1951,.height 8),(38172,.vote 0 1),(8640,.vote 3 4),(8949,.vote 4 5),(20447,.vote 5 6),(12500,.vote 6 7),(8969,.vote 7 8),(2,.both 6 7)],0x1000000034a52b0a1000000034a56ff210000000307e7158100000002c57504a10000000283074241000000028307424100000002409758a100000001fe276f0100000001b11928c10000000179479bc10000000282a5ada10000000240457da100000001bb851da100000001bb851da1000000017924eda10000000136c4bda1000000012c372e4100000000f465a14100000000a7c34721000000006fe2008100000000a774a701000000006fa31a01000000002a5e4dc100000000151f6d4100000000001f7341000000000000000,0xfffc007ff3fcfa4ec81fffcfff3fe337fd817ffb9fd593c1fffe3fff3ff966fff907ff738207fff9f87e1f802fc002003e000000ff400f030040000001fff803ffcf65f03fffcfe0ffff3ff393ffc07ffc02ffff1ffaf27ffc07ff7400fffe70c205ffe6103c00fffe1fa1f81ffe03ffc03ff0007fe0003fff87fc3f03ffe03ff7003ff8001ff8000700000000000000000000,18⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,69],⟨[0,1,2],[]⟩⟩,[(11562,.height 7),(15790,.height 8),(18343,.vote 4 5),(31050,.vote 5 6),(10571,.wait 4 5 4),(8456,.nested 5 6),(4228,.successor 6)],0x100000018341381a1000000188ce5fb4100000015f7581241000000159e8598a10000001361ca294100000010cc2cba010000000e369ed1010000000ba110e8010000000e36bf0a11000000089d46c80100000010cc2101110000000f815db6110000000e369a6b110000000ba0f39c010000000a56305101000000089d35b1010000000ba12bdae10000000675f51601000000089d5314e100000003e05fda010000000675ff56110000000295953c010000000ba0fbcf410000000a56388441000000090b7539410000000675d7ca01000000052b147f0100000003e05134010000000675ff56110000000295953c0100000002959d6f41000000000000000,0xc0220400000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,71],⟨[0,1,2],[]⟩⟩,[(11584,.height 7),(15821,.height 8),(18527,.vote 4 5),(30768,.vote 5 6),(10591,.wait 4 5 4),(8473,.nested 5 6),(4236,.successor 6)],0x1000000184016c521000000189917f1c100000016023e9d0100000015a93d7061000000136b65484100000010d48766010000000e3dae11410000000ba6d4bc810000000e3db08dd100000008a182c40100000012fd083fa10000000f893246d10000000e3dc4b2110000000cf25675810000000a5b75cdc100000008a1933ec10000000ba6e94c6100000006792d0f8100000008a18c576100000003e24a93010000000679350a510000000296e626010000000a5b6d8a01000000090ffff541000000052db47e4100000003e246e981000000067922bad10000000296d780010000000296dde241000000000000000,0x30220400000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,79],⟨[0,1,2],[]⟩⟩,[(11587,.height 7),(15587,.height 8),(18746,.vote 4 5),(31286,.vote 5 6),(10794,.both 4 5),(8000,.nested 5 6),(4000,.successor 6)],0x100000017efd8674100000018290c256100000015a8c02161000000159cf1db81000000136c8c51c100000010916b69210000000e111f65210000000ba7861d410000000e3e9985d100000008a20b7c0100000014bb72c2a1000000117d8ce1810000000e3e820c710000000d8be5d3810000000b0b99cf8100000008a20087a10000000ba79764610000000679889d0100000008a2135f6100000003e2852b0100000006798f2fd1000000029703720100000009107e89c100000003e27bc74100000006798f2fd10000000297037201000000029708b441000000000000000,0x30220400000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,47,85],⟨[0,1,2],[]⟩⟩,[(4106,.height 7),(17250,.height 8),(18692,.vote 4 5),(53380,.vote 5 6),(6572,.slope 7 8)],0x10000001431de5401000000135ff489010000001182a6980100000011cede50010000000f6bde4c010000000f6bde4c010000000d08de48010000000aa5de44010000000842de400100000005dfde3c0100000009745e42010000000842de400100000007115e3e0100000007115e3e0100000005dfde3c0100000004ae5e3a0100000005dfde3c01000000037cde380100000004c600080100000003948006010000000394800601000000026300040100000005f7800a0100000004c600080100000003948006010000000263000401000000000000000,0x1a80000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,87],⟨[0,1,2],[]⟩⟩,[(4007,.height 7),(17363,.height 8),(18459,.vote 4 5),(53493,.vote 5 6),(6678,.slope 7 8)],0x10000001426b5e201000000134f65a4c1000000117006870100000011c34f54010000000f5fe8c6010000000f5fe8c6010000000cfc8238010000000a991baa010000000835b51c0100000005d24e8e010000000a991baa010000000835b51c01000000070401d5010000000835b51c0100000005d24e8e0100000004a09b470100000005d24e8e01000000036ee8000100000004c6cd1c01000000039519d501000000039519d5010000000263668e0100000004c6cd1c01000000039519d5010000000263668e01000000000000000,0x1a80000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,95],⟨[0,1,2],[]⟩⟩,[(3991,.height 7),(17305,.height 8),(18406,.vote 4 5),(53641,.vote 5 6),(6657,.slope 7 8)],0x100000014148b0101000000133e359e81000000116093730100000011b34271010000000f51f9e1010000000f51f9e1010000000cf0b151010000000a8f68c101000000082e20310100000005ccd7a1010000000bc00d0901000000095ec4790100000006fd7be901000000095ec4790100000006fd7be901000000049c33590100000005ccd7a101000000036b8f110100000004c29120010000000391ecd8010000000391ecd80100000002614890010000000391ecd8010000000261489001000000000000000,0x1a80000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,111],⟨[0,1,2],[]⟩⟩,[(8179,.height 7),(15380,.height 8),(10492,.vote 4 5),(50568,.vote 5 6),(11780,.wait 4 5 4),(3601,.slope 7 8)],0x1000000128db9e981000000115c4f9d01000000100b4fa401000000113cb9f0810000000eba4fab010000000bd90714010000000a88071b0100000009370722010000000eae784441000000081b0af0010000000db8c30d010000000c67c314010000000b16c31b0100000008357a840100000006e47a8b0100000005937a92010000000b36726a01000000059381e501000000092597738100000003f2ffeb0100000006e41aab4100000002a1fff20100000006e42cfac100000002a20e980100000002e1489701000000000000000,0x180102000020000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,127],⟨[0,1,2],[]⟩⟩,[(6968,.height 7),(14135,.height 8),(14593,.vote 4 5),(50170,.vote 5 6),(10551,.wait 4 5 4),(3583,.slope 7 8)],0x1000000109ebb8d210000000f8d2e61410000000e5f4939410000000f70d665210000000d316411410000000a9d071501000000096f21ed0100000008413cc5010000000cefab39d10000000731b29c010000000c3119b7410000000b03348f4100000009d54f67410000000740f26b0100000006130d430100000004e5281b010000000a02d43c4100000004e520c80100000007f108db510000000389af7801000000061e0c7441000000025bca5001000000025bbbaa01000000000000000,0x40081000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,175],⟨[0,1,2],[]⟩⟩,[(11640,.height 8),(13659,.vote 4 5),(27920,.vote 5 6),(13707,.vote 6 7),(4734,.wait 4 5 4),(8956,.nested 5 6),(12923,.wait 6 7 6),(6461,.successor 7)],0x10000000bdc941d010000000c2751ee810000000afeffb2e10000000ab441e16100000009d6ad774100000008ae6322c1000000078610e721000000065dbeab81000000065db2a2b1000000040d1a344100000005c9781781000000053553498100000004a12e7b810000000378e4270100000002e4bf590100000002509a8b0100000003dbaae0c100000001bc75bd0100000005357c2aa100000002e4dfe49100000002e4cb3c21000000012858420100000002e4ce7bb100000001285adb4100000001284a5481000000000000000,0x8080080000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,191],⟨[0,1,2],[]⟩⟩,[(11254,.height 8),(18409,.vote 4 5),(37526,.vote 5 6),(14900,.vote 6 7),(3771,.nested 5 6),(9427,.wait 6 7 6),(4714,.successor 7)],0x10000000d69714a210000000de3687a810000000c6d285aa10000000c049d9ee10000000af6e83ac10000000af6e83ac10000000980a81ae1000000080a67fb0100000005d907c8c1000000051de7bb4100000005d90b6881000000051de986410000000462c7a4010000000462c7a40100000003a7a5c1c100000002ec83df8100000002ec83df81000000023163d20100000004df6d7ce100000003a79294110000000231552c01000000017638c80100000001763c7b41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47,239],⟨[0,1,2],[]⟩⟩,[(30042,.height 8),(1190,.vote 4 6),(24524,.vote 5 6),(20111,.wait 4 5 4),(16089,.nested 5 6),(8044,.successor 6)],0x10000001cb55987910000001d802a6bc10000001b0ad1c001000000192721ea51000000175ad0153100000013aac55e0100000011356cb2410000000ec014068100000013aac7bcc100000009d56658810000001895b002c1000000162050040100000013aaf005410000000ec03c4f010000000c4adc504100000009d57c51810000001063bc2b6100000007601a7e0100000010a7c2b86100000007600bd8010000000c4acc0cd100000004eabc540100000004eab3b641000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,47,255],⟨[0,1,2],[]⟩⟩,[(22335,.height 8),(38607,.vote 4 5),(39058,.vote 5 6)],0x100000018f618420100000018f6184201000000167715d501000000167715d50100000013f813680100000013f8136801000000117910fb010000000efa0e8e010000000c7b0c210100000009fc09b40100000013f8136801000000117910fb010000000efa0e8e010000000efa0e8e010000000c7b0c210100000009fc09b40100000009fc09b401000000077d07470100000009fc09b401000000077d074701000000077d07470100000004fe04da01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,3],⟨[0,1,2],[]⟩⟩,[(16058,.height 8),(27038,.vote 5 6),(10043,.vote 6 7),(31346,.vote 7 8),(5800,.wait 6 7 6),(9715,.nested 7 8)],0x10000001247ccfac100000011e3bd41c1000000104e3cfb01000000102f1ba5010000000e2dc34fc10000001078c4b9810000000ee34472c10000000cc2cac78100000009eccff9410000000881d7710100000009506daa710000000881cdb3410000000716d52b0100000007f6d44ec10000000716d52b0100000005abdca2c100000005abdca2c10000000440e41a81000000038b72a401000000016af30a010000000a7b9443c100000009377dc90100000009185c730100000007cc7da2c10000000881fec5c10000000716fe9f8100000004f67d56410000000440fe5301000000038b7b104100000002d5fc0d0100000002d5fc0d0100000002207d09c100000002207d09c1000000016afe0681000000016b024601000000000000000,0x7000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,5],⟨[0,1,2],[]⟩⟩,[(15016,.height 8),(31789,.vote 5 6),(14132,.vote 6 7),(24555,.vote 7 8),(5423,.wait 6 7 6),(9084,.nested 7 8)],0x10000001075bd50f1000000113c8ebac10000000f3f6b4ba10000000ea05d5d610000000d4247dc810000000fe92032c10000000debfcc3a10000000beed95481000000094800fe4100000007f4927641000000094805b80100000007f497300100000006a128a80100000007f497300100000006a128a801000000054dba2001000000054dba200100000003fa4b980100000003508e6bd100000001536e880100000009f1aecec1000000089e42a3a1000000074ad678810000000947f78ac100000007f48b5fa100000006a11f348100000004a3fe224100000003fa46de4100000003fa4b9801000000035094540100000002a6dd1001000000035094540100000002a6dd100100000001fd25cc0100000001fd25cc0100000001536e8801000000015369ce41000000000000000,0x1c00000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,7],⟨[0,1,2],[]⟩⟩,[(12202,.height 8),(37143,.vote 5 6),(18190,.vote 6 7),(20677,.vote 7 8),(4407,.wait 6 7 6),(7382,.nested 7 8)],0x10000000d600f56310000000d9806e9410000000c63e5faa10000000be2a4f7610000000ac62b5b010000000c8435c7c10000000b5014d92100000009b25a3981000000078ab61bc10000000676e4fa410000000713e759e10000000676e31f81000000056311fe01000000060d496e81000000056311fe01000000044f40dc81000000044f40dc81000000033b6fbb0100000002b18891510000000113cd78010000000700e2a2a100000005ed0ebf010000000676f83d21000000056324598100000003c566f7c1000000033b7c924100000002b193fb810000000227a996010000000227a99601000000019dbf3081000000019dbf30810000000113d4cb010000000113d2fc41000000000000000,0x1c0301000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,11],⟨[0,1,2],[]⟩⟩,[(9451,.height 8),(7016,.vote 4 5),(39762,.vote 5 6),(20128,.vote 6 7),(14512,.vote 7 8),(3413,.wait 6 7 6),(5718,.nested 7 8)],0x10000000ba5b5e4c10000000b4b787f610000000a6cea35c10000000b1e63f58100000009f04191610000000988eb82c100000008715d8c610000000782b58e8100000005d7734b410000000501cdb0c100000005dee361410000000533e45b010000000501d6a281000000048724b90100000003da65170100000003568b6d8100000003568b6d810000000280e5d301000000021605187100000000d59a9e01000000069aed6b6100000005d7985641000000042c4b168100000002ebd622410000000280fdd6c10000000216397981000000014088e281000000014088e28100000000d5b0970100000000d59ca8c1000000000000000,0x2000e22101000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,15],⟨[0,1,2],[]⟩⟩,[(9084,.height 8),(7855,.vote 4 5),(41830,.vote 5 6),(20554,.vote 6 7),(11901,.vote 7 8),(3281,.wait 6 7 6),(5495,.nested 7 8)],0x10000000b31ec7d810000000af308ffc10000000a251196010000000a73d47e2100000009a00b0541000000092a221581000000081d6ecba10000000738092701000000059d5b5f0100000004d00748c100000005a6259f8100000005001f2e8100000004d001ad41000000045a18bd8100000003b4124c8100000003355980c100000003355980c10000000268056a81000000020164abb100000000cd5d3e01000000059d38cf410000000402942f0100000002ce9506010000000267ef8ec100000002013b54410000000133f065c10000000133f065c100000000cd4aee8100000000cd59b1c1000000000000000,0x1601d944010000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,21],⟨[0,1,2],[]⟩⟩,[(5496,.height 8),(11192,.vote 4 5),(40220,.vote 5 6),(21821,.vote 6 7),(17914,.vote 7 8),(1263,.both 6 7),(2095,.nested 7 8)],0x1000000071754f011000000072784c501000000068020ec31000000067353123100000005d8bd136100000005f6b531e10000000547d351710000000498f17101000000037f5d31d1000000033b2db0210000000450f3693100000003d059f691000000034fc083f1000000036db8a27100000002e5a12831000000025d89adf1000000023f918f7100000001d81a1ce100000001543c2af100000000c29b56010000000229ac83e100000001dc184e71000000018e84190100000000f35bae2100000000c498f571000000009dcf263100000000770556f10000000052e370e1000000004d94cc61000000000000000,0x1e98607cf991de20a00d1c40407080006000e1000000006000000600000040400000000000000010002000000000000000000000000000000000000080c0000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,23],⟨[0,1,2],[]⟩⟩,[(5283,.height 8),(11091,.vote 4 5),(39855,.vote 5 6),(22143,.vote 6 7),(18787,.vote 7 8),(1069,.both 6 7),(1773,.nested 7 8)],0x100000006d933263100000006da37c541000000064729ad91000000063c537f9100000005a76d202100000005a76d2021000000051ab643510000000474a27b010000000374415e7100000003287aea61000000043d14acd100000003cadba5b1000000034bf428d1000000034bf428d100000002e0125c91000000025ad3a4d1000000024176b95100000001d7d466a1000000014c2c464100000000c8d804010000000192ea31510000000151426b0100000000cdf2de6100000000858a50910000000064b79ad10000000046245ea10000000041aa2121000000000000000,0x7b38f9f391df105001b1c60301c3000060384000008c0000046000000080c0000000000000000203000000000000000000000000000000000080c0000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,31],⟨[0,1,2],[]⟩⟩,[(3110,.height 8),(46879,.vote 0 1),(2824,.vote 4 5),(25066,.vote 5 6),(11873,.vote 6 7),(8179,.vote 7 8),(778,.both 6 7),(1291,.nested 7 8)],0x100000003f3dfe48100000003d6d21d91000000038fa2e1c100000003a27ea4a1000000034b2724c10000000341eb408100000002e74e1c610000000295ecdc8100000001f056bca100000001ce3acbc10000000246ca4d91000000020c8094a100000001d30464e100000001c9c880a10000000187106ca1000000014d943ce1000000013b1c746100000001034316c100000000bdd78ad1000000006815820100000000f596d4810000000095fa45c100000000495e77e100000000331812c1000000002fca2041000000000000000,0xf5e00f9c1de4140036300e397000f1e3f9f389d8e00e3c502071e2040000000000008800000000000079e00f9c4df1811638073c502071e3650600c003008c0001c7b0c01803006000200038f30c0180300030003000180000180000000000000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,47],⟨[0,1,2],[3]⟩⟩,[(18274,.vote 4 5),(34325,.vote 5 6),(12664,.vote 6 7),(8699,.vote 7 8),(325,.successor 1),(4723,.wait 6 7 6),(7912,.nested 7 8),(13078,.late 3 9)],0x10000000fb6ea7cc10000000e889993810000000e56b97b610000000e629174210000000cf91413c10000000c3959c0810000000b63a4722100000009f3664c81000000081559ac4100000006edb8854100000006734dc98100000006d53abc01000000060b625f01000000054ba80bc10000000509bfc801000000042d4ead01000000049e7d49010000000376dc220100000002e300e391000000012799d401000000040abf46410000000376eb094100000001bb7cb7010000000127a87a0100000001279a1541000000000000000,0x2000004000020000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,47],⟨[0,1,2,3],[5]⟩⟩,[(24504,.vote 4 5),(32266,.vote 5 6),(12151,.vote 6 7),(7048,.vote 7 8),(4414,.wait 6 7 6),(7394,.nested 7 8),(12222,.late 5 9)],0x10000000ef2bd80010000000d89386dc10000000cb5a934010000000c1fb35b810000000c1fb35b810000000ab62e4941000000094ca93701000000078de5640100000006799f12810000000764ddf98100000006857a798100000005a616f98100000005a616f98100000004c6b3798100000003e74ff9810000000451159c81000000033ccf4b0100000002b2a73fa1000000011442a80100000003c6fc1801000000033cd71a81000000019e6ef881000000011449fb010000000114432481000000000000000,0x20420000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,47],⟨[0,1,2,3,5],[7]⟩⟩,[(16485,.vote 4 5),(38134,.vote 5 6),(16849,.vote 6 7),(7980,.vote 7 8),(256,.successor 1),(3728,.wait 6 7 6),(6245,.nested 7 8),(10323,.late 7 9)],0x10000000b518626010000000abc222de10000000a3d790f0100000009a61e72e100000008fd79f80100000007dac6e10100000006616edbc1000000057814b30100000005176b9a810000000564d299c100000004c56f60c1000000042e14c4a100000003fa1a27c1000000034c10eec100000003a566ce4100000002bc0ca581000000024757140100000000e95854010000000330b9b5c100000002bc0bb701000000015e09fc4100000000e95bfd8100000000e953bc01000000000000000,0x4000000800000100000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,47],⟨[0,1,2,3,5,7],[11]⟩⟩,[(9410,.vote 3 4),(10150,.vote 4 5),(38553,.vote 5 6),(20164,.vote 6 7),(11489,.vote 7 8),(1691,.both 6 7),(2804,.nested 7 8),(5739,.late 11 9)],0x1000000067d27d57100000005dc84756100000005583181b100000004dc8d2651000000048d04718100000003bab831d1000000033d846da100000003d9be4e4100000003920984d100000003029ff1f1000000027e4cfe4100000002369834d1000000021aff11f100000002431b9ff100000001becb39e10000000153c4615100000000a7f12a01000000016eec1ed10000000145b0efa1000000009f40b6f1000000006ee8e5e10000000067df23e1000000000000000,0x34fb60500d7e20138006016401b720c81600b00004c00000e000000,11⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,47],⟨[0,1,2,3,5,7,11],[15]⟩⟩,[(6335,.vote 3 4),(9095,.vote 4 5),(40248,.vote 5 6),(21415,.vote 6 7),(12696,.vote 7 8),(1614,.both 6 7),(2678,.nested 7 8),(5919,.late 15 9)],0x100000006166851c1000000058deee6d1000000050eafcac100000004bcee7d0100000003e79863a1000000036374a8410000000420dcb0f100000003d32fbc410000000337d5d2e100000002af5c67f10000000261af73410000000241804ce10000000267cf6de100000001dce1f7c10000000163bdddf100000000b9739601000000015e83d6a1000000013719e64100000000982e76e10000000069facbc10000000063244ec1000000000000000,0x1a7ed8500d7f1009c000c0362106dc83205802c00013800000,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,47],⟨[0,1,2,3,5,7,11,15],[21]⟩⟩,[(2159,.height 8),(4032,.vote 0 1),(14468,.vote 4 5),(35962,.vote 5 6),(22819,.vote 6 7),(17706,.vote 7 8),(99,.both 6 7),(678,.nested 7 8),(2078,.late 21 9)],0x100000004a53c1461000000042bce11f100000003b2600f8100000002fa3f205100000002bf840aa100000003dd844811000000036f1ced610000000300b592b10000000320a69ff100000002aa4301f10000000233df63f1000000021da13fb100000001c28a85e100000000d7cf5bc100000000cba5ca0100000000317add51000000005c92aca1000000002082c6b1000000002b3ef1e1000000000614c8e1000000000000000,0x7ef76debf9ff3ff9fff3fff3fff9fffcffff3ffff8fffb9f67466ed0e7cfe7fcffcfffff1ffc712819ffffe3e087f091bf73fcf89bd817ff3f73d89bfc07dc00bff9fb9ec4df701fb8007ee00002,36⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,47],⟨[0,1,2,3,5,7,11,15,21],[]⟩⟩,[(2050,.height 8),(60398,.vote 0 1),(18881,.vote 5 6),(10979,.vote 6 7),(7392,.vote 7 8),(5,.both 6 7),(294,.nested 7 8)],0x10000000207417f9100000001cc9828810000000193d9c2b10000000157457a6100000001c62a6cb1000000018bd542110000000151acf3d1000000018b21d09100000001509fc99100000001161dc291000000011a526b9100000000ddb8c121000000006517e84100000000647aa80100000000342c76b10000000029d58261000000001f1fc7910000000014c3712100000000004ea021000000000000000,0xfefbb4fff8fb0000000fd3c4ded7ffc70c3c217fc07ffe7ffe7ff29bffee40,22⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,3],⟨[0,1,2],[]⟩⟩,[(17639,.height 9),(7457,.vote 5 6),(12598,.vote 7 8),(36237,.vote 8 9),(5331,.wait 6 7 6),(8930,.nested 7 8),(11808,.nested 8 9)],0x100000014801623a100000013c1869cb1000000124d2bbe81000000121cad66910000000fdddedf3100000011be08ad81000000102de022510000000db7f039e10000000ce29786e10000000b13f13dd10000000da64bcb810000000cafbbad810000000afb2419810000000c06d17d810000000afb24198100000009468c858100000009468c858100000007d1d44301000000068431c29100000003e8e6780100000005dd7bb66100000003422ac0c10000000342227911000000014da70a010000000d54ff6ca10000000bc8e88c810000000b986a34910000000a006f32310000000a5070755100000008815411e100000007abfb5ee10000000684289ad100000006d24c008100000005c487f18100000005c487f18100000004b6c3e28100000004b6c3e28100000003e8df25010000000342102991000000014d98640100000003422ba0d1000000014dae5d01000000014da7bd41000000000000000,0x7140000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,5],⟨[0,1,2],[]⟩⟩,[(15152,.height 9),(16841,.vote 5 6),(4546,.vote 6 7),(11447,.vote 7 8),(29622,.vote 8 9),(4579,.wait 6 7 6),(7670,.nested 7 8),(10143,.nested 8 9)],0x100000012b0816701000000137c1d1df10000001175c6571100000010af5270510000000f52a817310000001175c657110000000f6f6f90310000000d6918c9510000000b93a130610000000a473bc4910000000c5cf6b6810000000ae5eb5c41000000096ee002010000000ae5eb5c41000000096ee0020100000007f7d4a7c100000007f7d4a7c100000006b7a57e010000000599089231000000035bd668810000000598fad69100000002cc81e74100000002cc821711000000011e9e06010000000cd6da2a010000000b5fd2662100000009e8caa2410000000bdcb039110000000a65a8753100000008eea0b15100000006fabb1a81000000065c12af9100000006c3e0988100000005dc24414100000004f467ea0100000005dc24414100000004f467ea01000000040cab92c1000000040cab92c1000000035bcb6c0100000002cc7d8331000000011e9a5c81000000035bc43f41000000011e96b301000000011e96d941000000000000000,0x78e4000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,7],⟨[0,1,2],[]⟩⟩,[(11186,.height 9),(28944,.vote 5 6),(13197,.vote 6 7),(9986,.vote 7 8),(20156,.vote 8 9),(3381,.wait 6 7 6),(5663,.nested 7 8),(7488,.nested 8 9)],0x10000000e3d4013110000000e6eb682810000000d5b29f3210000000cdde680610000000bdc7f83c10000000dd35dd5410000000cbfd145e10000000b4126d68100000008df2aa5010000000843d1f7c100000008a7e98f41000000080b8eb44100000006f6b23d4100000007a070d44100000006f6b23d4100000005e1d5c64100000005e1d5c64100000004f57a92810000000421f1d271000000027abf1e010000000421fafa310000000210fc3a2100000002110353f100000000d399ec0100000008658e6b210000000750b0f1c1000000083402b3e1000000071f253a810000000526f5ff0100000004f56a47c100000004535a0e4100000003a84a8d4100000003a84a8d4100000002fd3b0c4100000002fd3b0c41000000027aacce810000000210f1047100000000d38b4601000000027ac875c100000000d396428100000000d39bf0c1000000000000000,0x3a72000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,11],⟨[0,1,2],[]⟩⟩,[(8421,.height 9),(37065,.vote 5 6),(19003,.vote 6 7),(9164,.vote 7 8),(13924,.vote 8 9),(2621,.both 6 7),(4194,.nested 7 8),(5607,.nested 8 9)],0x10000000ab5f475a10000000aafae817100000009b93e4be100000009fe6dd14100000008eae8cf910000000a4c2a88610000000955ba52d1000000088764d68100000006add2f1f1000000064a4ef8e1000000064e811fb100000005af3fc691000000053ec845910000000594834b1100000004ee92d3110000000470bd14510000000470bd145100000003c6344b2100000003251eb88100000001e31918810000000325163e3100000001928e62a10000000192853ae100000000a104b401000000063851994100000005754ef19100000005624d528100000003d93dc7f100000003c63c28e100000002bab57591000000023d2c9e51000000023d2c9e5100000001e3262f21000000019292f68100000000a10fb08100000001e30d176100000000a106ce2100000000a0ff7b21000000000000000,0x302d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,15],⟨[0,1,2],[]⟩⟩,[(8076,.height 9),(1447,.vote 4 5),(37659,.vote 5 6),(19901,.vote 6 7),(8984,.vote 7 8),(12019,.vote 8 9),(2514,.both 6 7),(4023,.nested 7 8),(5377,.nested 8 9)],0x10000000aae840d110000000abbbb74a100000009cf63b40100000009c4d0fac1000000090981882100000009e021388100000008f3c977e1000000082de74c010000000667b46e6100000006084ca141000000062b4f7f01000000059cf0a8610000000545c9dde10000000559e6cae100000004bac57ce1000000044219c3a1000000044219c3a1000000039e9292c100000003041ee27100000001cf45698100000003043ffd7100000001822204b10000000182144911000000009a70220100000005b818cd210000000529b6a20100000003b0bbd561000000039e8c194100000002dc0955e10000000225914ca10000000225914ca100000001cf422cc10000000182068d71000000009a65258100000001cf5ca8c1000000009a77e1c1000000009a6ce541000000000000000,0x195a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,21],⟨[0,1,2],[]⟩⟩,[(5931,.height 9),(4236,.vote 4 5),(38734,.vote 5 6),(20161,.vote 6 7),(12600,.vote 7 8),(9589,.vote 8 9),(1846,.both 6 7),(2954,.nested 7 8),(3949,.nested 8 9)],0x1000000085b6912310000000857436fc100000007b78bc40100000007afc840410000000709fa1121000000079569c84100000006cb993fa10000000601c8b7010000000443427f61000000046e27a5c100000004cc00b24100000004674e3161000000040a5ba3210000000442d94ea100000003b1bb09e100000003209cc52100000002e81f19a100000002a88131c100000002370cc09100000001543f458100000002370ecd91000000011b8a5271000000011b812ab1000000007169340100000004ecf29041000000045bd6a1a100000003cabab30100000002a882d5c100000002447fe4a100000001ec1639e10000000193ac8f2100000001544595c1000000011b85be9100000000716cdd8100000001543c3d4100000000716bdac100000000716487c1000000000000000,0x19f1ecc00240023900403481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,23],⟨[0,1,2],[]⟩⟩,[(5683,.height 9),(6192,.vote 4 5),(39017,.vote 5 6),(20435,.vote 6 7),(12106,.vote 7 8),(8184,.vote 8 9),(1769,.both 6 7),(2831,.nested 7 8),(3784,.nested 8 9)],0x1000000085b0cbcb10000000824f682f100000007a42c622100000007acf4c2d1000000070e158821000000070e1588210000000682d666d100000005c175d9810000000415958a31000000043eb4bee100000004bf033f91000000045c909c9100000003df0d439100000003df0d4391000000038a22fb9100000002ff17479100000002c8f5db91000000028c039921000000021f4f4ec10000000145fc2601000000021f6b8f91000000010fb59561000000010fa7d9c1000000006ca96201000000042d32cbd100000003a226ef81000000028c0f36e100000001d77d73910000000182c670910000000146077321000000010fa7d9c1000000006ca9620100000001461310e1000000006cb4af21000000006ca9b2a1000000000000000,0x10000119766004c0011900402902000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,31],⟨[0,1,2],[]⟩⟩,[(5015,.height 9),(9545,.vote 4 5),(38186,.vote 5 6),(20750,.vote 6 7),(11488,.vote 7 8),(7617,.vote 8 9),(1561,.both 6 7),(2498,.nested 7 8),(3339,.nested 8 9)],0x10000000740e0bae1000000074771658100000006b4ae1b3100000006c5ff54d10000000639ccb5210000000621ead0e1000000058f2786910000000514462081000000039ab5043100000003befbc361000000041857bbd100000003b585e1d1000000036a95ec110000000352b407d100000002efe22dd100000002a4f2381100000002752e6f91000000023f64c8a100000001df7872e1000000011fb0ae8100000001df8593d100000000efc53a8100000000efbc12c1000000005fe6c8010000000334c43881000000023f60a36100000001554a7c11000000011fb070a100000000efb77ee1000000005fe31e81000000011fb747e1000000005fea33a1000000005fe2e0a1000000000000000,0x31c02d3372004a00a20188010044080100000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,47],⟨[0,1,2],[]⟩⟩,[(4709,.height 9),(15374,.vote 4 5),(37028,.vote 5 6),(19348,.vote 6 7),(10756,.vote 7 8),(5838,.vote 8 9),(1466,.both 6 7),(2346,.nested 7 8),(3135,.nested 8 9)],0x100000006b81b5c6100000006bf4ccf0100000006357ddee1000000062f537ca100000005abaeeec100000005abaeeec10000000521dffea10000000498110e8100000003bc1170a10000000384732e4100000003c1e3e76100000003651b76610000000308530561000000030853056100000002ab8a9461000000024ec22361000000027b9ad9e1000000021c42e64100000001c237c171000000010e1f9c8100000001c257d5f100000000e12e329100000000e1250ad1000000005a10a4010000000226c68ea1000000021c309e410000000140609be1000000010e10fa4100000000e10e27710000000059fe5481000000010e35a0c1000000005a145141000000005a0cfe41000000000000000,0x12004e5480318050800400884944011804401001441c64020000023071900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,63],⟨[0,1,2],[]⟩⟩,[(3821,.height 9),(14626,.vote 4 5),(36905,.vote 5 6),(19920,.vote 6 7),(11904,.vote 7 8),(8082,.vote 8 9),(1000,.both 6 7),(1601,.nested 7 8),(2140,.nested 8 9)],0x100000005892a3081000000058e124b01000000051ea61f81000000051a71768100000004af39f40100000004af39f401000000043fcdc88100000003d0619d0100000002eba9fa4100000002f1894601000000034fa81f4100000002fef2804100000002ae3ce14100000002ae3ce141000000025d874241000000020cd1a341000000020cd1a34100000001d8f85281000000018a11f54100000000fdd47801000000015ec2ec0100000000c51b4a2100000000c50466c100000000603006010000000170c92e0100000000b8684081000000009999e641000000003d746c0100000000b86bea01000000003d7f6881000000003d6d1901000000000000000,0x1e41e67bdcc1eecc60e5b4764462160050c01080001c8f276c3b518f1a1b80082723e4eec3aa8c786c3440190280000391f27761d5a31f0d86880320500000400000098000000000000004c4000000000000000000004e20000000000000000000000000000000000000027104000000000000000000000000000000000000000000000000000000000000000000000000004e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,69],⟨[0,1,2],[]⟩⟩,[(408,.height 7),(17042,.height 9),(70051,.vote 5 6),(3720,.nested 7 8),(8779,.slope 8 9)],0x10000000c7ec09d810000000c7ec09d810000000a8b80ff810000000a8b80ff8100000008984161810000000a8beb33010000000898ab950100000006a56bf70100000004b1c2258100000003918b300100000005d309528100000004cc31b98100000003c55a208100000004cc31b98100000003c55a208100000002be82878100000002be82878100000001a4a4538100000000b1119700ffffffff33ec59010000000514f46f0100000003b8cacb8100000002c5380f0100000001d8d00a0100000006d462ab8100000005cd8b128100000004c6b3798100000005cd8b128100000004c6b3798100000003bfdbe08100000003bfdbe08100000002d39fcd8100000001217a720100000001216bcc01000000000000000,0x3ec1e61d000c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,71],⟨[0,1,2],[]⟩⟩,[(459,.height 7),(16887,.height 9),(70411,.vote 5 6),(3626,.nested 7 8),(8617,.slope 8 9)],0x10000000c74f990410000000c74f990410000000a84b3aa410000000a84b3aa4100000008946dc4410000000a8a6aad81000000089a24c78100000006a9dee18100000004b3e1f841000000039812548100000006bb37304100000004caf14a4100000003c746ae4100000005b78c944100000003c746ae4100000002c39c124100000002c39c124100000001add53b4100000000bf1dc800ffffffff43b75101000000050ffb3d8100000003b489514100000002c5d1de0100000001d936940100000005bb11754100000004b766d94100000004b766d94100000003b3bc3d4100000003b3bc3d4100000002ca0108c1000000011d965a01000000011d9dad01000000000000000,0x7d83cc3a00180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,79],⟨[0,1,2],[]⟩⟩,[(551,.height 8),(15226,.height 9),(69907,.vote 5 6),(2320,.vote 6 7),(485,.vote 7 8),(3711,.nested 7 8),(7800,.slope 8 9)],0x10000000b7cbfb9e10000000b7cbfb9e100000009b95d86e100000009b95d86e100000007f5fb53e10000000a6bece44100000008a88ab14100000006e5287e41000000046f36ede1000000039c4046c1000000072185ade1000000055e237ae1000000039ac147e100000006329920e1000000046f36ede100000002abd4bae100000002abd4bae1000000019ae583a100000000b9564a00ffffffff6020440100000004db8a8ec1000000035ef02ba1000000027d60f20100000001a8eb4c01000000046fc969e10000000380dcdce10000000380dcdce100000002ac7b5b21000000010980c00100000001096e7081000000000000000,0x7d83cc0f40838607000208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,85],⟨[0,1,2],[]⟩⟩,[(646,.height 8),(15585,.height 9),(72457,.vote 5 6),(212,.vote 7 8),(3614,.nested 7 8),(7486,.slope 8 9)],0x10000000c0aa6ef810000000c0aa6ef810000000a3a478a810000000a3a478a810000000869e825810000000a3a478a810000000869e82581000000069988c0810000000564a1298100000003ae0b54810000000671baeec100000005891262c100000004a069d6c100000004a15b89c100000003b8b2fdc100000002d00a71c1000000039459924100000001ddd39bc1000000010e912300ffffffffa597780100000004d55bea8100000003866703c100000002b7248b0100000001cf6db201000000052f7e41c10000000446d5b5c1000000035e2d29c1000000028f5e0c41000000010285a40100000001027e5101000000000000000,0xfb07981ec083860700080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,87],⟨[0,1,2],[]⟩⟩,[(676,.height 8),(15484,.height 9),(72657,.vote 5 6),(220,.vote 7 8),(3581,.nested 7 8),(7382,.slope 8 9)],0x10000000c077f70c10000000c077f70c10000000a392810c10000000a392810c1000000086ad0b0c10000000a392810c1000000086ad0b0c1000000069c7950c100000005674ce0c100000003b2a85c410000000756a895a100000005885135a100000004a1c6a7a100000005885135a100000003b9f9d5a100000002d36f47a10000000398d4ba2100000001e41a5be10000000117d62f00ffffffffaff2d60100000004d2221c410000000383aaa2e100000002b766760100000001cf99a401000000043d4bffa10000000356c171a10000000289d3e56100000001002d0e010000000100221181000000000000000,0x3ec1e643d81070c0e00100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,95],⟨[0,1,2],[]⟩⟩,[(1527,.height 8),(12979,.height 9),(69701,.vote 5 6),(5148,.vote 6 7),(1165,.vote 7 8),(3387,.nested 7 8),(6093,.slope 8 9)],0x10000000c096f4a410000000c096f4a410000000a6a6a2c410000000a6a6a2c4100000008cb650e410000000abc2738c1000000091d221ac1000000077e1cfcc1000000058d5ad241000000044012c0c10000000804dbebe10000000665d6cde100000004c6d1afe10000000665d6cde100000004c6d1afe10000000327cc91e1000000039810cde100000002114578210000000144f47a010000000006d67d0100000004acac4441000000031b58b421000000024f07b601000000018a05240100000003515ea8e1000000028f95e52100000000f236d60100000000f241d281000000000000000,0xfb0f3076041e8c0e0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,111],⟨[0,1,2],[]⟩⟩,[(1640,.height 8),(8332,.height 9),(9552,.vote 4 5),(56487,.vote 5 6),(14302,.vote 6 7),(2067,.vote 7 8),(2849,.nested 7 8),(4771,.slope 8 9)],0x100000009f08c1d2100000009a035b52100000008c73ad52100000008d33f012100000007b5f1e52100000007b5f1e5210000000698a4c921000000057b57ad2100000003a6a653210000000340bd752100000006b5009cc100000005b14d27210000000494000b210000000494000b210000000376b2ef21000000025965d3210000000230a5640100000001507963e10000000084b1ba00ffffffffb8e75101000000032f157fc100000001fd6c4ae10000000131a4a10100000000cbc3160100000002f93e3c2100000002563357e100000000cbd1bc0100000000cbc6bf81000000000000000,0x7dd64e0d821a0100008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,127],⟨[0,1,2],[]⟩⟩,[(2134,.height 8),(7378,.height 9),(8726,.vote 4 5),(57289,.vote 5 6),(15166,.vote 6 7),(2607,.vote 7 8),(2718,.nested 7 8),(3981,.slope 8 9)],0x100000009d9431d8100000009845c7f0100000008b2a24f8100000008c91f258100000007b8fb2d8100000007b8fb2d8100000006a8d735810000000598b33d81000000046b660fc100000003786b4d81000000067accb5c100000005a912864100000004af6b644100000004af6b6441000000039f476c41000000028f237441000000028f2374410000000192704ac100000000d0066501000000000da5a701000000030995478100000001e5fb02c10000000123911d0100000000c260be010000000247298d0100000000c260be0100000000c2681101000000000000000,0x3eeda9e9b020d00c000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,191],⟨[0,1,2],[]⟩⟩,[(1317,.height 8),(3016,.height 9),(4346,.vote 0 1),(16111,.vote 4 5),(43084,.vote 5 6),(26487,.vote 6 7),(4412,.vote 7 8),(1227,.both 6 7)],0x10000000571bdbb110000000577c2f84100000004f936995100000004f40d8971000000047aaa3a61000000047aaa3a6100000003fc1ddb71000000037d917c8100000002d1982cd1000000028078bea10000000337f386f100000002df1680f10000000286397af10000000286397af1000000022d5c74f100000001d47f6ef100000001d47f6ef1000000017e36f0e100000001e4f58fd10000000135eb99810000000178b6c5a100000000c1d0f5e10000000135eefa5100000000ac93b00100000000bc695bd1000000004b5bfe01000000004b5eb1e1000000000000000,0x9a92c500c11180a48402090822000484488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,255],⟨[0,1,2],[]⟩⟩,[(10139,.height 9),(11331,.vote 4 5),(64389,.vote 5 6),(4580,.vote 6 7),(4884,.vote 7 8),(4678,.slope 8 9)],0x10000000a87d3d6010000000a58e29fc10000000965bf95010000000965bf95010000000843ab54010000000843ab5401000000072197130100000005ff82d201000000049bea1b0100000003bb5a500100000007502cbbc1000000065d09b101000000053af57001000000053af570010000000418e12f0100000002f6ccee0100000002f6ccee0100000001d4b8ad0100000001d4b8ad0100000000b2a46c01000000030d33cb0100000001d4b8ad0100000001d4b8ad0100000001387b1e01000000010bad6401000000000000000,0xfbb4f74d51080034040020000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,63,319],⟨[0,1,2],[]⟩⟩,[(13984,.height 9),(28104,.vote 5 6),(9680,.vote 6 7),(25857,.vote 7 8),(6679,.wait 6 7 6),(11188,.nested 7 8),(4509,.successor 8)],0x10000000f9457fbf10000000fc1275cc10000000e1f24efa10000000dfb4bd5610000000c7d22828100000011609fccd10000000fbe9d5fb10000000db7d0716100000009391da8410000000ad89618510000000868170f01000000079717a40100000006c6183901000000079717a40100000006c618390100000005f518ce0100000005f518ce0100000005f520210100000005c423a16100000002b113cf0100000008c55da9d100000004b045498100000004b03bf3d1000000021e29f20100000004e620fc4100000001a20d7c0100000001a2060441000000000000000,0x6a000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,383],⟨[0,1,2],[]⟩⟩,[(16373,.height 9),(69593,.vote 5 6),(9356,.nested 7 8),(4678,.successor 8)],0x100000010fdc1990100000010fdc199010000000f29522a010000000f29522a010000000d54e2bb010000000f29522a010000000d54e2bb010000000b80734c010000000b80734c010000000a74c5e8010000000f3fa09d010000000d6b312e010000000b96c1bf010000000d6b312e010000000b96c1bf0100000009c252500100000009c252500100000008b6a4ec01000000053a62f40100000003ebca370100000008b6a4ec010000000688fbb10100000003ebca3701000000029d317a01000000029d317a01000000000000000,0x88c00000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,447],⟨[0,1,2],[]⟩⟩,[(10997,.height 9),(31274,.vote 5 6),(12647,.vote 6 7),(39830,.vote 7 8),(5252,.wait 6 7 6)],0x10000000d2e1176410000000d514ded010000000c08954e810000000bec64ef810000000abfdcb0010000000cacf04a010000000b6437ab810000000a1b7f0d01000000082e6b7301000000078a0dd001000000078a131f0100000006e5b57c01000000064157d90100000006e5b57c01000000064157d901000000059cfa3601000000059cfa360100000004f89c9301000000066eb2898100000003afe14d010000000514ccf20100000002835bb50100000004ad748a41000000027540de010000000148b5f701000000000000000,0x24000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,63,511],⟨[0,1,2],[]⟩⟩,[(15352,.height 9),(78097,.vote 5 6),(6551,.vote 7 8)],0x100000011283e100100000011283e10010000000f7104a8010000000f7104a8010000000db9cb40010000000f7104a8010000000db9cb40010000000c0291d8010000000b647bdf8100000009ad4277810000000ed2eeaf810000000d1bb547810000000b647bdf810000000d1bb547810000000b647bdf8100000009ad42778100000009ad42778100000007f6090f8100000006dce5a0010000000525ac380100000006dce5a0010000000525ac38010000000525ac3801000000036e72d001000000000000000,0x10000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,69],⟨[0,1,2],[]⟩⟩,[(13428,.height 7),(14843,.height 8),(71021,.vote 5 6),(708,.slope 7 8)],0x100000017b2416d0100000017b2416d0100000014896a700100000014896a7001000000116093730100000014896a700100000011609373010000000e37bc76010000000d7e5515010000000a665cf1010000000f67012e010000000dd29206010000000c3e22de010000000dd29206010000000c3e22de010000000a449f3f010000000a449f3f0100000007b3759a8100000004bd377f010000000328cfaa01000000097a9af00100000007e62bc8010000000651bca00100000007e62bc8010000000651bca00100000004bd4d780100000004bd4d78010000000328de5001000000000000000,0x3d30000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,71],⟨[0,1,2],[]⟩⟩,[(13180,.height 7),(14830,.height 8),(71164,.vote 5 6),(825,.slope 7 8)],0x1000000177a4b4101000000177a4b41010000001458ebe3010000001458ebe30100000011378c85010000001458ebe30100000011378c85010000000e162d27010000000d559b0e810000000a47e7170100000010c1881e010000000da028c0010000000c0f7911010000000f30d86f010000000c0f7911010000000a20904a010000000a20904a0100000007986c378100000004b20f0d0100000003215f5e0100000007d36e6b010000000642bebc010000000642bebc0100000004b20f0d0100000004b20f0d0100000003215f5e01000000000000000,0x3d30000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,79],⟨[0,1,2],[]⟩⟩,[(7442,.height 7),(19140,.height 8),(67568,.vote 5 6),(5849,.slope 7 8)],0x100000015fbb07a0100000015fbb07a0100000013032c180100000013032c1801000000100aa7b601000000134f5c7d010000001056d81b010000000d5e53b9010000000a199ef201000000089d5cc1010000000e8e6585010000000b95e12301000000089d5cc1010000000d122354010000000a199ef20100000007211a900100000007211a900100000005a4d85f010000000474c6930100000002f884620100000005f108c4010000000474c693010000000474c6930100000002f8846201000000000000000,0xe00000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,63,85],⟨[0,1,2],[]⟩⟩,[(7419,.height 7),(19124,.height 8),(67604,.vote 5 6),(5852,.slope 7 8)],0x1000000163f8d8601000000163f8d8601000000134826c901000000134826c9010000001050c00c01000000134826c9010000001050c00c010000000d59594f010000000b8fd7ba01000000089870fd010000000d0b801c010000000b8fd067010000000a1420b2010000000a14195f01000000089869aa01000000071cb9f501000000089870fd0100000005a10a4001000000047325180100000002f76e1001000000076a6e890100000005eebed40100000004730f1f0100000002f75f6a01000000000000000,0xe0000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,87],⟨[0,1,2],[]⟩⟩,[(7376,.height 7),(19094,.height 8),(67671,.vote 5 6),(5859,.slope 7 8)],0x1000000162fd88701000000162fd88701000000133a887501000000133a8875010000001045386301000000133a88750100000010453863010000000d4fe851010000000b846d5d01000000088f1d4b010000000e79bd6f010000000b846d5d010000000a09c554010000000b846d5d01000000088f1d4b010000000714754201000000088f1d4b010000000599cd3901000000046ff81b0100000002f550120100000005eaa02401000000046ff81b0100000002f5501201000000000000000,0x1c0000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,95],⟨[0,1,2],[]⟩⟩,[(7039,.height 7),(18858,.height 8),(68194,.vote 5 6),(5910,.slope 7 8)],0x100000015b4d9b60100000015b4d9b60100000012cfee6b0100000012cfee6b010000000feb03200100000012cfee6b010000000feb0320010000000d0617d5010000000b2b312001000000084645d5010000000f8295ba010000000c9daa6f0100000009b8bf24010000000c9daa6f0100000009b8bf240100000006d3d3d901000000084645d50100000005615a8a01000000045755f40100000002e4e3f80100000004576bed0100000002e4f29e01000000000000000,0x380000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,111],⟨[0,1,2],[]⟩⟩,[(4039,.height 7),(19302,.height 8),(69027,.vote 5 6),(7632,.slope 7 8)],0x100000011e880d00100000011e880d0010000000f4cb639010000000f4cb639010000000cb0eba201000000109a97db010000000dfecd44010000000b6302ad010000000779567401000000062b6d7f010000000cb0eba2010000000a15210b0100000007795674010000000b6302ad0100000008c7381601000000062b6d7f0100000004dd8bdd01000000038fa2e80100000003e9a4e601000000029bc3440100000003e9badf01000000029bd1ea01000000000000000,0x38040000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,127],⟨[0,1,2],[]⟩⟩,[(3628,.height 7),(20223,.height 8),(67852,.vote 5 6),(8297,.slope 7 8)],0x1000000135a84ef01000000135a84ef0100000010b022fe0100000010b022fe010000000e05c10d0100000010b022fe010000000e05c10d010000000b5b5f1c0100000008b0fd2b0100000006069b3a010000000e05c10d010000000b5b5f1c0100000008b0fd2b010000000b5b5f1c0100000008b0fd2b0100000006069b3a0100000006069b3a01000000035c39490100000003ff9de60100000002aa69440100000002aa5a9e01000000000000000,0x1808000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,191],⟨[0,1,2],[]⟩⟩,[(7997,.height 8),(9214,.vote 4 5),(50863,.vote 5 6),(28107,.vote 6 7),(3819,.wait 6 7 6)],0x100000009344ec9e10000000922e349e1000000085d2d46610000000848ade121000000076e21ccc1000000076e21ccc1000000067f16532100000005900ad98100000004297c7c4100000003b1f3e641000000042987e10100000003b1ff4b01000000033a76b501000000033a76b50100000002c2ee1f01000000024b658901000000024b65890100000001d3dcf3010000000366c4aa9100000001c9978e0100000000ef05c741000000000000000,0x30020000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,63,255],⟨[0,1,2],[]⟩⟩,[(25206,.height 8),(74794,.vote 5 6)],0x1000000195a585201000000195a5852010000001689321001000000168932100100000013b80bce01000000168932100100000013b80bce0100000010e6e58c010000000e15bf4a010000000b4499080100000013b80bce0100000010e6e58c010000000e15bf4a0100000010e6e58c010000000e15bf4a010000000b449908010000000b44990801000000087372c601000000087372c60100000005a24c8401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,69],⟨[0,1,2],[]⟩⟩,[(29113,.height 7),(10736,.wait 4 5 4),(44415,.nested 5 6),(15736,.successor 6)],0x100000015ff19eae10000001dc6dbd001000000176939dfc1000000112fd1f541000000110b97ef8100000015ce32f80100000010c08999c10000000bb2e03b810000000450540f0100000001978d7f01000000263139dfb10000001e7487844100000016a49837010000001cfd4b1301000000167d5457c10000000ffd5d9c810000000704b99c8100000002fd7026010000001be4ce0d01000000159396d2c10000000f425f98810000001404faa1010000000f03bbf8c10000000a027d5081000000029ff12401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,71],⟨[0,1,2],[]⟩⟩,[(40334,.height 7),(5887,.vote 5 6),(17926,.nested 4 6),(17926,.nested 5 6),(17926,.successor 6)],0x100000022dbfff20100000028b1b98fa1000000223993de010000001d0cabd7810000001b8c01b8810000001b8c0562010000001689d6db810000001187a8550100000010b1f1a38100000007834b4801000000223987a9010000001b8bf4e7410000001689cbdf0100000015b41db90100000010b1ef32810000000c857450410000000c85745041000000050232300100000010b1e436010000000c856b28810000000783404b8100000005022add0100000005022add01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,79],⟨[0,1,2],[]⟩⟩,[(40805,.height 7),(4787,.vote 5 6),(18136,.nested 4 6),(18136,.nested 5 6),(18136,.successor 6)],0x1000000234432c001000000292b6c0a81000000229fea99010000001d637d2f010000001bde5c7c010000001bde55290100000016cd2c680100000011bc03a70100000010e3dabd010000000799b22501000000247b9a7a010000001dc4dc3f2100000016cd42610100000016cd37648100000011bc0ea3810000000caae5e2810000000caae5e2810000000511216e010000000caaf8320100000005113014010000000511301401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,5,85],⟨[0,1,2],[]⟩⟩,[(26963,.height 7),(13110,.wait 4 5 4),(43253,.nested 5 6),(16674,.successor 6)],0x10000001564e906010000001ccd173bf100000016ff8edf81000000109e325b0100000010d060cd0100000013b75c06010000000f189afd410000000a79d9f4810000000486d75981000000013c57e3010000002366690df10000001c7d7e4e810000001532edd90100000019354b7501000000137b2809410000000dc1049d8100000006a7a31f81000000024cbdc601000000124f1223010000000dbb4d9a410000000927891181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,87],⟨[0,1,2],[]⟩⟩,[(26904,.height 7),(13071,.wait 4 5 4),(43274,.nested 5 6),(16752,.successor 6)],0x1000000155afc0ab10000001ccd5dcb5100000016fe7a91e10000001097a4497100000010cdc9cf1100000013ba9056010000000f1a000b810000000a796fc101000000048040764100000001384f2c01000000234f91a5510000001c6928cde10000001520f26d1100000019253e9201000000136d28a9810000000db512c10100000006996ffe410000000244e6f0010000000dc0e75181000000092b44e101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,95],⟨[0,1,2],[]⟩⟩,[(26568,.height 7),(12848,.wait 4 5 4),(43390,.nested 5 6),(17194,.successor 6)],0x100000015227cd3c10000001cceb0d36100000016f82c2c8100000010725669c100000010bef9604100000013ccb3e4010000000f21e587810000000a77172b01000000045ae43e0100000001217a720100000022cd57eb610000001bf546a68100000014ba873c4100000018c9ce5e01000000131d7363810000000d711869010000000648b4420100000002186274010000000940538101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,111],⟨[0,1,2],[]⟩⟩,[(25009,.height 7),(7954,.vote 5 6),(9423,.wait 4 5 4),(41141,.nested 5 6),(16474,.successor 6)],0x100000013397567110000001af2a62ec10000001510427be10000000ee281dc210000000f2ddec90100000013f5c978010000000f3a4798410000000a7ec5b88100000003691763410000000107c1f9010000001f9c01c5e100000018cf36c00100000011e805e121000000178bd5000100000011e5ebcd410000000c40029a810000000543ad145100000001e8606a01000000024dc3a641000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,127],⟨[0,1,2],[]⟩⟩,[(25837,.height 7),(11901,.wait 4 5 4),(43883,.nested 5 6),(18380,.successor 6)],0x1000000148cbdaeb10000001cfcf45c8100000016c50b00a10000000ff5b41f61000000107a2bb90100000014423bc8010000000f6bca27c10000000a9558878100000003e46d29c100000000e875470100000020e4cbd5810000001a21f0b16100000012f8ad4611000000175e48d80100000011bc0ccec10000000c19d0c5810000000568e567c100000001aab16601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,7,3],⟨[0,1,2],[]⟩⟩,[(10035,.height 7),(39993,.vote 0 1),(18676,.vote 5 6),(16321,.vote 6 7),(114,.successor 3),(3101,.both 4 5),(5053,.nested 5 6),(6706,.nested 6 7)],0x100000008d1288ec1000000084132c8a100000007b077a031000000076dd72ed100000006533799310000000603c1e8110000000594be1b510000000476fd14a100000003b876ff21000000023b7d45010000000417b697710000000359330ca1000000027afacb8100000001dc3acc4100000001dc36386100000000be7ca6010000000577f7a3c100000004b68508310000000473e496d100000003b883543100000002fa09d651000000023b8722a100000001dc3f602100000000be83f901000000027af91d3100000001dc3965b1000000011dbfe7d100000000be7f30a100000000be7b8721000000000000000,0x728100001000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,7,5],⟨[0,1,2],[]⟩⟩,[(5103,.height 7),(54969,.vote 0 1),(18156,.vote 5 6),(15757,.vote 6 7),(46,.successor 3),(1246,.both 4 5),(2030,.nested 5 6),(2694,.nested 6 7)],0x100000004707684010000000490386701000000040c12812100000003cabeb0e100000003611789a100000003865aca610000000314925f6100000002831af9c10000000217f26931000000016038750100000001f18fbbd100000001b4558ec1000000014929bae1000000010bf0cab1000000010bf9f2710000000089d816010000000223ec040100000001e4b22921000000017ea33ca1000000015efa726100000001321e126100000000e592b7c100000000bf563231000000004c88490100000000ff194e2100000000bf4e86210000000072c95be1000000004c8225c1000000004c8978c1000000000000000,0x3cd147001ec3c03c0002000000003b43007000060000060000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,7,7],⟨[0,1,2],[]⟩⟩,[(5695,.height 7),(62891,.vote 0 1),(13970,.vote 5 6),(8847,.vote 6 7),(24,.successor 3),(654,.both 4 5),(2925,.nested 5 6),(3831,.nested 6 7),(1162,.slope 4 5)],0x1000000044767f981000000046251aa7100000003ef048f110000000388e016510000000319b32f11000000035de641e1000000031fedffe1000000027ff179410000000215481f91000000013ff6668100000001fd526581000000016f1a183100000001638f0341000000010aab8f51000000010aa6fb71000000006aa8b001000000024461cf1100000001a464c71100000001aa9f97e1000000013ff76941000000010aa26791000000006aa5068100000001047190810000000099c70bc100000000a00307a1000000006aad5c41000000006aa9b2c1000000000000000,0x1da1803d0e00f43080003b418070018003000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,3,5,15,7,11],⟨[0,1,2],[]⟩⟩,[(5362,.height 7),(63760,.vote 0 1),(577,.vote 3 4),(14507,.vote 5 6),(8937,.vote 6 7),(2185,.nested 5 6),(3307,.both 6 7),(1365,.slope 4 5)],0x100000003daaeb6f100000003e27f2451000000035fabcb0100000003406a158100000002b6a27a410000000352a442f100000002f6de78a10000000274e2b6e1000000020c029c0100000001551a2ba1000000018812e3010000000106179a3100000001610554010000000106179a31000000010600b6d100000000837f0de100000001326dde0100000000ea65c9b100000000ea658d4100000000c344f951000000004e1c0fe100000000271fde81000000004e2d6d81000000004e1b1e01000000000000000,0xe658c3c381e8e20003ceb0e0784203b40007b4000,9⟩,
  ⟨⟨[0,0,1,3,5,15,7,15],⟨[0,1,2],[]⟩⟩,[(4850,.height 7),(62709,.vote 0 1),(445,.vote 3 4),(15678,.vote 5 6),(11079,.vote 6 7),(1669,.nested 5 6),(2526,.both 6 7),(1043,.slope 4 5)],0x100000003b135c46100000003b9d5b1710000000340531591000000031dd3615100000002a9a097d100000003365b4ee100000002daafdc010000000261d4874100000001fc301fd1000000015ade94410000000176fd8eb100000000fe1fbe5100000001592665b100000000fe1fbe5100000000fe1b2a71000000008f9a9cc100000000b303733100000000b304b10100000000952d97f1000000003ba95ac1000000001ddad281000000003bb1fb81000000003bae5201000000000000000,0x7b98c1e1c0f30e1000079eb4703d1080f758000f76c2000,10⟩,
  ⟨⟨[0,0,1,3,5,15,7,21],⟨[0,1,2],[]⟩⟩,[(2465,.height 7),(49094,.vote 0 1),(19035,.vote 3 4),(9074,.vote 4 5),(11645,.vote 5 6),(8227,.vote 6 7),(148,.nested 5 6),(311,.both 6 7)],0x100000002f7df2c9100000002fb4c01f100000002b67c39a1000000026ad2c691000000022602fe410000000223e5004100000001de6dcc41000000019589c2e1000000013f6bcb110000000103c1b0210000000159d61eb100000000d3ff6cb10000000097067a610000000091bb7f6100000000b98885b1000000007c8f93610000000031a6b2c1000000002a774871000000001fdb08c1000000000aa28961000000000fe0f101000000000a95f601000000000000000,0x7ef81ecc807c00019d5b9206c9800000003ff01ee9cc000003da730766450307470000003c07bb4f200000f769e60f69c8b20c1da701000000fbdd3c00003b4e000669c00000cd38000000600000,21⟩,
  ⟨⟨[0,0,1,3,5,15,7,23],⟨[0,1,2],[]⟩⟩,[(2713,.height 7),(51238,.vote 0 1),(16382,.vote 3 4),(7997,.vote 4 5),(12616,.vote 5 6),(8299,.vote 6 7),(244,.nested 5 6),(511,.both 6 7)],0x1000000033bab601100000003414f1a7100000002f6825ca100000002a06e2a110000000255a16c41000000024ffdb1e10000000206440a4100000001b4c07be1000000014d800a910000000111b95f21000000017927f13100000000e9b44f3100000000abc7776100000000a30d946100000000be12e03100000000802608610000000045beecf100000000344e62c100000000116d4e61000000001a2da901000000001173c601000000000000000,0x3d990001900100000007ba730000ecc800e9800001eed3c80007b4e400769c000007bb4f0000769c006a700001a3800030000,10⟩,
  ⟨⟨[0,0,1,3,5,15,7,31],⟨[0,1,2],[]⟩⟩,[(4113,.height 7),(59403,.vote 0 1),(829,.vote 4 5),(20622,.vote 5 6),(14267,.vote 6 7),(248,.nested 5 6),(519,.both 6 7)],0x1000000041ebe44210000000415fe79c100000003a900490100000003ad783351000000033aa92f01000000038edf7c31000000031c1077e100000002a49ddae10000000214e81e1100000001b15b0e2100000001d19b68b10000000161e9a8b10000000161e9a8b100000000f34f4d610000000135911eb100000000cfd5456100000000351e0ac10000000011b083610000000011bd0401000000000000000,0x74c0c0781c0790e0140000001da70380f0301e041803009000003b4e0603810600804800001769c0830000000000480000000007000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,3,5,15,7,47],⟨[0,1,2],[3]⟩⟩,[(29820,.vote 0 1),(2443,.vote 4 5),(35490,.vote 5 6),(17060,.vote 6 7),(110,.successor 3),(2993,.both 4 5),(2993,.both 6 7),(9090,.late 3 8)],0x100000008d4a1dec10000000754ab3d7100000007da01806100000008102a5a91000000072220890100000005cbac2e9100000005b266fd2100000004fa863c21000000055345f621000000038ac526e10000000338584a4100000002dc63eeb100000001c896fea1000000016ca2d97100000002a9a2fb11000000016975f7a100000001cb9f0b1100000000b7d937a100000000b7d937a1000000000000000,0x300808003000002010100060000000000,8⟩,
  ⟨⟨[0,0,1,3,5,15,7,47],⟨[0,1,2,3],[5]⟩⟩,[(38080,.vote 0 1),(3697,.vote 4 5),(30563,.vote 5 6),(14511,.vote 6 7),(95,.successor 3),(2592,.both 4 5),(2592,.both 6 7),(7871,.late 5 8)],0x1000000074aebe00100000006cc64c80100000006825e8d61000000062d3c5401000000057da3520100000004eec5ec01000000044f95f801000000049c762501000000031127100100000002c9aefd01000000027a224301000000018b479501000000013bb35b01000000024e3b12810000000138f7ce01000000018e0aa201000000009f377401000000009f377401000000000000000,0x180400200000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,7,47],⟨[0,1,2,3,5],[]⟩⟩,[(916,.height 6),(1739,.height 7),(63520,.vote 0 1),(11345,.vote 3 4),(3626,.vote 4 5),(12317,.vote 5 6),(5652,.vote 6 7),(31,.successor 3),(854,.both 4 5)],0x1000000029eea0b0100000002491c27810000000201a0df4100000001cb54a3e10000000198b0c5e100000001644c6fc1000000017bdb15b100000000fb6d3c010000000137ffb80100000000cf20844100000000806566e10000000066360cc100000000bdf49531000000006381a20100000000831700b1000000003469f8010000000034753bc1000000000000000,0x180c0603010001e0000,10⟩,
  ⟨⟨[0,0,1,3,5,15,7,63],⟨[0,1,2],[3]⟩⟩,[(40784,.vote 0 1),(3930,.vote 4 5),(28835,.vote 5 6),(20827,.vote 6 7),(44,.wait 6 7 6),(5581,.late 3 8)],0x1000000062203b811000000058eec9d81000000056c04bd01000000059b22cb8100000004fb948f0100000004a58e8a21000000045bc9dd8100000003bbff2c01000000031ad3fc01000000027c69c9010000000388832d01000000031812ff010000000279a8cc0100000001db3e990100000001db3e9901000000013cd466010000000002c0fd01000000000000000,0x6a020000000500881000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,7,63],⟨[0,1,2,3],[5]⟩⟩,[(56467,.vote 0 1),(1294,.vote 4 5),(23676,.vote 5 6),(8797,.vote 6 7),(3157,.wait 6 7 6),(6610,.late 5 8)],0x10000000628024c8100000005735e1be100000004fcd1946100000004adc82081000000055627278100000004a182f6e100000003dbecfb8100000002b38b8bc10000000250c104c10000000212fa2d0100000001c2b26b01000000018b2a1c0100000001285f950100000001285f950100000000c5950e0100000000c596e8c1000000000000000,0xc800000000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,7,63],⟨[0,1,2,3,5],[]⟩⟩,[(1407,.height 6),(1407,.height 7),(72723,.vote 0 1),(8993,.vote 3 4),(1288,.vote 4 5),(10594,.vote 5 6),(3588,.vote 6 7)],0x10000000279dc1101000000026ad6da01000000021a548001000000023390760100000001e30e1c0100000001928bc2010000000119c83b0100000000f1870e010000000119c83b0100000000c945e10100000000a104b4010000000078c387010000000078c387010000000050825a010000000050825a01000000000000000,0xc408080403000,10⟩,
  ⟨⟨[0,0,1,3,5,15,7,71],⟨[0,1,2],[]⟩⟩,[(4021,.height 4),(36191,.height 7),(11533,.vote 5 6),(16085,.gap 4 6),(16085,.nested 5 6),(16085,.successor 6)],0x1000000205b6eb7410000001d36194f810000001eb59a30c10000001af6dba72100000018b7a0bde100000014392657810000001439282c410000000fbaacdb810000000efaea480100000006bdb63a0100000018b7a726810000001439282c410000000efaf0fec10000000b3c3449e10000000b3c2fb601000000047e797c010000000efaf0fec10000000b3c3449e100000006bdbbb841000000047e7d2581000000047e797c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,7,79],⟨[0,1,2],[]⟩⟩,[(3149,.height 4),(36901,.height 7),(9547,.vote 5 6),(451,.successor 1),(17102,.gap 4 6),(16200,.nested 5 6),(16651,.successor 6)],0x10000002053c431010000001d5ecc03010000001ecfdbfe010000001b0e94588100000018e500098100000014514fa5010000001444686c010000000fd78002010000000f1677810100000006ca124a010000001a978bef01000000145e4cd7010000000fd78002010000000b50c926010000000b50db75810000000486b6dc010000000b50db75810000000486b6dc010000000486c58201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,3,5,15,7,87],⟨[0,1,2],[]⟩⟩,[(41732,.height 7),(22498,.vote 5 6),(23847,.nested 5 6),(11923,.successor 6)],0x100000022faad27e100000023fa85110100000021503e97410000001d50def2c10000001aa698790100000020a5b117810000001dfb6a9dc10000001751c47f810000000d534c3c8100000009fe7843010000001cdf44eac100000016359815c1000000163596dd4100000010a8319b2100000009fe86e90100000006a9af460100000009fe816ac100000006a9ab9c81000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,3,5,15,7,95],⟨[0,1,2],[]⟩⟩,[(41540,.height 7),(22855,.vote 5 6),(23737,.nested 5 6),(11868,.successor 6)],0x100000022d17c1ca100000023d025e6010000002129016cc10000001d2e5a47410000001a8735ce01000000207f3d57810000001dd818de4100000017364d3f810000000d439e908100000009f2b602010000001d2e6e0dc1000000161b6ba5410000001736624e2100000010948f5c6100000009f2c4a80100000006a1d8700100000006a1cd7381000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,3,5,15,7,111],⟨[0,1,2],[]⟩⟩,[(31140,.height 7),(27340,.vote 5 6),(20760,.gap 4 6),(10380,.successor 6),(10380,.slope 1 2)],0x100000016bcb1a80100000019856e980100000017337bd00100000013b88fa40100000013b88fa401000000103da378010000000debb0b0010000000b99bde8010000000f77a7e00100000006f5d85801000000128f9640010000000f77a7e0010000000947cb200100000006f5d858010000000b99bde80100000004a3e5900100000004a3e59001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,7,127],⟨[0,1,2],[]⟩⟩,[(33394,.height 7),(66606,.vote 5 6)],0x10000001ddb47b0010000001ddb47b0010000001a1fdeba010000001a1fdeba01000000166475c4010000001a1fdeba01000000166475c40100000012a90cce010000000eeda3d8010000000b323ae20100000012a90cce010000000eeda3d8010000000eeda3d8010000000b323ae2010000000b323ae2010000000776d1ec01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,3,5,15,11,3],⟨[0,1,2],[]⟩⟩,[(11894,.height 7),(36076,.vote 0 1),(2716,.vote 4 5),(12095,.vote 5 6),(15456,.vote 6 7),(4216,.nested 0 1),(3703,.both 4 5),(5924,.nested 5 6),(7919,.nested 6 7)],0x10000000abf41bec100000007ccd645110000000906e238d100000009a98a67110000000801cfba310000000605ecb1b1000000064575f3f10000000554a1c2610000000471403d5100000002aa56f481000000057c0fd67100000004712670a1000000023891a8b10000000238a3f83100000000e3738a010000000682c8d561000000056f5da8d1000000061bbc3f1100000004e5bb573100000003296190f100000002aa47246100000002389f645100000000e36fe081000000036e8dc7c100000002aa44d02100000000e367636100000000e3760961000000000000000,0x1804000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,11,5],⟨[0,1,2],[]⟩⟩,[(5032,.height 7),(57071,.vote 0 1),(11149,.vote 5 6),(22759,.vote 6 7),(1271,.nested 5 6),(1924,.both 6 7),(794,.slope 4 5)],0x10000000411ae0d21000000041539e901000000038136b1c10000000393653c4100000002fa567f0100000003a3a4c301000000032658f9c100000002b630350100000002299f2d8100000001a152998100000001a39721c1000000012142dac10000000114e287810000000114cc8e8100000000b9eed68100000000e959c92100000000b24dfd2100000000886535a100000000bbe96901000000009b950b01000000008863b18100000000719cbaa1000000002d74ec810000000016c26a81000000002d79d881000000002d6edc01000000000000000,0xf000000303798840060200400002000000000071bb42004008071e0000038ba8000000000,9⟩,
  ⟨⟨[0,0,1,3,5,15,11,7],⟨[0,1,2],[]⟩⟩,[(5758,.height 7),(62244,.vote 0 1),(584,.vote 3 4),(9158,.vote 5 6),(15817,.vote 6 7),(2051,.nested 5 6),(3105,.both 6 7),(1282,.slope 4 5)],0x10000000458b88261000000045162c34100000003b32d6d1100000003d0846991000000031d1c115100000003b5980091000000033c10506100000002caac9aa10000000253918f9100000001931926e100000001b87b50910000000129c236210000000129c236210000000129c6ca0100000000a4dd55a1000000011fb8169100000000dc1565a100000000fb09a4b100000000dc1499c100000000b768398100000000495e7ba10000000024a9fc81000000004957a28100000000495b4c01000000000000000,0x17200c18000006d908040033000068000,7⟩,
  ⟨⟨[0,0,1,3,5,15,11,11],⟨[0,1,2],[]⟩⟩,[(6682,.height 7),(63848,.vote 0 1),(952,.vote 3 4),(10386,.vote 5 6),(8187,.vote 6 7),(3400,.nested 5 6),(4420,.nested 6 7),(2125,.slope 4 5)],0x100000004942ce7810000000478357b0100000003b9090d010000000428e6bf010000000331cb780100000003bde62b01000000033b85b40100000002f1141601000000027390bd01000000017c75760100000001ddddfc010000000139c85e810000000139c85e810000000139c85e8100000000816ec40100000002232baf01000000016cc7ca01000000016cc7ca01000000012ffbd301000000007997ee0100000000b663e501000000003ccbf701000000007997ee01000000007997ee01000000000000000,0x1ca23a712000f688c00c003000,8⟩,
  ⟨⟨[0,0,1,3,5,15,11,15],⟨[0,1,2],[]⟩⟩,[(5680,.height 7),(62614,.vote 0 1),(469,.vote 3 4),(13289,.vote 5 6),(12773,.vote 6 7),(1649,.nested 5 6),(2496,.both 6 7),(1030,.slope 4 5)],0x10000000482a4ff21000000047a1f74c100000003d79de4c100000003f9b40e41000000034b67158100000003e6c7bac10000000361be1cc100000002f2ff3f81000000026d262e0100000001bc56820100000001cb706621000000013a9eb6610000000136b45f0100000001368fc00100000000c0aff80100000000b0f1030100000000b0ef57810000000093601381000000003af69201000000001d8a4181000000003b023381000000003aefe401000000000000000,0x3a8871871838180007b31838402005ee622004002002,9⟩,
  ⟨⟨[0,0,1,3,5,15,11,21],⟨[0,1,2],[5]⟩⟩,[(185,.height 6),(66987,.vote 0 1),(214,.vote 4 5),(11586,.vote 5 6),(8042,.vote 6 7),(100,.successor 4),(2070,.nested 5 6),(4165,.both 6 7),(6652,.late 5 8)],0x100000004d1b6f161000000054ce5cbc100000004866db0c1000000044995b16100000003d78603510000000505c50031000000043c439821000000038a529da1000000020916cc3100000001c82ef261000000021fb7724100000001f7a521410000000179b32d6100000000e1149011000000009a1a1c21000000029d5c8fb10000000220e835b100000001bc0449410000000093faba2100000000940ed501000000000000000,0x192000610400000c80040090048026a0001002,7⟩,
  ⟨⟨[0,0,1,3,5,15,11,21],⟨[0,1,2,5],[]⟩⟩,[(1736,.height 6),(964,.height 7),(73007,.vote 0 1),(11115,.vote 3 4),(1573,.vote 4 5),(5251,.vote 5 6),(5583,.vote 6 7),(771,.nested 5 6)],0x1000000028564a461000000023563614100000002264e99e100000001d38b77a100000001e00b3c410000000192cbd841000000014b10328100000000c11e7a0100000000a589ee010000000113c27b8100000000dc9b38410000000089e228210000000052bda4010000000037291801000000010366dc4100000000d1bc044100000000a594ea81000000003737be010000000037256e81000000000000000,0x421081ff6980000007ec0007cc2006618030c18716680,14⟩,
  ⟨⟨[0,0,1,3,5,15,11,23],⟨[0,1,2],[3]⟩⟩,[(37270,.vote 0 1),(3784,.vote 4 5),(23568,.vote 5 6),(23580,.vote 6 7),(1069,.nested 5 6),(2240,.both 6 7),(8488,.late 3 8)],0x1000000087a1610c100000007b5caea91000000076e7db20100000007b8b9f4a100000006b986bae10000000688f96cc1000000061d5017c100000005321d858100000003ceeb7e01000000032a4b5a0100000003b51ea88100000002dc21f3c10000000207db1b01000000021cfb0401000000016eef280100000001190b0bc100000000e5500d81000000004c6d0a01000000004c75f981000000000000000,0x9004000000006304060000000d3020200120009000800,7⟩,
  ⟨⟨[0,0,1,3,5,15,11,23],⟨[0,1,2,3],[5]⟩⟩,[(66526,.vote 0 1),(11658,.vote 5 6),(6731,.vote 6 7),(150,.successor 4),(2342,.nested 5 6),(4908,.both 6 7),(7685,.late 5 8)],0x100000005e7a26881000000050779278100000004bee7df210000000442625ac1000000058b6a2e4100000004be28510100000003f754a881000000024beaf04100000001fd63868100000002596d80210000000230a40d8100000001a7173e2100000000fcf6d2c100000000aaf5b1810000000267cc63c100000001f673940100000000a778238100000000a7834d01000000000000000,0x48040000240000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,3,5,15,11,23],⟨[0,1,2,3,5],[]⟩⟩,[(2534,.height 6),(1408,.height 7),(77012,.vote 0 1),(7764,.vote 3 4),(5867,.vote 5 6),(4290,.vote 6 7),(1126,.nested 5 6)],0x10000000274617a8100000002847d0381000000020ba72d0100000002bce10c81000000024c18fa8100000001e35ead010000000119fb800100000000f1b30001000000015d105a01000000010c83038100000000c96158410000000078d98001000000005091000100000001321d7a8100000000f1abad010000000050910001000000005089ad01000000000000000,0x6203081830820,8⟩,
  ⟨⟨[0,0,1,3,5,15,11,31],⟨[0,1,2],[3]⟩⟩,[(40897,.vote 0 1),(2458,.vote 4 5),(24145,.vote 5 6),(18311,.vote 6 7),(1410,.nested 5 6),(2955,.both 6 7),(9823,.late 3 8)],0x10000000974aa62c100000008a83d65210000000848a548d10000000888661691000000075f0fbc21000000077357ce6100000006f14c160100000005eec59a61000000044185cdd1000000038fab5da10000000446bf50f1000000034fd3a571000000025f1ebde10000000253b2f7f100000001956affe1000000012e849ac10000000064d55de10000000064d9df01000000000000000,0x640400000d300800006980000000100,7⟩,
  ⟨⟨[0,0,1,3,5,15,11,31],⟨[0,1,2,3],[5]⟩⟩,[(66663,.vote 0 1),(11697,.vote 5 6),(5298,.vote 6 7),(195,.successor 4),(2537,.nested 5 6),(5317,.both 6 7),(8293,.late 5 8)],0x10000000663c62a010000000570ee32010000000520f3aec1000000049b69e9d100000005e7ab274100000004fffba1410000000440ce1821000000027b129a3100000002206b12610000000287b16ce1000000025cdf490100000001c5b0b481000000011031261100000000b57de8210000000220545fc100000000b56f422100000000b575db81000000000000000,0x90800120000,5⟩,
  ⟨⟨[0,0,1,3,5,15,11,31],⟨[0,1,2,3,5],[]⟩⟩,[(2750,.height 6),(1528,.height 7),(78090,.vote 0 1),(7470,.vote 3 4),(5586,.vote 5 6),(3355,.vote 6 7),(1222,.nested 5 6)],0x100000002a9f06a8100000002bb6b8381000000023848f50100000002f89e0481000000027e390281000000020c918d01000000013203d80100000001064c7001000000017ad18a01000000012366638100000000da8be041000000008326380100000000576ed0010000000106451d0100000000576ed0010000000057677d01000000000000000,0x320c3000,7⟩,
  ⟨⟨[0,0,1,3,5,15,11,47],⟨[0,1,2],[5]⟩⟩,[(62240,.vote 0 1),(2581,.vote 3 4),(16997,.vote 5 6),(9060,.vote 6 7),(657,.both 4 5),(1644,.both 6 7),(5761,.late 5 8),(1060,.slope 4 5)],0x100000004f053ef110000000560bef97100000004ba8a77a1000000044c97367100000003ffa09cb1000000041d9a9d1100000003a9e77911000000033b0b07a1000000035ab89ba10000000249f75a810000000184b37b71000000016a3ae971000000010556706100000001ad60796100000000f27da58100000000fc7e7de10000000064fc0f81000000006502bba1000000000000000,0x8080001800080001000000000400000002,7⟩,
  ⟨⟨[0,0,1,3,5,15,11,47],⟨[0,1,2,5],[]⟩⟩,[(905,.height 6),(1295,.height 7),(73878,.vote 0 1),(16409,.vote 3 4),(2197,.vote 4 5),(3007,.vote 5 6),(1077,.vote 6 7),(843,.both 4 5),(390,.successor 5)],0x1000000024c476dc1000000021f95d78100000001ce64ddc1000000019e27a7a10000000143949ff1000000011cc1a8f10000000102dcf3e10000000102eb74d1000000009b5a820100000000cb78afc100000000b51fe4a1000000004d9e06e10000000081755dd10000000033c8d6010000000081755dd10000000033c8d6010000000033c841e1000000000000000,0x100000000000ff000,12⟩,
  ⟨⟨[0,0,1,3,5,15,11,63],⟨[0,1,2],[5]⟩⟩,[(65527,.vote 0 1),(420,.vote 4 5),(16497,.vote 5 6),(8090,.vote 6 7),(2506,.wait 6 7 6),(6377,.late 5 8),(582,.slope 2 3)],0x1000000052a5da1a1000000059934cb4100000004f368f24100000004e17129610000000464fd72010000000506683a4100000004609c614100000003d230e10100000002c6988a810000000257d87d8100000001fb0e08a100000001cd067601000000014c402701000000014c40270100000000dd801a01000000009cd84981000000000000000,0x1008010002000000010000,6⟩,
  ⟨⟨[0,0,1,3,5,15,11,63],⟨[0,1,2,5],[]⟩⟩,[(1562,.height 6),(1562,.height 7),(77344,.vote 0 1),(10398,.vote 3 4),(6212,.vote 5 6),(2921,.vote 6 7)],0x1000000029e5672010000000244f596010000000244f5960100000001eb94ba010000000271a60401000000021845280100000001bee44c010000000138d30201000000010c22940100000000df72260100000000b2c1b8010000000086114a010000000086114a01000000005960dc01000000005960dc01000000000000000,0x12000200,6⟩,
  ⟨⟨[0,0,1,3,5,15,11,75],⟨[0,1,2],[]⟩⟩,[(3579,.height 4),(32214,.height 7),(21254,.vote 5 6),(14318,.gap 4 6),(14318,.nested 5 6),(14318,.successor 6)],0x10000001a003dcd8100000018003442810000001600320a810000001c005f26410000001600462ec100000010001cbc810000000e001a84810000000e002581010000000d557a1901000000060006a80100000017806599f100000012004ae6810000000a00268f410000000a001d678100000004000470010000000e004f9e410000000a0038dec100000004001a69010000000400131601000000000000000,0xc0000,5⟩,
  ⟨⟨[0,0,1,3,5,15,11,79],⟨[0,1,2],[]⟩⟩,[(3536,.height 4),(31821,.height 7),(22215,.vote 5 6),(14143,.gap 4 6),(14143,.nested 5 6),(14143,.successor 6)],0x100000019af23794100000017b5569c4100000015bb9112410000001ba8fa686100000015bb9cf9210000000fce31ce410000000dd46c44410000000dd471c2810000000d2be5910100000005ed509e0100000017b575bd0100000011c8184dc100000009e0e96da100000009e0ee018100000003f38b140100000009e0fbbd2100000003f396108100000003f399ba01000000000000000,0xc0000,5⟩,
  ⟨⟨[0,0,1,3,5,15,11,95],⟨[0,1,2],[]⟩⟩,[(30801,.height 7),(3110,.vote 4 5),(39689,.vote 5 6),(17600,.nested 5 6),(8800,.successor 6)],0x10000001adc2016010000001a1f4c3e0100000016ae12fb0100000019a1625b0100000014b6816801000000169ee92501000000132dafe20100000011361e4f0100000009d5d08c0100000007605c690100000015a820e00100000010bd3fed010000000c4b325f8100000007605c690100000004eae8460100000004ead9a001000000000000000,0x900000,4⟩,
  ⟨⟨[0,0,1,3,5,15,11,111],⟨[0,1,2],[]⟩⟩,[(25433,.height 7),(33654,.vote 5 6),(5529,.successor 3),(15481,.gap 4 6),(4423,.nested 5 6),(9952,.successor 6),(5529,.slope 1 2)],0x1000000138699b94100000013080eb441000000114d23dd0100000010ee35cce10000000eb4c261a10000000c1c65c8410000000a617b8d4100000008a68f7d810000000b88c434010000000530beb1010000000fd17cb3810000000cf9d9ad41000000066d1a3d8100000008a69327010000000375d476010000000375d47601000000000000000,0x10000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,3,5,15,11,127],⟨[0,1,2],[]⟩⟩,[(24489,.height 7),(10514,.vote 4 5),(64998,.vote 5 6)],0x1000000174e0e8c0100000016c6b17881000000145542630100000014eba9ce01000000122f0703010000001328738d01000000106bd0c2010000000daf2df7010000000af28b2c010000000835e861010000000f726438010000000cb5c16d010000000835e861010000000835e861010000000579459601000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,3,5,11,31,63,31,0,0,0,0] [0,0,1,3,5,15,15,0,0,0,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated2) (Vetted.all validated3)) (Vetted.join (Vetted.all validated4) (Vetted.join (Vetted.all validated5) (Vetted.all validated6)))) (Vetted.join (Vetted.join (Vetted.all validated7) (Vetted.join (Vetted.all validated8) (Vetted.all validated9))) (Vetted.join (Vetted.all validated10) (Vetted.join (Vetted.all validated11) (Vetted.all validated12))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated13) (Vetted.join (Vetted.all validated14) (Vetted.all validated15))) (Vetted.join (Vetted.all validated16) (Vetted.join (Vetted.all validated17) (Vetted.all validated18)))) (Vetted.join (Vetted.join (Vetted.all validated19) (Vetted.join (Vetted.all validated20) (Vetted.all validated21))) (Vetted.join (Vetted.all validated22) (Vetted.join (Vetted.all validated23) (Vetted.all validated24)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.all validated26)) (Vetted.join (Vetted.all validated27) (Vetted.join (Vetted.all validated28) (Vetted.all validated29)))) (Vetted.join (Vetted.join (Vetted.all validated30) (Vetted.join (Vetted.all validated31) (Vetted.all validated32))) (Vetted.join (Vetted.all validated33) (Vetted.join (Vetted.all validated34) (Vetted.all validated35))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated36) (Vetted.join (Vetted.all validated37) (Vetted.all validated38))) (Vetted.join (Vetted.all validated39) (Vetted.join (Vetted.all validated40) (Vetted.all validated41)))) (Vetted.join (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44))) (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47)))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,3,5,11,31,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,31,127],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,3,5,11,43],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,11,63],false⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,3,5,15,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,63],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,65],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,67],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,69],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,71],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,75],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,79],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,85],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,87],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,95],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,111],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,1,127],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,3,5,15,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,3],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,3,5,15,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,3,5,15,5,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,11],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,21],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,69],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,71],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,85],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,87],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,5,127],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,3,5,15,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,3,5,15,11],false⟩ [⟨[0],[1]⟩],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve,.reserve],.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,3,5,11,31,63,31,0,0,0,0] [0,0,1,3,5,15,15,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,3,5,11,31,63],⟨[0],[1]⟩⟩,[(87243,.vote 0 1),(702,.vote 6 7),(6027,.late 1 7),(6027,.late 1 8)],0x10000000a09e3c0710000000956d61bc100000008b7412c0100000008a885dd7100000007544244010000000768c5bb01000000060584e801000000074360fa0100000005ea82d8010000000491a4b601000000062e08000100000004d529de01000000037c4bbc0100000002054d33010000000158de22010000000158de2201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,95],⟨[0],[1]⟩⟩,[(46918,.vote 0 1),(12857,.vote 5 6),(13002,.wait 5 6 5),(27224,.late 1 8)],0x100000015b4e556c100000014126d4dc100000012aa02cec1000000141e004cc100000011131dc4c10000000fc204cd810000000e2b1fc38100000012871b42c10000000f7c38bac10000000c943ab981000000096676b00100000007cf91a6010000000638ac9c010000000b946b5fe10000000615c51001000000032dc40981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,31,127],⟨[0],[1]⟩⟩,[(3387,.height 0),(54868,.vote 0 1),(29136,.vote 5 6),(12609,.late 1 8)],0x10000000caeb7ab010000000caeb4c5a10000000b45f898010000000b45f8980100000009dd39850100000009dd39850100000008747a720100000009dd39850100000008747a7201000000070bbb5f01000000070bbb5f0100000005a2fc4c01000000043a3d3901000000043a3d390100000002d17e2601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,11,43],⟨[0],[1]⟩⟩,[(19585,.vote 3 4),(39460,.vote 4 5),(13652,.gap 4 5),(27304,.late 1 7)],0x100000017a0525c810000001566a7300100000013fd2d8f0100000015291e3a0100000011c71276810000000f41de58010000000c34b1e001000000092785680100000007a0ef2c01000000061a58f0010000000dbb481c010000000b7166c201000000061a58f0010000000493c2b401000000030d2c7801000000000000000,0x12200000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,47],⟨[0],[1]⟩⟩,[(22841,.vote 3 4),(42125,.vote 4 5),(11398,.both 4 5),(23635,.late 1 7)],0x100000015c96f9e4100000013b2c574010000001279dea721000000136d235de100000010b0f792010000000ddcd3e3410000000b389ffa41000000083495a7e100000006d67b30e10000000590589cc10000000dd80292d10000000a05ad1ab1000000054867d20100000002bc22a9c1000000000000000,0x12200000000,5⟩,
  ⟨⟨[0,0,1,3,5,11,63],⟨[0],[1]⟩⟩,[(4016,.height 0),(71147,.vote 0 1),(9887,.vote 4 5),(14949,.late 1 7)],0x10000000d054daf010000000d5a2cfba10000000bae784d810000000ada5163c100000009755748010000000a062a7a01000000085714cf81000000085a78bb0100000006aec6fc010000000503153d0100000006aec6fc010000000503153d010000000357637e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,1,1],⟨[0],[]⟩⟩,[(25153,.height 7),(18395,.vote 6 7),(6191,.wait 4 5 4),(27833,.nested 5 6),(22427,.nested 6 7)],0x100000018a33c518100000015cbf40e710000001463ceca71000000148d5803c100000010459bd7a100000010246143610000000bfddfab810000000f5b6e88810000000bd56fe381000000084f713e81000000036e675341000000014373f48100000017bf71add10000001385c27d0100000013af4bb6510000000f6d4de0710000000f4c134c310000000b2b500a910000000e9cfcdf010000000b1cbc9041000000079c7c418100000002a7545ed1000000009bfba4010000001549544b810000001157e4967100000011816dcfc10000000d87af75a10000000d6674e161000000098df11b810000000ceb7ff88100000009b37f2581000000067b7e5281000000019a746741000000000b7cac810000001515a343410000001129f1e47100000011537b1dc10000000d5f7b19e10000000d3e4085a1000000096b7b16010000000cc909f3010000000996c77641000000066484f98100000001837b0e41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,1,2],⟨[0],[]⟩⟩,[(19782,.height 7),(34280,.vote 5 6),(16099,.vote 6 7),(5679,.wait 4 5 4),(9512,.nested 5 6),(14647,.both 6 7)],0x100000013599ab67100000013049b24610000001112ac7061000000109033a0610000000e58b5a0010000000e7578a5d10000000bcd1ba8910000000c413006410000000a69a9934100000008548948e100000006f12652f1000000042a48b4210000000b1703a7b1000000095919ab910000000934ca73a100000007a2c4bd810000000805cc9821000000063f63da7100000005c683556100000004a0b3ab11000000037887c431000000037894678100000001636d91610000000c13774d810000000ad33f623100000008caff5a8100000008e7c2605100000006f11c2bc1000000058daa1671000000042a4094c1000000037894678100000001636d916100000005f73fe56100000004a0b6a66100000004bd79ac3100000003788a40510000000215182b01000000016365720100000001636f8e41000000000000000,0x734000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,1,3],⟨[0],[]⟩⟩,[(19644,.height 7),(34607,.vote 5 6),(16119,.vote 6 7),(5639,.wait 4 5 4),(9446,.nested 5 6),(14545,.both 6 7)],0x100000013370a58f100000012a5741ac100000010f42b50e100000010729db8310000000e3f12c7410000000e5ba06ad10000000bb8015bd10000000c2b5495c10000000a5714c2410000000845a8e92100000006e4afd6e10000000422d136e10000000b0353fe910000000948841c7100000009247623a100000007953b7cd100000007f7818281000000063440ec5100000005bc4a30a100000004988290f10000000372611d41000000037256d3d10000000160f067a10000000abff17e9100000008bb5128c100000008d7decc5100000006e4b7f1210000000583cb57910000000422d7b241000000037256d3d10000000160f067a100000005eca813e100000004987ff1e100000004b50d957100000003725eee1100000002117254810000000160f6e3010000000160eea841000000000000000,0x734000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,3,5,15,1,5],⟨[0],[]⟩⟩,[(19021,.height 7),(36719,.vote 5 6),(15570,.vote 6 7),(5460,.wait 4 5 4),(9146,.nested 5 6),(14084,.both 6 7)],0x1000000129475ee4100000011e49d2641000000102373da01000000102fb988610000000dcb6b4f810000000dabd578810000000b58dfc3810000000c03c8a7810000000a03266a810000000802842d8100000006acb8ec2100000004013fb38100000009aa8337a100000008ffa3522100000008027257e1000000075792726100000007a9e10b810000000601d02bc10000000556fa6581000000047322d041000000035659836100000003565311610000000155bb04810000000a2deff42100000008747f3d8100000006acd133c100000006acdc9581000000055717dac1000000040153200100000003566560e10000000155c9aa810000000556fa04010000000473223e01000000035659098100000002ab7f960100000002009fb0810000000155bfcb010000000155baa301000000000000000,0x4079a00000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,1,7],⟨[0],[]⟩⟩,[(18434,.height 7),(38647,.vote 5 6),(15114,.vote 6 7),(5292,.wait 4 5 4),(8864,.nested 5 6),(13649,.both 6 7)],0x100000011f1b8d6c10000001157400c510000000fa3f389210000000f6f415e610000000d5e6e80e10000000d3fd41f810000000aff3aac010000000b6b67bbc100000009b40261c100000007c335b221000000067807fbd100000003e19c52e10000000a6027f3d100000008b898947100000008943aa641000000071d992ec1000000076d6996a100000005d26a30f10000000561c8e9a1000000044ffd9d71000000033bfe9481000000033c05b6c1000000014b341ba100000008319e12610000000678044b51000000052ccc011100000003e1995f41000000033c05b6c1000000014b341ba1000000045001bf81000000033c02064100000001f0c9bc01000000014b312801000000014b36dd01000000000000000,0x20f3a000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,1,11],⟨[0],[]⟩⟩,[(17362,.height 7),(40951,.vote 5 6),(15545,.vote 6 7),(5135,.both 4 5),(8217,.nested 5 6),(12789,.both 6 7)],0x100000010dc767931000000105ac49c110000000ebfb400e10000000e6cd15cf10000000c639d75a10000000cc4ef18910000000a793d7a110000000aa5ef52e100000008f2739f110000000764a8f28100000006292ad3f100000003b24f7c610000000a1f747d310000000890797f61000000085f2ae48100000006e8855ab1000000070cb999e1000000058b8fa991000000051a908fc10000000404c7e4010000000314b03f810000000314995c21000000013b74b62100000007d71c4011000000062924fca100000003b24ad0210000000314870ca1000000013b6610210000000424ea0fb10000000314a5d451000000013b7eafe1000000013b6c6061000000000000000,0xf3a00000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,1,15],⟨[0],[]⟩⟩,[(16824,.height 7),(41614,.vote 5 6),(16230,.vote 6 7),(4976,.both 4 5),(7962,.nested 5 6),(12393,.both 6 7)],0x10000001050ea8dc10000000fce9d22b10000000e4048dc810000000dfa6310410000000c01570cd10000000c2b8714010000000a262b06810000000a5173fc7100000008ab7842a1000000072a02ca2100000005f850a4510000000394fed3e100000009cef975b100000008527b9dc1000000081ca4169100000006b1a10dc100000006cc0992a1000000055f82a87100000004f1f7073100000003e4d070b100000002fc301b8100000002fc26f3c10000000131aa46a100000005f8570f51000000039503f64100000002fc26f3c10000000131aa46a100000002fc2d5ec10000000131af69010000000131a81601000000000000000,0x1e740000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,1,21],⟨[0],[]⟩⟩,[(14868,.height 7),(7508,.vote 4 5),(45056,.vote 5 6),(16891,.vote 6 7),(669,.wait 4 5 4),(5049,.nested 5 6),(9959,.both 6 7)],0x10000000fbdc7e6810000000f6abffac10000000dfa6db8310000000db64b24710000000bfa4fc4710000000c47374ae10000000a669431d10000000b5955b4a1000000097519ab810000000790dda2610000000469c2849100000003c8659021000000078d5b7e1100000006ebee6b51000000064e2389b100000005acb676f1000000064a0cbdc1000000050ad4c961000000050b5613e1000000043410b9d100000003270a3b1100000001e42806710000000142c7a361000000064e372721000000050b5eefb100000003c886b8410000000142d649610000000285b44b0100000001e44738410000000142da2581000000000000000,0x7b4e000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,1,23],⟨[0],[]⟩⟩,[(1124,.height 6),(13672,.height 7),(7471,.vote 4 5),(46091,.vote 5 6),(17362,.vote 6 7),(22,.successor 3),(598,.both 4 5),(4924,.nested 5 6),(8736,.both 6 7)],0x10000000f8f6d4dc10000000f45bd36010000000dd4a42b010000000d89e9d2e10000000bd94308210000000c247f64a10000000a4abc43610000000b12bbafe10000000959ef72e1000000077b22e5c1000000045d1e2d8100000003bd8b2c01000000080fec286100000006d9262ac100000006d0e84691000000059c760ba1000000063702c96100000004fcd6da2100000005413cd481000000042807c981000000031e03ab3100000001dec37dc1000000013f2e640100000004fccd14e100000003bd97b9c1000000013f2e640100000001ded91ae1000000013f3af1c1000000000000000,0x1ed38000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,3,5,15,1,31],⟨[0],[]⟩⟩,[(14090,.height 7),(7115,.vote 4 5),(46595,.vote 5 6),(17365,.vote 6 7),(645,.both 4 5),(4763,.nested 5 6),(9426,.both 6 7)],0x10000000ee3dc0c710000000e9ac196210000000d3d86f5010000000cf0dd76510000000b5519e2310000000ba5aec3a100000009df635ae10000000a86e48af100000008d056cf11000000072ef698e10000000430b6b82100000003978015c1000000080f71812100000006fb7c345100000006c13b3bd100000005b386ddd100000005f645e06100000004c93599410000000523b7fea1000000040665646100000002fe404fd100000001cbc174c1000000013284e941000000039767dd21000000013276434100000001327b56a1000000000000000,0xf74e000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,1,47],⟨[0],[]⟩⟩,[(3182,.height 6),(9665,.height 7),(9936,.vote 4 5),(47074,.vote 5 6),(16649,.vote 6 7),(4453,.wait 4 5 4),(3867,.nested 5 6),(5175,.both 6 7)],0x10000000c6d1360110000000c9f6507310000000b566156210000000ae2edda8100000009cc3bd0910000000a3faf4c3100000008b589c6a1000000079ed5c1e1000000068823b7f1000000057171ae01000000057172069100000003440d9a2100000005e4f82bd100000005599dbb9100000004e62a3ff1000000045acfcfb100000004ce434b5100000003cf755f7100000002b8c15ab1000000022d66ea7100000001a20c7a3100000002b8bc06210000000116af336100000002b8bc06210000000116af33610000000116b404c1000000000000000,0x78e5c1700100000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,3,5,15,1,63],⟨[0],[]⟩⟩,[(5914,.height 6),(5914,.height 7),(6503,.vote 4 5),(58698,.vote 5 6),(22970,.vote 6 7)],0x10000000c9fab21010000000cc4e102010000000b727a26010000000b1ec0ebc100000009fadd69010000000a57e41b8100000009057d3f810000000940d0040100000007ee692801000000069c024c0100000004a068020100000003f734940100000005499b700100000004a06802010000000482be9fc100000003f734940100000003f7349401000000034e012601000000034e01260100000002a4cdb80100000001fb9a4a0100000001fb9a4a01000000015266dc01000000015266dc01000000000000000,0x3b4e0000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,1,65],⟨[0],[]⟩⟩,[(28910,.height 7),(6416,.nested 4 6),(43014,.nested 5 6),(21661,.successor 6)],0x10000002646dff6810000001eac5217810000001f3e79dd010000001f3e79dd01000000183613c381000000183613c381000000112dadaa01000000199c769701000000137984b9810000000d5692dc01000000031ce177010000000110af21010000002ad7dfe1010000002320b973810000002320b973810000001b699306010000001b6993060100000013b26c98810000001ce5934c010000001613e11a810000000f422ee90100000004441fbd81000000019eca86010000002451ae4c810000001d69ed22010000001d69ed220100000016822bf78100000016822bf7810000000f9a6acd01000000180933ba010000001206e6cb810000000c0499dd0100000001cae87801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,67],⟨[0],[]⟩⟩,[(32355,.height 7),(8966,.nested 4 6),(40469,.nested 5 6),(18211,.successor 6)],0x100000027c0da0c4100000020eba2f9c100000020b88f6a0100000020b88f6a0100000019b044c7c100000019b044c7c100000012a7fa258100000018f3f2f101000000132c4e7d410000000d64aa0981000000049764e10100000001d56122010000003184434a810000002907aa99410000002907aa9941000000208b11e801000000208b11e801000000180e7936c100000020191d8b0100000018dd2b084100000011a1388581000000071547d44100000003295380010000001e2108220100000017391930c100000017391930c100000010512a3f8100000010f5da48410000000b4e91858100000002814c5d01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,69],⟨[0],[]⟩⟩,[(32201,.height 7),(9109,.nested 4 6),(40328,.nested 5 6),(18362,.successor 6)],0x100000027c16c884100000020e38a38c100000020b934358100000020b934358100000019b0fbe2c100000019b0fbe2c100000012a8c3900100000018d631c1010000001313bcd1010000000d5147e101000000049852ea8100000001cc5e0101000000314ff5b42100000028dc04966100000028dc04966100000020681378a100000020681378a100000017f4225ae10000001fd096a60100000018a268eb0100000011743b3001000000070c401f610000000317dfba010000001e2b8bc88100000017438a87c1000000105b8947010000001688f7780100000010e6b99a010000000b447bbc01000000028b86c581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,71],⟨[0],[]⟩⟩,[(32011,.height 7),(9050,.nested 4 6),(40389,.nested 5 6),(18549,.successor 6)],0x100000027b17cf14100000020c8e00cc100000020a956ee0100000020a956ee0100000019a130eac100000019a130eac100000012990ae78100000018d346af01000000130ec7e5410000000d4a491b810000000488bee10100000001c14b880100000030fa25a0010000002890eb6dc10000002890eb6dc10000002027b13b810000002027b13b8100000017be7709410000001f989927010000001873062e41000000114d73358100000006ec02a4c100000003024d4401000000173f8923c1000000105775938100000010ed4504410000000b48d8ad8100000002874e7301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,75],⟨[0],[]⟩⟩,[(31376,.height 7),(8728,.nested 4 6),(40719,.nested 5 6),(19178,.successor 6)],0x100000027741e7e410000002067666fc1000000206c15c701000000206c15c70100000019640d0fc100000019640d0fc1000000125c04588100000018dbea9901000000130c051bc10000000d3c1f9e81000000044bf2ea01000000019c54a4010000002fcf903f41000000278a369f01000000278a369f010000001f44dcfec10000001f44dcfec100000016ff835e810000001eeed33d0100000017e19cd6c100000010d46670810000000674d01e0100000002b9f9a40100000017295cdec100000010410010810000000b607328810000000270467401000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,3,5,15,1,79],⟨[0],[]⟩⟩,[(31170,.height 7),(8788,.nested 4 6),(40662,.nested 5 6),(19381,.successor 6)],0x1000000276bb35781000000205352aa810000002063bb1b010000002063bb1b01000000195bc2de81000000195bc2de810000001253caa20100000018c707eb0100000012f95839810000000d2ba888010000000443da290100000001904925010000002f7db3d3810000002743f257010000002743f257010000001f0a30da810000001f0a30da8100000016d06f5e010000001ea076340100000017a0fd428100000010a1845101000000065cec650100000002a2926e01000000104581a1010000000b5c5f75010000000274911601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,85],⟨[0],[]⟩⟩,[(30603,.height 7),(11427,.nested 4 6),(38042,.nested 5 6),(19928,.successor 6)],0x10000002801f0a54100000020c9fdb1c100000020fa681a8100000020dabc318100000019f2df8fc100000019f2df8fc100000012eb5705010000001729ab9b0100000011bacc5f810000000c4bed240100000004dc45ef81000000016e2ead010000002f4a620241000000272fd1c081000000272e8829810000001f15417ec10000001f15417ec100000016fab13d010000001c6a6fdc0100000015e888e9810000000f66a1f70100000006c590b9810000000262d412010000001541f3a6010000000ff176bc810000000aa0f9d301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,87],⟨[0],[]⟩⟩,[(30547,.height 7),(11395,.nested 4 6),(38074,.nested 5 6),(19984,.successor 6)],0x100000027fc72654100000020c14b21c100000020f4e9da8100000020d8f6178100000019ed614fc100000019ed614fc100000012e5d8c501000000172b0b2b0100000011bb06f7810000000c4b02c40100000004d6c7af81000000016afa5d010000002f2e759241000000271719a081000000271719a0810000001effbdaec10000001effbdaec100000016e861bd010000001c5bc9dc0100000015dbf241810000000f5c1aa70100000006b9a9d981000000025c6b72010000000ff4e5a4810000000aa343c301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,95],⟨[0],[]⟩⟩,[(33708,.height 7),(10477,.nested 4 6),(38997,.nested 5 6),(16818,.successor 6)],0x1000000286e1f590100000021e80eba010000002166b245810000002166b245810000001a5f4532010000001a5f4532010000001357d81e81000000186261510100000012d1a40a410000000d40e6c3810000000548fdf781000000021f6c36010000003495d407010000002bc945f9810000002bc945f98100000022fcb7ec0100000022fcb7ec010000001a3029de81000000210268236100000019ac89e2a10000001256aba1e100000008970dc38100000003c6741c010000000ae5486581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,111],⟨[0],[]⟩⟩,[(27588,.height 7),(7480,.nested 4 6),(42007,.nested 5 6),(22924,.successor 6)],0x10000002635580c410000001e51b475c10000001f2e39b5010000001f2e39b50100000018271b5dc100000018271b5dc1000000111ffd068100000018ae8a630100000012b2ed7dc10000000cb75098810000000311c0580100000000c016ce0100000028d41c5b410000002164e12f010000002164e12f0100000019f5a602c100000019f5a602c100000012866ad6810000001a1457110100000013b09d56c10000000d4ce39c8100000003ea5c0101000000010ae05001000000021702e401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,1,127],⟨[0],[]⟩⟩,[(28593,.height 7),(10111,.nested 4 6),(39382,.nested 5 6),(21914,.successor 6)],0x100000027296af5410000001f7f7c51c100000020226640810000002022664081000000191b618bc1000000191b618bc100000012145cd701000000176ecaeb0100000011d15f2e810000000c33f372010000000406536d8100000000f91bf9010000002b4e6a26d100000023b4d6ee81000000238e10c8c10000001c0bbe86c10000001bee771aa100000014455eb2e100000019bd143301000000137d94c3810000000d3e1554010000000510754f81000000017e2cea01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,3,5,15,2],⟨[0],[1]⟩⟩,[(30769,.vote 0 1),(27421,.vote 5 6),(4387,.nested 0 1),(256,.successor 3),(6970,.both 4 5),(11357,.nested 5 6),(18839,.late 1 7)],0x10000000b97993fc10000000f8a514be10000000d0d3840410000000a08c7cce10000000a9782efa10000000aa4425a01000000085cad6d8100000006b08442a100000006b0861761000000050466cfc1000000042e546cd100000001ac1f9c0100000008d9d2dbe10000000732c99e410000000593241ba1000000059fe38601000000042e5e6781000000028237116100000001ac2797c100000001ac23ee41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,3],⟨[0],[1]⟩⟩,[(30048,.vote 0 1),(28693,.vote 5 6),(282,.successor 3),(7685,.both 4 5),(12521,.nested 5 6),(20771,.late 1 7)],0x10000000f7bddf6a10000000f153fd4610000000e63e3a6410000000d33a517610000000bad9ac9b10000000bbbb32651000000093844bab10000000874eada9100000007602631510000000588279ba1000000049c293b2100000001d8119c0100000007efa60441000000062565f5b100000006337e5251000000049c18b4b100000002c3fa2b5100000001d80463a100000001d80f6021000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,3,5,15,5,1],⟨[0],[]⟩⟩,[(19148,.height 7),(29113,.vote 5 6),(23442,.vote 6 7),(5787,.wait 4 5 4),(9693,.nested 5 6),(12818,.nested 6 7)],0x1000000134781a86100000012879c74c100000010bf76c64100000011278590010000000e9e9c3da10000000e31424d110000000c069bd9f10000000cbbad8a010000000a9c67c7c1000000087d2205810000000712fa9b51000000043e968101000000087d11eb5100000007c7fd1b91000000065dd8522100000005a8b17a8100000004b745e3c1000000038975ca610000000389803d11000000016a349c010000000c347a9c610000000a618a08410000000ac998d20100000008f5c9cda100000008886fdd110000000712e3b7f10000000712db1a0100000005a8afa5c1000000043e8431810000000389771551000000016a2d490100000005a8aed9c100000004b741f2a1000000038972817100000002d4533f01000000021f3e6f41000000016a299f81000000016a31fb41000000000000000,0xe5000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,2],⟨[0],[1]⟩⟩,[(25616,.vote 5 6),(23560,.vote 6 7),(132,.successor 3),(3599,.both 4 5),(8505,.nested 5 6),(14597,.both 6 7),(3302,.late 1 5),(20689,.late 1 8)],0x1000000157089fc9100000014436bd0f100000012eae34481000000131d6a76d1000000108c721c710000000ffb7deff10000000d9cd96c110000000e24cc6af10000000c02cb3231000000099bdc3a810000000801ef4b7100000004cdeede610000000aa1063dc100000008ced4a1d10000000734f2419100000006ab8ff1e100000005568bde310000000400efd6810000000400fd92210000000199fa4a210000000c41885e510000000bb5fcf6f10000000a2488f3f1000000099394c7710000000801ed68a10000000667df2ec100000004cded5c210000000400fd92210000000199fa4a2100000005569a15910000000400fbaf510000000266ed75710000000199f8c7e1000000019a03c461000000000000000,0x64000000200000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,3],⟨[0],[1]⟩⟩,[(25697,.vote 5 6),(18811,.vote 6 7),(1202,.wait 4 5 4),(7982,.nested 5 6),(15610,.both 6 7),(7461,.late 1 5),(23238,.late 1 8)],0x10000001aaabf9e8100000018e8850ae10000001772ec8c21000000177e844af10000001444b7468100000013de1f8b6100000010ac229ea1000000116586af810000000eb5fab9010000000bc4c8184100000009ceac495100000005e262d6c10000000d1ab037410000000ac9c402b100000008d3a0f321000000083e4313410000000689c795e100000004e755631100000004e759ebb100000001f620f2410000000e9f584a010000000c6c337d810000000c059bc26100000009ceaf4ec100000007d887692100000005e265418100000004e759ebb100000001f620f2410000000689d0a6c100000004e75cf12100000002f1350b8100000001f6235d0100000001f626fd81000000000000000,0xc80000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,5],⟨[0],[1]⟩⟩,[(13147,.vote 5 6),(13157,.vote 5 7),(7861,.wait 4 5 4),(14470,.nested 5 6),(19756,.nested 6 7),(1627,.late 1 5),(29982,.late 1 8)],0x10000001c9b04aff10000001a573526b100000018b4bd30110000001a920011f10000001679a7322100000014c75d83d10000001248ec8fb1000000136d87e0810000000fffd728010000000c92266f810000000a48f9272100000005b6c4fe81000000116dab50710000000e79dc93a10000000b6dac14310000000b6dbd4201000000092496ac8100000006db70170100000005b6cb9e71000000024922ec01000000116d780b710000000e79b0a1a10000000b6d8775310000000b6d9150010000000924720d8100000006db52cb0100000005b6b94ef100000002491446010000000924984fc1000000079e73cfa100000005b6d4c6310000000492547e01000000036dbf5e8100000002492a3f0100000002491992c1000000000000000,0x300,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,7],⟨[0],[1]⟩⟩,[(22970,.vote 5 6),(11860,.vote 6 7),(6385,.wait 4 5 4),(11939,.nested 5 6),(19077,.both 6 7),(1555,.late 1 5),(26214,.late 1 8)],0x1000000192e804aa10000001763f1004100000015f44f69a100000016ca4fa05100000013b92016c1000000129d0949d1000000103952091100000010dd6c99c10000000e50b7b4810000000b73c75d21000000098b2084a100000005b9e6ae610000000cad28c1210000000a7f4ae2510000000896b5a29100000007f50b0ca1000000065cac267100000004c581dcc100000004c584d8d100000001e89d58210000000c16aab641000000098b2b54a100000007a291001100000005b9ef54c100000004c597285100000001e8abfe21000000065ca6bbe100000004c57d595100000002dce304c100000001e897588100000001e899bbc1000000000000000,0x280000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,11],⟨[0],[1]⟩⟩,[(24636,.vote 5 6),(12421,.vote 6 7),(7430,.both 4 5),(11888,.nested 5 6),(18504,.both 6 7),(25121,.late 1 8)],0x1000000170d3a3cc1000000157a36fba1000000142da3e40100000014df297a6100000011ed0d21a10000001181fcfca10000000f278c73610000000f682a76610000000cf214dee10000000ab28854c100000008ea1ca5f100000005594b0b010000000c1cc6026100000009febc2bc10000000805dd45c100000007624c6e9100000005d069219100000004750ee1f100000004750ee1f100000001c8733b010000000a603010a100000008e9f924e100000005592ea3c10000000474fc927100000001c86495010000000474fdb06100000001c86579c100000001c86579c1000000000000000,0x2800000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,15],⟨[0],[1]⟩⟩,[(26389,.vote 5 6),(11125,.vote 6 7),(7376,.both 4 5),(11802,.nested 5 6),(18370,.both 6 7),(24938,.late 1 8)],0x100000016d99902910000001542a6694100000013f87f890100000014b8313b3100000011cb91d021000000111404a1810000000f0b3b10410000000f4b600ae10000000cd9e0e1c10000000a9e85914100000008d968d7b1000000054f3f8dc10000000c062db82100000009ec179dd100000007f6e7b96100000007548253b100000005c58dc231000000046cbd0951000000046cb3e19100000001c5152f4100000008d970eae1000000054f460381000000046cb3e19100000001c5152f41000000046cbbf4c100000001c51ba50100000001c5145201000000000000000,0x3400000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,21],⟨[0],[1]⟩⟩,[(2731,.vote 4 5),(39281,.vote 5 6),(9530,.vote 6 7),(579,.successor 4),(7522,.nested 5 6),(15766,.both 6 7),(24590,.late 1 8)],0x100000016d23cd46100000015247f1ff100000013def3ad3100000014e1c0bf2100000011bab4fac100000010ebaa86010000000e93a9366100000012ea7cdc410000000fc36b3a010000000c9c5997c1000000075b2a5aa1000000064e3653410000000a822485610000000942913f21000000074f9a2301000000086822cac100000007017f0821000000054121a7f1000000032716c0e1000000021a16fdc10000000a8220e54100000008681ac1e1000000064e149e81000000021a0857c1000000043407de01000000032705e681000000021a03ef01000000000000000,0x358000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,23],⟨[0],[1]⟩⟩,[(3051,.vote 4 5),(39674,.vote 5 6),(9769,.vote 6 7),(568,.successor 4),(7375,.nested 5 6),(15457,.both 6 7),(24107,.late 1 8)],0x1000000167f86179100000014da370ee1000000139b1093010000001498d374b100000011819d5ca100000010b69b0e810000000e6a674491000000124a3ce2c10000000f740812810000000c5cd152a100000007361c8171000000062e63d2e10000000b0f7e9d91000000091964f1f100000007358d338100000008acc1462100000006de47c3b10000000526b49d2100000003173099d1000000020f769ba1000000083de8f1d1000000062e6d7fc1000000020f769ba10000000317406cc1000000020f804881000000000000000,0xd30000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,3,5,15,5,31],⟨[0],[1]⟩⟩,[(6512,.vote 4 5),(38227,.vote 5 6),(11804,.vote 6 7),(520,.successor 4),(6746,.nested 5 6),(14139,.both 6 7),(22052,.late 1 8)],0x100000015d409b6b10000001452a3a1f1000000132eb1df710000001403705ba1000000114312b52100000010895a08410000000e6f4cb2b1000000109d4b20510000000de7464de10000000b4efcee610000000698d2bdd100000005a77c63a10000000a71bd304100000008aef819d10000000702b440c100000008221194a1000000065d4c282100000004b6422e9100000002d3c9abf100000001e27ecbe100000005a7808ac100000001e27ecbe100000001e282f301000000000000000,0x6980000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,47],⟨[0],[1]⟩⟩,[(12580,.vote 4 5),(34017,.vote 5 6),(11783,.vote 6 7),(6548,.wait 4 5 4),(5238,.nested 5 6),(11337,.wait 6 7 6),(18498,.late 1 8)],0x100000011bda208210000001118be96010000001023d9e6c10000001001dce7010000000e6814c5a10000000e8a11c5610000000cce4ca4410000000b34799141000000099ab16fe10000000800e94e810000000800f7267100000004cd590bc10000000733e237010000000667052581000000059a2814010000000400550101000000033377ef8100000002669ade01000000040079ab410000000199c176010000000400937f710000000199d61fc10000000199d31301000000000000000,0x908100000000000,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,63],⟨[0],[1]⟩⟩,[(4535,.vote 4 5),(53452,.vote 5 6),(18489,.vote 6 7),(7603,.wait 6 7 6),(15920,.late 1 8)],0x100000011040061b100000010161f1bb10000000f435badb10000000f405cf1210000000d84ebdcc10000000d71ae70e10000000bbe9c3a810000000d032c87c10000000b274b9e21000000094b6ab48100000006819c68410000000593a8e14100000005f504a9c1000000052780f801000000047a6d1b8100000004a5c1a30100000003b7ce1c0100000002c9da950100000002c9da950100000001dbe70e0100000001dbdac541000000000000000,0x8c0000000000400000000000000,6⟩,
  ⟨⟨[0,0,1,3,5,15,5,69],⟨[0],[1]⟩⟩,[(12224,.gap 4 6),(37392,.nested 5 6),(14393,.successor 6),(35990,.late 1 8)],0x10000001ee80413010000001b6b2f2d41000000198eb74d810000002030cdff010000001983e3160100000014356a880100000012d6f82d0100000017d28725010000001283577c010000000d3427d301000000057d225b010000000295c881010000002ad2a7358100000022974b910100000019ec80178100000021428875810000001a64e811010000001317d7d781000000097311018100000004d3ca4e010000001d175b700100000016806234010000000fe968f80100000014e4f7f0010000000fabb9f4010000000a727bf80100000002bb768001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,71],⟨[0],[1]⟩⟩,[(12173,.gap 4 6),(37447,.nested 5 6),(14761,.successor 6),(35619,.late 1 8)],0x10000001eafecf1810000001b3355f141000000195bc7726100000020192c3101000000196bf28bc10000001407a1f34100000012beb8e68100000017c40d170100000012731928c10000000d22253a810000000564459c0100000002803d5e010000002b428eab81000000225652e04100000019b543c5a100000021bca6aa810000001a2cb0964100000012e7e732a1000000093a8fac8100000004a9811c01000000167efd25c10000000fe781e8810000000fb1a092c10000000a766b0c8100000002b88b6e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,79],⟨[0],[1]⟩⟩,[(11940,.gap 4 6),(37695,.nested 5 6),(16346,.successor 6),(34018,.late 1 8)],0x10000001dbd1c4c810000001a4191d521000000187f3561e10000001fb26799010000001903dd09c100000013414e77410000001255527a8100000017870ddb01000000122e1e77c10000000cd52f148100000004f83d5c010000000223504e0100000029eccb8521000000215982b8e100000018c639eca100000020958d51210000001957dfb0e1000000121a3210a1000000084603ea0100000003f33330010000000fde94c0810000000a8828108100000002ab365801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,85],⟨[0],[1]⟩⟩,[(15695,.nested 5 6),(7848,.successor 6),(24495,.late 1 6),(51962,.late 1 8)],0x100000041135d5d010000003bd3b9270100000037df8422610000003b295ab181000000314d40a6410000002eabaae7c1000000277101fc01000000314d1fb0c10000002aba58acc100000020de1f80c100000013b884a7810000000eca646801000000314d110ac10000002aba4524c100000020de0e69c10000002770d9b38100000020de0d314100000018a68a5a210000000eca55c20100000009dc392c0100000013b86b05010000000eca5043c100000009dc358281000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,87],⟨[0],[1]⟩⟩,[(15357,.nested 5 6),(7678,.successor 6),(25045,.late 1 6),(51920,.late 1 8)],0x1000000415bfa3b010000003c182b0441000000381d3c4e210000003b5503738100000031718418c10000002ede7e6141000000278e04be0100000034bd618e610000002ad9debe4100000020f65c564100000013c70608810000000ed5439c0100000034bd7857c10000002ad9f2464100000020f66d6d410000002ad9f0718100000020f669c3c100000018b8d0b2610000000ed552420100000009e38c2c010000000ed541c74100000009e3812f81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,95],⟨[0],[1]⟩⟩,[(14757,.nested 5 6),(7379,.successor 6),(26020,.late 1 6),(51845,.late 1 8)],0x100000041dccf30010000003c9196b541000000388abdc0a10000003ba267768100000031b200e2c10000002f38ac514100000027c19a4f0100000035f46608a10000002bbb50dac100000021214dfd4100000013e0cd27810000000ee89ac80100000035f44df7f10000002bbb3c58c100000021213ce6410000002cb9aca36100000022c94d62a100000018d8ee21e10000000ee88c220100000009f05d6c0100000009f0611581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,111],⟨[0],[1]⟩⟩,[(13758,.gap 4 6),(35929,.nested 5 6),(19958,.successor 6),(30356,.late 1 8)],0x10000001bf2eaef8100000018824fefa100000016f06e97210000001ee01a78510000001865ebb04100000011edf23ec100000011c570fb8100000015a8ce37010000001091f21c410000000b7b16018100000004847b9201000000014d5dcc0100000023fa8d7d410000001c77f74ca10000001495cd36c100000019e321690100000013b4b85d410000000d864f518100000006bfc592010000000252fa740100000003133d3401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,3,5,15,5,127],⟨[0],[1]⟩⟩,[(2468,.nested 0 1),(18220,.nested 5 6),(79311,.late 1 8)],0x10000004a2f948bf1000000457055dab100000040a5d1be510000004335e440810000003915c09b0100000036334650010000002dd87d040100000039866100c10000002f8ae3120100000024ba38fe810000001e5d3a4a010000001684c2cf0100000040a6da6ec100000035a6b8de0100000029d16b288100000035f2b38d010000002b1737b3010000001fae8381010000001a9751570100000011ba363a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,3,5,15,7],⟨[0],[1]⟩⟩,[(66588,.vote 0 1),(21828,.vote 5 6),(43,.successor 3),(1164,.both 4 5),(2128,.nested 5 6),(8105,.late 1 7),(144,.slope 4 5)],0x100000006890701410000000608aea201000000059e9c6e6100000005ab1c45c100000004d13a4a0100000004a8f8528100000003d66e30010000000480c027c100000003cebcddc100000002fbcf758100000001f57c7d01000000015601b6010000000103114b4100000000bd1f10410000000077b896c1000000004fcc0981000000004fbd6381000000000000000,0x3000c0000c02040203000,6⟩,
  ⟨⟨[0,0,1,3,5,15,11],⟨[0],[1]⟩⟩,[(71148,.vote 0 1),(365,.vote 4 5),(19358,.vote 5 6),(38,.both 4 5),(40,.nested 5 6),(9053,.late 1 7)],0x1000000073763482100000006ac3d2cd10000000634631bb1000000063471a0e100000005315b05010000000531c49741000000042ea21c01000000060bc764e10000000509db8fe100000004084d6dc100000002086579810000000203ba5e0100000000054c3d81000000000406f1410000000000d8b1c10000000002558dc1000000000000000,0xc0309030140201000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,3,5,11,31,63,31,0,0,0,0] [0,0,1,3,5,15,15,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.join (Vetted.all validated49) (Vetted.all validated50))) (Vetted.join (Vetted.join (Vetted.all validated51) (Vetted.all validated52)) (Vetted.join (Vetted.all validated53) (Vetted.all validated54))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H2_R1.H4 := by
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
