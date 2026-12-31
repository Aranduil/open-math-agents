import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H2_R1_H2_R1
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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,3,5,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,37],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,45],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,5],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,3,5,9,45,0,0,0,0,0] [0,0,1,1,3,7,5,11,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9],⟨[],[0]⟩⟩,[(6076,.height 5),(6076,.height 6),(6076,.height 7),(46111,.vote 3 4),(19684,.vote 4 5),(15975,.vote 5 6)],0x100000011a7bac8010000000f9e38ec01000000104c0ee0010000000e428d04010000000b8b3534010000000a2f894c010000000947c15c010000000778317c010000000899eb680100000006ca5b8801000000061c8594010000000486e7b0010000000486e7b00100000003652dc401000000061c859401000000056eafa0010000000486e7b00100000003652dc401000000020981dc01000000015babe801000000061c85940100000004c0d9ac01000000056eafa001000000041303b801000000020981dc01000000015babe801000000020981dc01000000015babe801000000000000000,0xc480040000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,11],⟨[],[0]⟩⟩,[(10324,.height 6),(5923,.height 7),(42170,.vote 3 4),(19941,.vote 4 5),(15777,.vote 5 6),(317,.nested 3 4),(164,.successor 4),(5240,.both 5 6),(145,.both 6 7)],0x100000010a3e2cc610000000eda03d5210000000ef26d67c10000000d33934a010000000b2a6f6fa1000000096df5318100000008b66cb94100000006ea45ffd100000008156b97510000000649482e5100000005a8643ea10000000430da68b10000000430dcf8f100000003249fac51000000062da28a910000000507787651000000044fdc1b710000000324a5f1c100000001e2c9aed10000000141d871a100000004668f015100000003c594804100000001e2ce5ed10000000141da7ea10000000141df8301000000000000000,0x228004200000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,13],⟨[],[0]⟩⟩,[(9892,.height 7),(11265,.vote 2 3),(40339,.vote 3 4),(18800,.vote 4 5),(9357,.vote 5 6),(236,.both 2 3),(236,.successor 4),(3449,.both 5 6),(6426,.both 6 7)],0x10000000bb744d5510000000ac0018fe100000009804065d1000000087a7e00e10000000708d09cb10000000634f82ac100000005d436696100000004bef6cd71000000053dcc9d8100000004235335c10000000383457e1100000002c22e9bd100000002947307510000000211a7dc6100000003b94ef131000000034f66b4b100000002c22b5ce10000000211a22a91000000013dc10d2100000000d3d91241000000034f788f01000000027b9cb26100000000d3e06ae1000000013dc783d100000000d3dbdca1000000000000000,0x8100800000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,15],⟨[],[0]⟩⟩,[(8796,.height 7),(6041,.vote 2 3),(35539,.vote 3 4),(21901,.vote 4 5),(14913,.vote 5 6),(3820,.vote 6 7),(210,.successor 4),(3067,.both 5 6),(5713,.both 6 7)],0x10000000b4f65f4010000000ab3071d01000000099ee5f81100000008afb34901000000078838f741000000069f795721000000059bfd502100000004accaa111000000055ff80fc1000000046a5251c1000000032ad96891000000029365695100000002b499073100000002352caec10000000397e6cf1100000002f19f7381000000026e8050a100000001d704fe61000000011aa343d100000000bc6beba100000002350e8ee100000000bc54d78100000000bc64dfe1000000000000000,0x2040040000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,19],⟨[],[0]⟩⟩,[(7238,.height 6),(13732,.height 7),(24234,.vote 3 4),(34870,.vote 4 5),(12936,.vote 5 6),(248,.successor 2),(6742,.both 4 5)],0x100000014d661ab81000000128581d161000000131bc9170100000010e74778c10000000dab0c6da10000000c0cd8dd41000000099fabbbe100000008017ef3c100000008d09709e100000007326a41c10000000c6c54394100000009751283a1000000071d27d20100000005dbe42b01000000073266dda1000000066347ff4100000003f61adde1000000032702c7c100000005dbdbb0b10000000311c058010000000678949b61000000040b5effb1000000026d3e1601000000019e296401000000019e229bc1000000000000000,0x8c0080000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,23],⟨[],[0]⟩⟩,[(2204,.height 6),(11860,.height 7),(35798,.vote 3 4),(27782,.vote 4 5),(8200,.vote 5 6),(2694,.both 2 3),(5388,.both 4 5),(2496,.successor 5),(3580,.slope 6 7)],0x10000000d30b2a6010000000ba9a75bc10000000b4040dee10000000a5eb10f41000000085795a4c1000000070c9f368100000004eb6ca30100000003c42aaa910000000476b18f81000000032bbaff81000000067dccc7610000000476b1a061000000029ce85dc100000001e0c42c01000000052bdae8c100000004865fc2810000000295ed638100000001f0721b81000000033b68bc61000000014af69001000000033b68bc61000000014af69001000000014af6d381000000000000000,0x2004000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,27],⟨[],[0]⟩⟩,[(1746,.height 6),(14993,.height 7),(38657,.vote 3 4),(30773,.vote 4 5),(7208,.vote 5 6),(6623,.slope 6 7)],0x10000000f019c26010000000d22b40d010000000d22b40d010000000b43cbf4010000000964e3db010000000785fbc2010000000696840c0100000004b79bf30100000005a713a90100000003c82b90010000000785fbc20100000003c82b900100000002d8b3da0100000001e9437701000000059cce440100000004ad568e0100000003bdded80100000002ce67220100000002ce67220100000001deef6c0100000002ce51290100000001dee0c601000000000000000,0x4000000100000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,31],⟨[],[0]⟩⟩,[(1756,.height 6),(11368,.height 7),(2741,.vote 2 3),(37419,.vote 3 4),(34757,.vote 4 5),(7153,.vote 5 6),(4806,.slope 6 7)],0x10000000c49b92d010000000af973f8810000000a83d27201000000090c5766010000000794dc5a01000000061d614e01000000066bccfd0100000004a5e6420100000004a5e64201000000032e6b3601000000061d614e01000000032e6b3601000000032e6b360100000001b6f02a01000000046671240100000003aab39e0100000002eef618010000000233389201000000023338920100000001777b0c0100000001777b0c01000000000000000,0x40400000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,3,5,37],⟨[],[0]⟩⟩,[(11320,.height 4),(45678,.height 7),(14714,.vote 5 6),(690,.successor 2),(690,.successor 3),(8139,.gap 4 6),(18769,.both 5 6)],0x10000002964e31cc100000022d39f0c910000002316bf86010000001d06f90ad100000020a6cc3aa10000001ada29ba1100000018ad8a5aa100000014540b94710000001680bb09e100000012273fc4e100000014541296d1000000122746c7410000000ba11c0cd10000000974573fa10000001f3f4e6c510000001c5ce45071000000151555afd10000001232ed54810000001232f617810000000a35b754010000000e7f7dcfc10000000adf991a0100000006862a69d100000004596cefa1000000045973f201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,5,39],⟨[],[0]⟩⟩,[(58017,.height 7),(2619,.vote 5 6),(686,.successor 3),(20025,.gap 4 6),(18653,.both 5 6)],0x10000002b68265ec100000024b6205551000000255aed0c610000001f19e5bbf100000022791011210000001cdcdcd3310000001a5198272100000016263b7db100000018148f3e6100000013e939f06100000016264a349100000013e948a7410000000d329c48910000000af5a972210000002b7724d3c100000020e11268b10000001e383fafd100000015cded4e6100000015cdffb3010000000cf7c266010000000b308702610000000479c83f210000000479d6f601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,5,45],⟨[],[0]⟩⟩,[(62765,.height 7),(3546,.vote 5 6),(1153,.successor 2),(1153,.successor 3),(31382,.both 5 6)],0x10000003352d2e9e10000002c80958f610000002bbaa89d61000000253ae78c41000000296def05b100000022283cc8b100000027bd6e19c10000002077c016a1000000241aa239410000001cd4effc4100000016af7a9e81000000139cc7673100000011ec5328e10000000e497a9ac10000002adc2ebce100000024a0dc8ba10000002035a0b0e10000001aa06daeb1000000150b29c5010000000e07712e010000000ae88498e10000000745b35dc1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,5,47],⟨[],[0]⟩⟩,[(64145,.height 7),(3204,.vote 5 6),(1157,.successor 3),(31494,.both 5 6)],0x1000000348a42ffe10000002d90b62b610000002d4e81ed610000002686a234410000002a5a36243100000023501c403100000028a82210c1000000219e0e19a100000024e0f894410000001dd6deb0410000001769919a810000001432ffccb10000001280fd7fe10000000eb9c23cc100000030398e5361000000259ee961a100000025cc3a99d10000001b5e33cfb100000015819c09010000000e56680601000000078e8e39c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,5,55],⟨[],[0]⟩⟩,[(62248,.height 7),(6628,.vote 4 5),(31124,.gap 4 6)],0x10000002f89af74010000002894c17c010000002ae666240100000023f1782c0100000026431cd401000000210b6a5a010000001aaae58c0100000016079c3c01000000185940e40100000013218e6a010000001f4e2edc010000001bd3b7e001000000116452ec010000000de9dbf0010000002e547c2e01000000256cba04010000001bd3b7e00100000014dec9e8010000001a167c62010000000de9dbf00100000006f4edf801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,5,63],⟨[],[0]⟩⟩,[(47255,.height 7),(52745,.vote 5 6)],0x10000002f87c99d010000002a3fcfa8010000002a3fcfa80100000024f7d5b30100000024f7d5b3010000001fafdbbe0100000024f7d5b3010000001fafdbbe010000001fafdbbe010000001a67e1c9010000001a67e1c901000000151fe7d401000000151fe7d4010000000fd7eddf010000001a67e1c901000000151fe7d401000000151fe7d4010000000fd7eddf010000000fd7eddf010000000a8ff3ea01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,7,0],⟨[],[0]⟩⟩,[(43927,.height 7),(8161,.gap 4 6),(6143,.both 5 6),(41768,.nested 6 7)],0x100000023d83d37f10000001dc2939be10000001dc909170100000017c2719a3100000017a89badd100000011aeef27310000001738cca1d10000001222279321000000120851a6c10000000cf822132100000013023e22310000000dab6752610000000df74369310000000989e98c6100000005543e687100000002706b3a6100000002ca0dda01000000007b89fa01000000216e8b55f10000001b96a6b6e10000001b9d1c320100000015d449b23100000015ba73c5d10000000ffe8c3c31000000154aa4b9d10000001071c4a8210000001057eebbc10000000b858425210000001151db37310000000c38c964610000000cc26a78310000000892d59861000000041f657771000000017957466100000001d2f9e601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,3,7,0],⟨[0],[]⟩⟩,[(15152,.height 6),(3929,.vote 2 3),(17473,.vote 3 4),(12274,.vote 4 5),(27661,.vote 5 6),(308,.successor 2),(4499,.both 3 4),(8382,.both 4 5),(10323,.nested 5 6)],0x10000000e42af43010000000efefa6c410000000d30ffeb410000000bb71cdb910000000acb715fe100000008f6b8b5b1000000078e60334100000007bf239a31000000067a0b182100000007468f8b110000000565b20da10000000451564321000000033d0007410000000565be812100000002b2d90f0100000002b2d7a6110000000114514e010000000a3c00d1d100000008dd18bd01000000099963e6410000000855920c4100000006dbaefc91000000067a2c27e100000004a5737db100000003c743a24100000003f8070931000000033d172e2100000004099ba11100000002b2e6caa1000000019e8b002100000001145d6b41000000033d13e62100000001145c57a100000001145b36e1000000000000000,0x480000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,1],⟨[],[0]⟩⟩,[(33833,.height 7),(22486,.vote 6 7),(349,.successor 3),(10197,.gap 4 6),(9499,.both 5 6),(23635,.nested 6 7)],0x10000001bf4d02b31000000190207d50100000017e5b1a76100000014e4bc169100000015046c0aa1000000111842166100000011c9bc74c10000000e6f8593510000000e80e1f5310000000b658917d10000000e6f81b2810000000b6585dc71000000091e08e3b100000006d68a92610000000a41bf60d100000005b2c6d5d100000005b2c39a81000000024788c4010000000f647549f10000000c89192ec10000000d0a0d5ca10000000a41a7ca6100000009cf5dc6c10000000798eb475100000007aa47a93100000005b2b32dd10000000798e7668100000005b2aff271000000036b32f9b10000000247790a6100000005b2b4865100000002477cb3e100000002477a1e01000000000000000,0xc000,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,3,7,2],⟨[],[0]⟩⟩,[(21833,.height 7),(15707,.vote 4 5),(8976,.vote 5 6),(19606,.vote 6 7),(444,.successor 3),(6483,.both 4 5),(12077,.both 5 6),(14874,.nested 6 7)],0x100000013821fff01000000112bd0467100000013ad27dd3100000011137c71210000000f2af37ff10000000f73e89f410000000c15d90b910000000adab02f410000000a47cc1511000000094825342100000009d9ff739100000007c70877c10000000638d2661100000004aa99c42100000007c6e6c91100000003e36ecf8100000003e3875b11000000018e327a010000000beee025010000000a1c4df5f100000009552497410000000571b42e1100000004aa8fcc41000000052f68059100000003e38a46c10000000255543511000000018e34d02100000004aa8626e1000000018e262c01000000018e39cee1000000000000000,0xc0000,4⟩,
  ⟨⟨[0,0,1,1,3,7,3],⟨[],[0]⟩⟩,[(18957,.height 7),(3892,.vote 3 4),(18319,.vote 4 5),(11110,.vote 5 6),(18306,.vote 6 7),(385,.successor 3),(5629,.both 4 5),(10487,.both 5 6),(12915,.nested 6 7)],0x100000011e529c2610000000fdda6a0f100000011b25c7d8100000010291d28910000000d36ce36310000000d8174a5c10000000a7e2a98f1000000097419627100000008f86ee911000000081a72d04100000008fd04163100000006c0b8a9410000000566e7c371000000040d358de100000006c0c1f42100000003605a47a100000003605e0ae10000000159b9dc010000000a1558ca91000000081a8d35c100000004ba0ee071000000040d453c4100000004efd6823100000003606803410000000206971d710000000159c1d5e1000000040d47b4210000000159c190810000000159c49321000000000000000,0x3000000,4⟩,
  ⟨⟨[0,0,1,1,3,7,5],⟨[],[0]⟩⟩,[(9685,.height 7),(25008,.vote 3 4),(23823,.vote 4 5),(15462,.vote 5 6),(11105,.vote 6 7),(2923,.both 4 5),(5446,.both 5 6),(6547,.nested 6 7)],0x10000000ae224760100000009d332f0f10000000a5a9a8da1000000095d425161000000079cb9bf110000000703968de100000004afa8eef100000003ffcbd9c1000000050898b8b100000004355b782100000004745283410000000381c7a1a10000000259ac8c21000000021aacd8410000000381cb836100000001c0e7378100000001c0e2125100000000b38ecc010000000474b7291100000004355b5de1000000029424eeb1000000021aaf142100000001c0e2a3a100000000b38f4041000000021aad9d2100000000b39093a100000000b38c75e1000000000000000,0x488000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,3,5,9,45,0,0,0,0,0] [0,0,1,1,3,7,5,11,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3)))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,3,5,9,45,0,0,0,0,0] [0,0,1,1,3,7,5,11,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,3,5,9,45,0,0,0,0,0] [0,0,1,1,3,7,5,11,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,3,5,9,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,73],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,109],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,109],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,13,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,27],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,19,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,83],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,19,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,27,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,27,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,5,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,2],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,3,7,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,83],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,3,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,5,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,5,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,5,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,5,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,5,11],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,3,5,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,37],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,7,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,5],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,3,5,9,45,0,0,0,0,0] [0,0,1,1,3,7,5,11,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9,45],⟨[0,1],[]⟩⟩,[(4096,.height 6),(5864,.height 7),(50089,.vote 2 3),(16185,.vote 3 4),(15378,.vote 4 5),(712,.vote 6 7),(261,.both 1 2),(1832,.nested 2 3),(3816,.both 4 5),(1768,.successor 5)],0x10000000a407bf4910000000940ab9f2100000007d4b228d100000006ea55e60100000006b6d355b1000000057e52ec110000000641acb3d100000005092a25c1000000050bf298a100000003a1f0730100000003a988dcc10000000321a6fa81000000061e65e0e100000005a93f3f010000000527a878d1000000043d48b98100000002ea0a540100000002687e44010000000493f0617100000003a98fd5c1000000041ec79b21000000033464eb0100000001d4c62ca1000000015f96f901000000030d47c8d10000000249f8b74100000000ea600001000000030d47c8d10000000249f8b74100000000ea600001000000015f962ca100000000ea66f901000000000000000,0xc0000800014430000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,9,47],⟨[0,1],[]⟩⟩,[(4079,.height 6),(5839,.height 7),(48463,.vote 2 3),(18243,.vote 3 4),(16186,.vote 4 5),(1632,.nested 2 3),(3800,.both 4 5),(1760,.successor 5)],0x10000000a54ab6681000000094c93bc0100000007af2c6f8100000006edbca901000000069cfb908100000005786a39c100000006282e71010000000503a23ac10000000503a298810000000392da710100000003a596c7810000000309f5f58100000006ad80c381000000058fc8480100000005494b5431000000041a55fc8100000002d3862b010000000247817101000000047f090a0100000003a59b2c81000000040a410b010000000330d84e0100000001d2c8d381000000015e1036010000000320f4ccc1000000024786ef4100000000e966fa01000000024786ef4100000000e966fa0100000000e96b5f01000000000000000,0xc00020000a23000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,9,55],⟨[0,1],[]⟩⟩,[(4271,.height 6),(4271,.height 7),(45253,.vote 2 3),(22110,.vote 3 4),(24096,.vote 4 5)],0x1000000081d4d8d010000000728ea130100000005ba54dc010000000540231f010000000540231f010000000488d8838100000004c5f16201000000040ea6c6810000000540231f01000000042304660100000003d18de801000000032ea0ec0100000004c5f16201000000044bbfa50100000003d18de801000000032ea0ec01000000032ea0ec010000000262f8b10100000003575c2b0100000002dd2a6e0100000002dd2a6e010000000262f8b10100000001e8c6f401000000016e95370100000001e8c6f401000000016e95370100000000f4637a01000000016e95370100000000f4637a01000000000000000,0x100010000000000000000000000000000020000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,63],⟨[0,1],[]⟩⟩,[(4930,.height 6),(4930,.height 7),(5961,.vote 1 2),(54016,.vote 2 3),(11956,.vote 3 4),(18207,.vote 4 5)],0x1000000095dd2c6010000000843b9fa01000000069c94c801000000060f886201000000060f886201000000053bf5c90100000005827bfc0100000004aee96301000000070d6b800100000004d939e801000000046863300100000003ac52a80100000005827bfc0100000004f56f9601000000046863300100000003ac52a80100000003db56ca0100000002c13dfe0100000003db56ca01000000034e4a6401000000034e4a640100000002c13dfe01000000023431980100000001a7253201000000023431980100000001a7253201000000011a18cc01000000011a18cc01000000000000000,0x6000200000800000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,9,73],⟨[0,1],[]⟩⟩,[(24813,.height 7),(34666,.vote 2 3),(582,.nested 2 3),(6910,.successor 3),(10623,.gap 4 6),(9895,.both 5 6),(12511,.successor 6)],0x100000013959e45f100000011999275710000001199923ec10000000e6f1c676100000013f97640a10000001069afa0e10000001069af6a310000000d3f3781210000000c0f429c6100000009af6a54110000000a9a0a1f51000000082a2eb8010000000c0f4f30b100000009af74d6b10000000a9a1ca581000000082a3e7bf100000004efc022b100000003bfd5076100000010c9aa43b10000000d8730c6b10000000d873b34310000000b3f62e811000000087a39b5c10000000667ac2631000000087a4943010000000667b9498100000002bfed14010000000a49f4ffd100000007ea1d9ec100000007ea1d681100000005ef94bdb1000000038fbaf2b1000000025fcfd761000000038fc78701000000025fda5a01000000000000000,0x298000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,9,75],⟨[0,1],[]⟩⟩,[(23643,.height 7),(32292,.vote 2 3),(892,.nested 2 3),(7462,.successor 3),(2882,.both 4 5),(7420,.gap 4 6),(12280,.both 5 6),(13130,.successor 6)],0x100000012fdff3741000000113b7ecce1000000112d5782610000000e1962ac61000000138504b1c1000000100ebe66810000001000a53ce10000000cecac27610000000bbfcb05a1000000096637a7c10000000a2ec530e100000007d52ef5e10000000bb3c29a2100000009664c74c10000000a4875842100000007d54e296100000004b3224b8100000003865f08010000001066db16110000000cec9d6db10000000dc08f3ed10000000a9308bf4100000007d52c498100000005dfdab351000000082d6ad8f100000005dff4b39100000002598f060100000007d53e756100000005dfe9d7e10000000386523121000000025986564100000002599b2341000000000000000,0x14c00000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,9,77],⟨[0,1],[]⟩⟩,[(22140,.height 7),(19768,.vote 2 3),(11327,.vote 4 5),(668,.both 1 2),(6502,.successor 3),(9754,.both 4 5),(18172,.both 5 6),(11669,.successor 6)],0x1000000131d9eb80100000011873da3e100000013b1b9f9a10000000ff0d81bc100000013379bc2010000001001524321000000125541e9e10000000ec55e58c10000000b1ab94c21000000095c78ce810000000994c483e100000007cd1f88610000000bb3a08b61000000095c7e0d010000000a245104e100000007cd27662100000004ae3e4ec10000000382b67081000000113b025bb10000000e04b63d910000000ed29441810000000bb3b562b10000000798233fd100000005d9db6f3100000007cd302e4100000005d9e1fd51000000025727ca01000000095c8fec0100000007056951c10000000257215bc10000000382bc86a10000000257269a41000000000000000,0x4810000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9,79],⟨[0,1],[]⟩⟩,[(22090,.height 7),(21288,.vote 2 3),(10628,.vote 4 5),(6488,.successor 3),(9732,.both 4 5),(18131,.both 5 6),(11643,.successor 6)],0x1000000136dcc706100000011c3e301a100000013502362810000000fcacd97410000001362e2b2a10000001045bcec710000001221a774610000000e9fde98010000000b37b5e72100000009571d2ad100000009b995431100000007c8938bc10000000b83fefdb10000000957229bf10000000a1521cce100000007c89bb57100000004ab8dbb710000000380a6e5e1000000116061a0c10000000e4140def10000000f04ac1a810000000bacec1e1100000007b70c078100000005d6734b310000000803567a6100000005d67a18a10000000255c83a0100000007015b11410000000255c735610000000255cca681000000000000000,0x2400000,4⟩,
  ⟨⟨[0,0,1,1,3,5,9,91],⟨[0,1],[]⟩⟩,[(21864,.height 7),(35977,.vote 2 3),(15477,.vote 4 5),(741,.nested 2 3),(5003,.successor 3),(12600,.both 5 6),(8338,.successor 6)],0x1000000153aae9081000000135d95b9410000001403c25f8100000010e3c10e0100000013a6bdc04100000010a0c873410000001194d3f6810000000e6ab012110000000f1dcfa1810000000c17d5ef810000000d19cc82810000000a13d409010000000911d94f81000000078ee02001000000078ed52381000000060bdd0d41000000060be6f0810000000488e4f70100000010a0d8ee010000000d9ae055410000000f10cfdf410000000bceb059810000000a13e677c1000000078eeabec1000000060bed88010000000488f226010000000305f6c4010000000488f68b010000000305f83b01000000000000000,0x801000000,4⟩,
  ⟨⟨[0,0,1,1,3,5,9,95],⟨[0,1],[]⟩⟩,[(21493,.height 7),(38277,.vote 2 3),(15174,.vote 4 5),(4483,.successor 3),(12528,.both 5 6),(8045,.successor 6)],0x100000014e427940100000012fd7e9e0100000013dc26738100000010c398600100000013f562760100000010b597250100000011713cec010000000e4ea759c10000000ed2e0e3010000000c060b2e010000000cfaa877010000000a050f190100000009047e38010000000783be98010000000783bc40010000000602fcdc010000000602fef80100000004823d7801000000114651bb010000000dff2705010000000ef17807810000000bb73413010000000a50a4f8810000000783cf438100000006030060010000000482404801000000030180300100000003018c0601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,5,9,109],⟨[0,1],[]⟩⟩,[(24189,.height 7),(38832,.vote 2 3),(7952,.vote 5 6),(4838,.successor 3),(14513,.gap 4 6),(9676,.successor 6)],0x10000001401427b0100000011d79f860100000012bb1f45010000000f68c39e810000001376df3c0100000010385fd001000000114d3012010000000dc983e8810000000b5ab6a70100000008ffb6fa0100000009bb76f10100000007d237238100000010385fd0010000000cf9e7b7010000000e0ea6e2010000000ad033ab01000000067cf7850100000004ddb7cf01000000103833de010000000cf9c318010000000e0e935a010000000ad0229401000000067ce18c0100000004dda929010000000ad0229401000000081c19ef01000000033e70c60100000004dda92901000000033e70c601000000000000000,0x8008000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,9,111],⟨[0,1],[]⟩⟩,[(24135,.height 7),(39143,.vote 2 3),(7759,.vote 5 6),(4827,.successor 3),(14481,.gap 4 6),(9654,.successor 6)],0x100000013f5c2250100000011cd5a210100000012ab56be010000000f5fe51c81000000136ba82401000000102f0c1e0100000011434020010000000dc19719810000000b5422150100000008f582ac0100000009b5d4120100000007c632f781000000102f0c1e010000000cf27018010000000e3de1b4010000000aca0814010000000679380c0100000004daea0901000000102f0c1e010000000cf27018010000000e3de1b4010000000aca0814010000000679380c0100000004daea09010000000b542215010000000817860f01000000033c9c0601000000033c9c0601000000000000000,0x8008000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,9,127],⟨[0,1],[]⟩⟩,[(22241,.height 7),(74219,.vote 2 3),(1804,.vote 4 5),(1737,.vote 5 6)],0x1000000169093b601000000141441c30100000011ff2998010000000f6909330100000012170d51010000000f80ecec010000000f9bb0ba810000000d0590558100000011663da5010000000c9f4bea010000000cd0fe15010000000a3bd30c810000000ee9ebb2010000000c6d99bf010000000c6d99bf0100000009f147cc0100000009f147cc010000000774f5d9010000000f375708010000000ca136a3010000000cd4d387010000000a3eb3220100000009f147cc010000000774f5d90100000009f147cc010000000774f5d90100000004f8a3e601000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,3,5,11,2],⟨[0,1],[]⟩⟩,[(9971,.height 7),(34350,.vote 2 3),(9466,.vote 3 4),(12060,.vote 4 5),(2163,.vote 5 6),(15893,.vote 6 7),(489,.nested 2 3),(443,.successor 3),(2903,.both 4 5),(5408,.both 5 6),(6855,.nested 6 7)],0x10000000c640f39310000000b2c085861000000091ce7ac510000000862df710100000007c03592e100000006e0a16e11000000072b8f8351000000064bfe3c9100000005eb59c8b100000004a6fc675100000004e4f0bfc100000003d8418a51000000055bf69e9100000004e00ec0810000000401e388e1000000037b777cd100000002c91a3bc10000000216da6e8100000003d4b3d321000000037b804221000000025257540100000001bdbcbcb100000001bdc61cb100000000b24c880100000008e8903f310000000809afa26100000005f2d34301000000048e4cba41000000042daafba1000000032227a8b1000000026fdf95a100000002c918d8710000000216cd326100000002c927cd3100000001bdb828d1000000010b5ae7c100000000b2415e8100000002701793110000000216e6e021000000010b756c3100000000b24a756100000000b251f561000000000000000,0x10100010800c00030002040600c000800000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,3],⟨[0,1],[]⟩⟩,[(8956,.height 7),(32142,.vote 2 3),(12388,.vote 3 4),(13502,.vote 4 5),(4503,.vote 5 6),(14050,.vote 6 7),(439,.nested 2 3),(398,.successor 3),(2607,.both 4 5),(4857,.both 5 6),(6157,.nested 6 7)],0x10000000ba4c989410000000ae499ef710000000923689ca100000008640a531100000007d1eb7a2100000007091b8c21000000070a35f50100000006416718c1000000055134b3d10000000460fd7e1100000004b110e95100000003c0d9c74100000004d04b73210000000460fec0110000000399752be10000000320b7e621000000028093599100000001e06fca210000000370ce41b10000000320b752710000000215d5c84100000001905f30c100000001905f61f100000000a028fa0100000007818e520100000005a127afa10000000460e7f95100000003c0c330c100000002d090cbd100000002306e13110000000280817e5100000001e05ed9410000000280853b81000000019051752100000000f02ce89100000000a01dd62100000002307f8be100000001e069ae6100000000f036e70100000000a0232d0100000000a0235461000000000000000,0x2402000800008000840040800803000200000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,5],⟨[0,1],[]⟩⟩,[(1097,.height 4),(1097,.height 5),(3380,.height 7),(6481,.vote 1 2),(29067,.vote 2 3),(19294,.vote 3 4),(15160,.vote 4 5),(9335,.vote 5 6),(13992,.vote 6 7),(39,.successor 3),(1058,.both 6 7)],0x100000006c302bb010000000624a72e010000000581d50d0100000004e379800100000004b4807ce100000004185e7d81000000043c3443c1000000039dd8b6c1000000033b46486100000002bc4baa0100000002d734484100000002583b66410000000306b329b1000000028463151100000002732bd43100000001f432f23100000001b57036c10000000151636bc1000000021105d081000000019708fb910000000159b397f100000000fa1ba49100000000fa1ba491000000008950c741000000028e98c5210000000234e59bc100000001d248c32100000001789599c100000000dbb0f0a100000000bc4910810000000138bb4ca100000000fb139ba100000000d7397e71000000009ce90011000000005e2644a1000000003ec1dd4100000000bc500201000000003ec55601000000003ec55601000000000000000,0x120e0e000901000000000310853011800e00000100000c4000441803000e00000000700020200001000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,3,5,11,7],⟨[0,1],[]⟩⟩,[(912,.height 4),(912,.height 5),(3239,.height 7),(7093,.vote 1 2),(28240,.vote 2 3),(19051,.vote 3 4),(15343,.vote 4 5),(10058,.vote 5 6),(14241,.vote 6 7),(32,.successor 3),(880,.both 6 7)],0x1000000063eadd10100000005aebdac010000000513bd1b01000000048b33e2010000000464320b0100000003d61ba10100000003f03351010000000363f6a2010000000311e33501000000029c0fbb0100000002b287e101000000023caf6c0100000002cf2c2781000000025b2feb01000000024f5db28100000001dd38b38100000001a901db01000000014997960100000001e4c4e10100000001710c9001000000014a51ea0100000000ee96200100000000ee962001000000008aaf200100000001d5c8420100000001393a220100000000b6aacb01000000009ca20c0100000000d0c27b01000000008282e381000000004e4c0b010000000034395601000000009c8e200100000000342f600100000000342f6001000000000000000,0x120e1e100240400000000188614c04600060000001006204604401800c000e00000007000101000008000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,11,9],⟨[0,1],[]⟩⟩,[(2582,.height 4),(11732,.height 7),(54158,.vote 2 3),(8606,.vote 4 5),(10893,.vote 6 7),(196,.nested 2 3),(1019,.both 4 5),(2306,.both 5 6),(6365,.nested 6 7),(2144,.slope 5 6)],0x10000000b604de22100000009ca527611000000095b35c28100000007995bb0f100000008eb4e718100000007243c6d5100000008310ebd91000000066a0135d10000000766f93ef10000000527b34d7100000004e602e051000000042bcc2541000000072c7bc75100000005d3c90d51000000066b7c19f1000000050d95e9c100000003cb48016100000003388830c100000004fdcedce100000004949117210000000340f0d1910000000286c30f610000000286cc615100000001331a2a01000000047fa84b810000000352235c51000000041666095100000002e8e5969100000001ad76e45100000001443d9b0100000002d22d9bf1000000020dd480c100000000d253dcc100000002e02ccb710000000276f38221000000013b7eff9100000000d24eaf2100000000d25623e1000000000000000,0x780000e82010884020c011418c060004000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,11],⟨[0,1],[]⟩⟩,[(11662,.height 7),(2033,.vote 1 2),(50077,.vote 2 3),(8698,.vote 4 5),(13837,.vote 6 7),(437,.nested 2 3),(2598,.both 4 5),(4839,.both 5 6),(5818,.nested 6 7)],0x10000000a88ee06210000000943ddbcc1000000092480a9a100000007c32681810000000874f57ba10000000750ee39f1000000080141a9b100000006dd37b33100000006c628f74100000005690875f1000000056a9b937100000004d2dfac61000000067abec871000000056925c2e100000005a740eb1100000004d2f8172100000003b2cd9731000000033c63de610000000447f35e8100000003f83fc40100000002dd205191000000026961ac6100000002697a1731000000014e657801000000036d73b271000000031dc017f10000000213cde911000000018ee20061000000018efa6b21000000009f98ee61000000022e50a75100000001de9a580100000000ef3dfe11000000009f824521000000009f95cdc1000000000000000,0xf011001c11004240804180228188030002000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,13],⟨[0,1],[]⟩⟩,[(1597,.height 4),(1597,.height 5),(1597,.height 6),(5623,.height 7),(9324,.vote 1 2),(56920,.vote 2 3),(1203,.vote 3 4),(5592,.vote 4 5),(16549,.vote 6 7)],0x100000009e48c850100000008ba9a1b010000000790a7b1010000000666b5470100000007412d030100000006173a99010000000666b54701000000053cc2dd0100000006a237a70100000004ed482f0100000004bf97680100000003f1068c0100000005e989d20100000004ed482f0100000004ed482f0100000003f1068c0100000003ad72be0100000002dee1e20100000003e9174c0100000002e8de090100000002c714220100000001f883460100000001f88346010000000141c02a010000000251fa1b0100000001c8e7c60100000000e473e301000000013fd5710100000000e473e301000000005b618e01000000011224aa01000000005b618e01000000005b618e01000000000000000,0x3902001911008681140d8000a0c0008a066000c04000080000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,3,5,11,15],⟨[0,1],[]⟩⟩,[(51,.height 4),(525,.height 5),(51,.height 6),(7037,.height 7),(12602,.vote 1 2),(50273,.vote 2 3),(5313,.vote 4 5),(1625,.vote 5 6),(22523,.vote 6 7)],0x100000007a1b4ed0100000006c6701d0100000005eb2b4d01000000050fe67d0100000005e9b5c401000000050e70f401000000050fe67d010000000434a1ad01000000068075130100000004e7a5500100000004e62fc701000000040dd6090100000004c97d960100000003fd3dfd0100000003fd3dfd010000000330fe640100000003f3073e0100000003283d2e0100000002cc6dc30100000001f29e7c0100000002a717a80100000001cebdea0100000001987f32010000000192a90e010000000047c124010000000023e0920100000000074bad010000000002eb1201000000003effee01000000001e0a6e010000000002eb1201000000000000000,0x83060010a000790816104e5fd01646003aa0820b0084212d2005a4000000000000400000000000,14⟩,
  ⟨⟨[0,0,1,1,3,5,11,19],⟨[0,1],[]⟩⟩,[(1814,.height 5),(1814,.height 6),(1814,.height 7),(8322,.vote 1 2),(31122,.vote 2 3),(23517,.vote 3 4),(18772,.vote 4 5),(8187,.vote 5 6),(4639,.vote 6 7)],0x100000006b0aa62010000000614f7fc01000000057945960100000004dd93300100000004dd9330010000000441e0ca010000000441e0ca0100000003a62e6401000000037248420100000002d695dc01000000030a7bfe01000000026ec99801000000023ae3760100000001d317320100000001d3173201000000016b4aee01000000019f311001000000013764cc0100000001d3173201000000019f3110010000000159fe380100000001037eaa01000000009bb266010000000067cc440100000001d3173201000000016b4aee01000000019f311001000000013764cc01000000009bb266010000000067cc4401000000009bb266010000000067cc4401000000000000000,0x2020001000000002410080400000181002820100002480000000000000003000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,23],⟨[0,1],[]⟩⟩,[(1104,.height 5),(1104,.height 6),(2031,.height 7),(8338,.vote 1 2),(30509,.vote 2 3),(22550,.vote 3 4),(17911,.vote 4 5),(9526,.vote 5 6),(6927,.vote 6 7)],0x1000000056b1c190100000004f1d4bc0100000004788d5f0100000003ff46020100000003ff4602010000000385fea5010000000385fea501000000030cb7480100000002ed2158010000000273d9fb0100000002936feb01000000021a288e010000000215182b0100000001bb66be0100000001bb66be010000000161b5510100000001814b4101000000012799d40100000001a5f19401000000014c4027010000000139ecfd8100000000e03b908100000000ae527701000000007436fa0100000000dd19900100000000bd83a001000000005ec1d001000000003f2be001000000003f2be001000000000000000,0xe242000100000000110480100101008000180800240024048104800000d400202000020000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,27],⟨[0,1],[]⟩⟩,[(1469,.height 5),(1469,.height 6),(2408,.height 7),(7932,.vote 1 2),(34221,.vote 2 3),(18767,.vote 3 4),(18680,.vote 4 5),(9344,.vote 5 6),(5710,.vote 6 7)],0x100000006c82ee401000000062f3b9e01000000059648580100000004fd55120100000004fd551201000000046461cc01000000046461cc0100000003cb6e860100000003a1673f01000000030873f90100000003327b4001000000029987fa01000000028a5e2401000000021b722501000000021b72250100000001ac86260100000001d68d6d010000000167a16e0100000001cad9d20100000001a0d28b01000000015bedd30100000001154dfd8100000000ceae28010000000089c9700100000001503a380100000000fc2baa0100000000540e8e01000000007e15d50100000000540e8e01000000000000000,0x1000068e0000120424200505290000c50042840000850800040100000000001800000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,3,5,11,31],⟨[0,1],[]⟩⟩,[(1459,.height 6),(2700,.height 7),(7024,.vote 1 2),(31008,.vote 2 3),(19494,.vote 3 4),(18342,.vote 4 5),(11659,.vote 5 6),(7585,.vote 6 7),(729,.both 5 6)],0x100000005a01110c1000000052913a3c100000004b21636c1000000043b18c9c100000004336e933100000003bdf9978100000003c10a7a21000000034a0d0d210000000328ee27a100000002b3792bf100000002cceddae10000000255f06de10000000271cee551000000020facd351000000020facd35100000001af1332a100000001c26d6f510000000161d3cea100000001b77f3e910000000157b129910000000154a046f100000000f40df94100000000e7be2c01000000009a7ec80100000000867415e1000000002cd63ea1000000002cc798a1000000000000000,0x1200000d300000002818480100481090000001a40084a005001001204200000014408404010000000000003000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,37],⟨[0,1],[]⟩⟩,[(3773,.height 6),(4501,.height 7),(39178,.vote 2 3),(23344,.vote 3 4),(23031,.vote 4 5),(1258,.nested 2 3),(629,.successor 3),(2929,.both 4 5),(1357,.successor 5)],0x100000008869f2b1100000007bb0dc061000000069dc67951000000059f4e3dc100000005390fde81000000043781a6d100000004df10dc9100000003dd843e9100000003dd7e2ad1000000030b97cf8100000002cfab75d10000000257b06f91000000054a1836d100000004736c0ee1000000041318106100000003299447710000000257aba00100000001c1c0b80100000002cfaf95710000000275b3c6e10000000167d6c2d1000000010dde27a100000001c1c5df8100000000b3e6b001000000037427e2d100000002cfa50f1100000002695d15b100000001c1c5df81000000010dda080100000000b3e6b00100000000b3eacfa1000000000000000,0x20600001c64001c1cb00000060000008000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,11,39],⟨[0,1],[]⟩⟩,[(3768,.height 6),(4541,.height 7),(39756,.vote 2 3),(23712,.vote 3 4),(22107,.vote 4 5),(1235,.nested 2 3),(618,.successor 3),(2935,.both 4 5),(1329,.successor 5)],0x1000000088de3653100000007c0da2e2100000006a306fde100000005a408e041000000053d504431000000043b46efa100000004e3566c2100000003e145f82100000003e14bdb31000000031025a68100000002d2be61b1000000025b3a68f10000000588cb2591000000047b0f792100000004344d0b6100000003307bc811000000025e33fd0100000001c70bb30100000002d2c8f7110000000278c0e021000000016a44e33100000001102e8d6100000001c718edb100000000b7cac80100000002d1236b7100000001c2a9acb1000000010e6c840100000000b43e940100000000b4492961000000000000000,0x4180000719000e0cb00000060000008000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,11,45],⟨[0,1],[]⟩⟩,[(3614,.height 6),(5174,.height 7),(41273,.vote 2 3),(23572,.vote 3 4),(19996,.vote 4 5),(1446,.nested 2 3),(3367,.both 4 5),(1560,.successor 5)],0x100000009277ba771000000083d7aaea100000007339d03e10000000623c7b0410000000600f2653100000004d8e3316100000005998812a10000000471790ea100000004715b24b1000000032aa55b21000000033b3fefb100000002b158f3f100000005eaa8e0b100000004ed81a82100000004af0b5e6100000003a29df71100000002810a72010000000204fca201000000033b46e31100000002d3dcf021000000019da1b4b10000000136382161000000020505523100000000cecb740100000002c5ab2281000000020505523100000000cecb740100000000ced26761000000000000000,0x80010800c151000000000200000,6⟩,
  ⟨⟨[0,0,1,1,3,5,11,47],⟨[0,1],[]⟩⟩,[(3592,.height 6),(5142,.height 7),(40879,.vote 2 3),(23787,.vote 3 4),(20266,.vote 4 5),(1437,.nested 2 3),(3346,.both 4 5),(1550,.successor 5)],0x10000000918ff49e100000008306e0a41000000072830d1b1000000061a09a18100000005f77b1d1100000004d13e82f10000000590a901b1000000046a6ebdb1000000046a6e5d210000000325ae71c100000003362b91a100000002ad1d722100000005f3e6935100000004e5bee1c100000004c3229941000000039ce7d3e1000000027d265a010000000201d6f80100000003362a8ee100000002cf5d1fc1000000019b15882100000001344cc5410000000201d5b49100000000cd8930010000000201d5b49100000000cd89300100000000cd882d41000000000000000,0x4000840060a88000000000200000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,3,5,11,55],⟨[0,1],[]⟩⟩,[(3838,.height 6),(3838,.height 7),(43448,.vote 2 3),(21755,.vote 3 4),(27122,.vote 4 5)],0x1000000074ab3fa01000000066f17460100000005937a920100000004b7ddde0100000004eec50b0100000004132857010000000480f6b10100000003a559fd0100000004b7ddde0100000003b7a70c01000000036e72d00100000002dc0a580100000004b7ddde0100000003dc412a0100000003b7a70c0100000002dc0a580100000002dc0a5801000000022507c2010000000292d61c01000000022507c20100000001b739680100000001496b0e0100000001496b0e0100000000db9cb40100000001496b0e0100000000db9cb401000000000000000,0x80000448000c120001000300000000100000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,11,63],⟨[0,1],[]⟩⟩,[(3977,.height 6),(3977,.height 7),(4808,.vote 1 2),(46402,.vote 2 3),(17925,.vote 3 4),(22911,.vote 4 5)],0x1000000078e4f1b0100000006aabe450100000005c72d6f0100000004e39c9901000000051c80ce810000000438eff88100000004aab8638100000003c7278d8100000005b06bc00100000003e94a1401000000038e43580100000002f68d740100000004e39c990100000004000bc30100000003da1e4a0100000002f68d7401000000031c7aed010000000238ea170100000002aab282010000000238ea170100000001c721ac010000000155594101000000015559410100000000e390d60100000000e390d601000000000000000,0x20004800000400000000000004000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,11,75],⟨[0,1],[]⟩⟩,[(19187,.height 7),(39115,.vote 2 3),(7609,.vote 4 5),(1281,.nested 2 3),(4446,.successor 3),(7611,.both 4 5),(14181,.both 5 6),(6569,.successor 6)],0x1000000104a30def10000000ebd9d5fa10000000f71f8ae510000000cbb147f610000000e0e6034e10000000d249613210000000c8c219dd10000000bd15732a100000009a103d09100000007cd78fc1100000008b74556e100000006c0372cd10000000980eb7b0100000007cd65e3f100000006c01ca4a100000006c01a88a1000000042655ca11000000033c91d2210000000b499aa5910000000a5fe028d10000000762ed7b0100000005cefeff0100000005cee720d100000002d201fc0100000006646f36e1000000057ab157e100000002bd5b738100000001d396d00100000001d383b7e1000000000000000,0x14c0000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,11,79],⟨[0,1],[]⟩⟩,[(18223,.height 7),(35896,.vote 2 3),(14274,.vote 4 5),(3739,.successor 3),(7479,.both 4 5),(13934,.both 5 6),(6455,.successor 6)],0x10000000fa0acb0210000000e1202dfd10000000f8c5f95610000000cfabc00010000000de5356e010000000d2c868a110000000cd1fb80510000000bec4559510000000909e18c7100000007988c268100000008245461f1000000068a0a0f110000000944787511000000079889f7c1000000068a07d7e1000000068a06c8f10000000401c44e61000000031c1de4c10000000c7cccc8a10000000a0481fe010000000764513a110000000587fb40210000000587f885b100000002a15ed00100000005623c61a100000001cb6a302100000001cb680161000000000000000,0xc00420000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,11,91],⟨[0,1],[]⟩⟩,[(20603,.height 7),(50106,.vote 2 3),(18630,.vote 4 5),(576,.nested 2 3),(288,.successor 3),(9797,.both 5 6)],0x10000001341e694d10000001100cdc3d100000011a9eaea610000000f50196451000000111777dd210000000ed240f1310000000fea968c810000000da55f0b810000000cf646b4210000000a9c7658310000000bddde9e310000000986da5e0100000008be5311b1000000077ccb04c100000007b050d0110000000697feb32100000005e8d34c1100000004d0812f210000000df5bc12110000000cc8d997510000000a7b62621100000008b1e1aca100000006e85ea301000000049ae9c2010000000386af02110000000259cac821000000000000000,0x4000010000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,11,95],⟨[0,1],[]⟩⟩,[(19576,.height 7),(52141,.vote 2 3),(17661,.vote 4 5),(658,.both 1 2),(353,.successor 3),(9611,.both 5 6)],0x1000000123005adb1000000101e41c7510000001156061be10000000edf38bfb1000000119191beb10000000ef71d73010000000f63a25fb10000000d153dcd710000000c45887e210000000a427441d10000000b1e612be1000000091124bc01000000088676c3d100000007252e9741000000075159ad21000000062a240fd100000005a5afc3f1000000047e7f77e10000000f4d43da510000000c542380b10000000b661882a1000000085a24a851000000069038b801000000046025d001000000024e5de9e1000000000000000,0x8000020000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,11,111],⟨[0,1],[]⟩⟩,[(18475,.height 7),(55988,.vote 2 3),(4722,.nested 2 3),(3148,.successor 3),(10998,.both 4 5),(5095,.successor 5),(1574,.successor 6)],0x10000000f583dfe210000000ddaa27c810000000e555527210000000be005a3210000000dfb24ea610000000bdfec49c10000000ca97d7e310000000a8e3e9e31000000093c6358e10000000698e463a10000000698d7890100000005471d5eb10000000d037fe9e10000000a8e32fbc10000000ae714e3c100000008cbd899a1000000054716e80100000003f5512e010000000a8e26eba100000008cbdea2010000000547122ae100000003f55659c10000000698e318b100000002a38b740100000002a3909fc1000000000000000,0x800100000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,3,5,11,127],⟨[0,1],[]⟩⟩,[(18957,.height 7),(68544,.vote 2 3),(12499,.vote 4 5)],0x1000000131146ef0100000010f2e9b80100000010f2e9b8010000000ece95678100000010b74ecec10000000e1bc8b3010000000ed48c81010000000cb03830810000000ed48c81010000000a97d213010000000a97d21301000000087974dc010000000cb62f4a010000000a97d213010000000a97d21301000000087974dc01000000087974dc01000000065b17a5010000000bfd6b7c010000000a91daf981000000087974dc01000000065b17a501000000065b17a501000000043cba6e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,5,13,2],⟨[0,1],[]⟩⟩,[(1147,.height 4),(3977,.height 7),(6121,.vote 1 2),(25608,.vote 2 3),(20626,.vote 3 4),(17003,.vote 4 5),(8981,.vote 5 6),(13255,.vote 6 7),(116,.successor 3),(1068,.both 5 6),(2098,.both 6 7)],0x1000000065c8bf4e100000005c8dada41000000051f24ef410000000494323501000000043e1450e100000003b3360b8100000003eed13fc1000000035b0bb04100000002f4052f21000000027cc0ad41000000028bd3d6410000000221dae6c1000000029bbbfb510000000256ce8fd100000002246479b100000001c6e9099100000001853bea81000000012a4bdf4100000001fa702371000000018779445100000000e36e10710000000135a0ecf100000000e37741910000000074573f41000000036854d9c1000000030ecf5ec1000000024e7df8c100000001a7ad6ee10000000189aeb3410000000122a8322100000000e58f4fe100000000f4a278e100000000c4d52901000000010676316100000000a40eeb71000000006261cc6100000000419d60c100000000c4d6910100000000419a67810000000041a1c201000000000000000,0xe70e20000248100c020000000001ef480620380070008001007cf49e01000e203c00f0000f0000003c840008020000040000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,13,3],⟨[0,1],[]⟩⟩,[(1094,.height 4),(1094,.height 5),(3237,.height 7),(5880,.vote 1 2),(26206,.vote 2 3),(21225,.vote 3 4),(17589,.vote 4 5),(9557,.vote 5 6),(13024,.vote 6 7),(39,.successor 3),(1055,.both 6 7)],0x1000000068ebd7d3100000005f6dd2f61000000054f6e9ca100000004b9c63f01000000048aeb481100000003f30afa410000000416c78ca1000000037caf4ea1000000031ed9f9b1000000029f9b338100000002ba6a9de1000000023f9f11e100000002c2708e71000000026d962b310000000245665ea100000001dfb2046100000001a11da721000000014128392100000002072b9241000000018c5cac7100000000efdd3271000000014b5f664100000000efdd327100000000814ac46100000002ef1c9521000000023350692100000001ad3a86910000000177843d210000000119aee83100000000db15843100000000f5e4ee9100000000bbbec4c100000000fa623631000000009c771971000000005de2bc31000000003e92b06100000000bbcc2c01000000003e996401000000003e996401000000000000000,0x7384e01400804902008010000000001e7200c40700038004000801ef0bc02000c407003800078000000079c9c20010040000080000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,3,5,13,5],⟨[0,1],[]⟩⟩,[(4824,.height 7),(16098,.vote 1 2),(25653,.vote 2 3),(19783,.vote 3 4),(12478,.vote 4 5),(6423,.vote 5 6),(7157,.vote 6 7),(98,.both 1 2),(98,.successor 3),(1432,.both 4 5),(2668,.both 5 6),(3286,.nested 6 7)],0x1000000066b6ee12100000005ea3e0a41000000057fbaa98100000004cfc6b00100000003da21d4e10000000352826b81000000041fd1fec1000000036fdd4d8100000002a67574410000000267edf6c10000000243422941000000020ff27b8100000002b12ec9410000000267e0ad81000000022d370ee100000001b7f16d61000000015ffaeb410000000107fe0081000000022d2c0ea100000001b7e0fc0100000000dbf75721000000012544bb2100000000dbf58bc10000000058014c01000000039bb387810000000317c034010000000293cc28c1000000020fd81d810000000133e96cc10000000107ee9781000000018bd8e6e1000000015fdf86c100000001253be5e100000000dbee2f610000000083f7ad410000000057fb6881000000015fdc3b010000000107e5e4010000000057f7c6810000000083f0cac10000000057f65701000000000000000,0x32029808000000e048c00000000018000000000000006401020000180000000000000000000000002,6⟩,
  ⟨⟨[0,0,1,1,3,5,13,7],⟨[0,1],[]⟩⟩,[(596,.height 4),(596,.height 5),(2597,.height 7),(14977,.vote 1 2),(25071,.vote 2 3),(19756,.vote 3 4),(14891,.vote 4 5),(8908,.vote 5 6),(12014,.vote 6 7),(21,.successor 3),(575,.both 6 7)],0x100000004c7610f01000000045b93670100000003eaf36ea1000000038190db01000000036470118100000002f8a269810000000310f0e2a100000002a5233aa1000000026f86d5510000000214c85581000000022107198100000001c8b1c1e10000000217e2766100000001d1d1d12100000001bbf058910000000174aa2921000000015a752d21000000010e5ac121000000016e478841000000011389087100000000ba5328610000000104046c3100000000ba53286100000000761e38610000000132f9c12100000000ccaa592100000000775e903100000000665718c100000000886bcc31000000005546fa71000000003329a03100000000221e506100000000664f680100000000221a780100000000221a7801000000000000000,0x7099cff98399400a4a0100060000000003c0f01e73300e26021e1c4081ef7300070010200e000400000000000607c06c981000020000006c80018010000000000781ffd01cd9a0e022000600000e0380eecd23811007640003b9980018010200010000000000000,21⟩,
  ⟨⟨[0,0,1,1,3,5,13,9],⟨[0,1],[]⟩⟩,[(8390,.height 7),(6356,.vote 1 2),(48172,.vote 2 3),(10899,.vote 3 4),(7923,.vote 4 5),(5625,.vote 6 7),(167,.both 1 2),(2443,.both 4 5),(4552,.both 5 6),(5473,.nested 6 7)],0x100000009071d430100000008215740a1000000070c1c3d71000000063fd711610000000710666b0100000005b7a38da100000005fa94f7c100000004df066a51000000042556e811000000037774ac5100000003c8ba3e6100000003189256310000000468acac8100000003e773e5e100000003e0900d11000000031887dcf100000002210c634100000001e3f5e08100000003cfc1d1d10000000303765d01000000018c42db11000000020d777131000000018c3861d100000000a6e97e0100000004214bb401000000035cdf2f2100000003b697eb9100000002ee7e1d2100000001d3fdc46100000001774a9b3100000001f44d8af100000001774021f1000000009622e481000000025852698100000001c241ffa1000000009618cae100000000e1146e5100000000961069e1000000000000000,0x7000001c0804180861200a0c008848010008000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,3,5,13,11],⟨[0,1],[]⟩⟩,[(1346,.height 4),(1346,.height 5),(7556,.height 7),(10507,.vote 1 2),(56548,.vote 2 3),(4650,.vote 4 5),(16793,.vote 6 7),(1254,.both 6 7)],0x1000000098aca12810000000865977a81000000075b148631000000065f08a1f10000000880c1e02100000006644ec3b1000000063884ff11000000053f1c2bb100000006f7c0b181000000050940e581000000050e870741000000040fd6d54100000005deca63c1000000050940e58100000004e2bd42a1000000040fd6d54100000003fbb01b810000000328c8714100000003e8d9ad5100000002ea2ab8310000000207ea2dc100000002e016bce10000000207ea2dc1000000016de095c100000001e1a66e8100000001811b143100000001084efd5100000000c08f163100000000c08f1631000000004d0745c100000000e70e6401000000004d04cc01000000004d04cc01000000000000000,0x40e820086c101c140c5819c003c2006104c00c00080000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,13,13],⟨[0,1],[]⟩⟩,[(6609,.height 7),(22817,.vote 1 2),(44032,.vote 2 3),(7070,.vote 3 4),(2478,.vote 4 5),(10986,.vote 6 7),(80,.both 1 2),(1162,.both 4 5),(2164,.both 5 6),(2602,.nested 6 7)],0x100000006c7dc9f11000000060fad673100000004fc2e21a10000000494dc8af100000005999d12c1000000046fc48881000000044cce3b0100000003e5801b3100000004503be6210000000367a96c2100000003615cdaa100000002e7eb69c100000003979099e10000000373c811a1000000030bda0da100000002e814fc410000000279f618c10000000211f34b8100000002916906c1000000022a21d4b10000000173edb3810000000197c78e210000000174096a8100000000e5484a0100000001c3effa010000000164c2dd9100000000b262c75100000000edf7dbc100000000b27419b1000000004762b781000000011d668a0100000000d605f9c1000000004752b4c1000000006b17c6210000000047609041000000000000000,0x4004345060030a06281bd00200081000060000010581000c240817c400c00e00000000208000000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,13,15],⟨[0,1],[]⟩⟩,[(531,.height 4),(531,.height 5),(2881,.height 7),(15854,.vote 1 2),(29159,.vote 2 3),(18807,.vote 3 4),(14128,.vote 4 5),(8111,.vote 5 6),(9503,.vote 6 7),(494,.both 6 7)],0x10000000514e34a4100000004a413e541000000043344804100000003c2751b4100000003ad085601000000033c38f1010000000351a5b64100000002e0d6514100000002a8df7c810000000247414081000000025a9a270100000001fb0fc9c1000000023fc51ac100000001ee5ce78100000001df30ce21000000018ed28a41000000018404c8810000000133ab94410000000180e81c11000000011f44d07100000000c76e54c10000000119e0776100000000c76e54c1000000008aa9b0c100000000b62f8e41000000005b12b781000000004be925f1000000001e5832c1000000005b26f601000000001e625201000000001e625201000000000000000,0x200024044000000392034b488183004e640c9b0106009d901000c10000000000000008000000004000080080000008910090100000c9488a548208006d350d58430010200000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,3,5,13,19],⟨[0,1],[]⟩⟩,[(917,.height 5),(917,.height 6),(2159,.height 7),(15818,.vote 1 2),(22773,.vote 2 3),(23174,.vote 3 4),(16646,.vote 4 5),(10091,.vote 5 6),(7505,.vote 6 7)],0x1000000052fb7050100000004bd796a01000000044b3bcf0100000003d8fe340100000003d8fe34010000000366c099010000000366c0990100000002f482fe0100000002da46af0100000002680914010000000282456301000000021007c80100000001ff17d80100000001c152db0100000001a7168c010000000169518f0100000001838dde01000000012b8c920100000001947dce01000000013c7c820100000000dc033e0100000000f713f40100000000b94ef701000000007b89fa0100000000ec1ec70100000000b7a6290100000000d1e27801000000009d69da01000000004eb4ed010000000034789e010000000034789e01000000000000000,0x80480000100000000120090942404200008000000000530000000000000004924000200022c0200004000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,13,23],⟨[0,1],[]⟩⟩,[(446,.height 5),(446,.height 6),(2554,.height 7),(13057,.vote 1 2),(23482,.vote 2 3),(22641,.vote 3 4),(16610,.vote 4 5),(11179,.vote 5 6),(9584,.vote 6 7)],0x100000004b51ebe010000000452877c0100000003eff03a01000000038d58f801000000038d58f801000000032ac1b601000000032ac1b60100000002c82a740100000002bb67da010000000258d0980100000002659332010000000202fbf0010000000225c6300100000001dcb4220100000001cff188010000000186df7a010000000193a21401000000013dcd6c010000000170d7d401000000011b032c0100000000c52e8401000000012448380100000000db362a010000000092241c010000000059523601000000004c8f9c01000000002647ce0100000000198534010000000019853401000000000000000,0x4a00900001000000000118410804a108048c0000092400000000000002400000000000000009600000001200000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,13,27],⟨[0,1],[]⟩⟩,[(307,.height 5),(307,.height 6),(2774,.height 7),(15055,.vote 1 2),(26516,.vote 2 3),(18803,.vote 3 4),(15775,.vote 4 5),(10866,.vote 5 6),(9597,.vote 6 7)],0x100000004b768ae0100000004567a3a0100000003f58bc60100000003949d520100000003949d52010000000333aede010000000333aede0100000002d2c06a0100000002c9f7e1010000000269096d010000000271d1f6010000000210e382010000000245e7490100000001f689e70100000001edc15e01000000019e63fc0100000001a72c8501000000014f069a01000000017228be01000000011a02d30100000000c1dce801000000013d75880100000000ee182601000000009ebac40100000000464448010000000034b3360100000000119112010000000011911201000000000000000,0x109008000000009404248016002900080c01480000d000600c0000024800000000000000001240480000009812120001528000000000182000000000000020000000000000002,8⟩,
  ⟨⟨[0,0,1,1,3,5,13,31],⟨[0,1],[2]⟩⟩,[(114,.height 5),(31923,.vote 1 2),(38239,.vote 2 3),(1400,.vote 3 4),(5537,.vote 4 5),(3381,.vote 5 6),(7350,.vote 6 7),(1693,.both 5 6),(3261,.both 6 7),(7101,.late 2 8)],0x100000007dd182c91000000070eabef91000000059a14634100000006074d1b3100000006a4bf5ee100000006002e5211000000050a8dea91000000053fbc5cc10000000539b79a61000000046535fd4100000004a6a181c100000003ed0b0b010000000288056101000000032b0981b1000000022e4a5111000000029abb04d100000002cae37ed10000000241708081000000029cb62e110000000264bdc66100000001adf2e051000000015128a4b10000000150727e9100000000e970fd21000000014ba18fa1000000006e8e8641000000006e848321000000000000000,0xc910c0080008000020000000200000006000000000c01880440010000000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,3,5,13,31],⟨[0,1,2],[3]⟩⟩,[(33368,.vote 1 2),(40015,.vote 2 3),(2571,.vote 3 4),(3180,.vote 4 5),(5548,.vote 6 7),(1208,.both 1 2),(2309,.both 5 6),(4302,.both 6 7),(7498,.late 3 8)],0x1000000063ff3d6e10000000532b32391000000051df8855100000005ce237a8100000004c984b40100000004960638410000000449656a0100000004e5aa61a100000003fe28dcd100000003d3b1b6c10000000359053aa100000002db72d7f100000002e6a384d100000002696af2c10000000260150c41000000029d4b1b91000000021fc8886100000002f73f4f01000000027df1a1b100000001ac80cf91000000014dbf8ea1000000011b5c816100000000c8f832c1000000016298bbc1000000008dd822e1000000008dd54021000000000000000,0x2220000000000000222000080100002,6⟩,
  ⟨⟨[0,0,1,1,3,5,13,31],⟨[0,1,2,3],[]⟩⟩,[(609,.height 5),(609,.height 6),(1771,.height 7),(35332,.vote 1 2),(20366,.vote 2 3),(19382,.vote 3 4),(8570,.vote 4 5),(7894,.vote 5 6),(5467,.vote 6 7)],0x10000000344224b0100000002ee9e340100000002ee9e340100000002991a1d0100000002991a1d010000000243960601000000023229930100000001dca57c0100000001ee11ef0100000001988dd8010000000196f3b0010000000164487f010000000152dc0c01000000012030db0100000001319d4e0100000000ed85aa01000000013337760100000000ef1fd20100000000aa3b1a0100000000caacc4010000000098019301000000006556620100000000688ab2010000000022d8e6010000000022d8e601000000000000000,0x812484a00491204201484c8480000040090084011008400100080006,7⟩,
  ⟨⟨[0,0,1,1,3,5,13,37],⟨[0,1],[]⟩⟩,[(2874,.height 6),(4115,.height 7),(22195,.vote 1 2),(24705,.vote 2 3),(21936,.vote 3 4),(16757,.vote 4 5),(3316,.vote 5 6),(183,.both 1 2),(2678,.both 4 5),(1240,.successor 5)],0x1000000088e85881100000007d1d10fa100000006e4c1f35100000006405778810000000525ca3a31000000045d1309010000000567235341000000047076a2e1000000032c94834100000002e40d1ec100000002cb9971e10000000283120d610000000463f089010000000411c170410000000388a4c2d100000002e43084a10000000224420101000000019b33558100000002e41626a1000000023fa3444100000000f6b24ac1000000022451d671000000019b42963100000000a482420100000002e41ed7510000000291ecf16100000002243bdd71000000019b3046b100000000f6ad6a0100000000a4739c0100000000f6ba1d4100000000a47fcfc1000000000000000,0xe1adadaa6d52060000000308000070d6510020000,7⟩,
  ⟨⟨[0,0,1,1,3,5,13,39],⟨[0,1],[]⟩⟩,[(892,.height 6),(5627,.height 7),(32264,.vote 2 3),(25675,.vote 3 4),(27448,.vote 4 5),(2649,.vote 5 6),(2498,.both 4 5),(1157,.successor 5),(1789,.slope 6 7)],0x10000000732f22fe1000000067db05a8100000005cf44e60100000004fe29b14100000003e72933410000000331e75de1000000040d89fec10000000331ed4ac100000001ff14efa100000001b2651f4100000001b260b4a10000000165b0e44100000003f25654f1000000030bae43f100000002dac9d1f100000001ff2a35910000000119027a0100000000cc4e3f0100000002a7d349c10000000218ead0c100000000e616e041000000020e7b92f1000000017f90319100000000996876010000000265b7ed21000000017f90319100000000e61cb10100000000996876010000000099714b41000000000000000,0x3e00636230000000000440000f0350000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,13,45],⟨[0,1],[]⟩⟩,[(2578,.height 6),(4105,.height 7),(21653,.vote 1 2),(35193,.vote 2 3),(21021,.vote 3 4),(11358,.vote 4 5),(175,.both 1 2),(2560,.both 4 5),(1186,.successor 5),(170,.slope 6 7)],0x1000000071e8e4931000000066a1c9a6100000005877495f100000004ea37e801000000048956d05100000003c968d2c10000000432b5df710000000361093801000000038cec5f6100000002aa47ed010000000249842061000000020426150100000004409d50a100000003f20a43810000000354ba237100000002b7874601000000021a498381000000017d04488100000002c3c78a61000000022684530100000000ebf52d01000000020c38df710000000189300181000000009d4c8e01000000020c22e67100000001891db201000000009d3de80100000000ebdc0461000000009d404001000000000000000,0xc2a0c043000004000003044040000,6⟩,
  ⟨⟨[0,0,1,1,3,5,13,47],⟨[0,1],[]⟩⟩,[(2400,.height 6),(3999,.height 7),(4517,.vote 1 2),(43760,.vote 2 3),(22810,.vote 3 4),(18695,.vote 4 5),(2452,.both 4 5),(1136,.successor 5),(231,.slope 6 7)],0x100000006df360d41000000062d4a5c810000000531a90d4100000004b4d30a01000000046095074100000003ad36c80100000003f912cf81000000033c4caa61000000036b300281000000028956a081000000023632040100000001eaed9f41000000048a0ae74100000003c257da81000000035cbb9791000000029521434100000001fe7e09010000000167eaac01000000029b752181000000020f27298100000000e1eb48810000000204d32061000000017886c8a100000000969ab001000000017874792100000000968c0a0100000000969df081000000000000000,0x60103000070d610002f01cb8400010040000000010000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,3,5,13,55],⟨[0,1],[]⟩⟩,[(1673,.height 6),(4027,.height 7),(18275,.vote 1 2),(32591,.vote 2 3),(23515,.vote 3 4),(18740,.vote 4 5),(1177,.slope 6 7)],0x1000000056a2a660100000004c7165a0100000003d27848010000000380ee420100000004704159010000000365c04001000000032f643c0100000002b515330100000002d88f3b0100000002357b2f01000000028705350100000001e3f12901000000032f643c0100000002ddda360100000002769aefc100000001e3f1290100000001926723010000000140dd1d0100000001e93c24010000000197b21e0100000000f49e1201000000014628180100000000f49e120100000000a3140c0100000000f49e120100000000a3140c01000000000000000,0x3002000038000000000000000000010000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,13,63],⟨[0,1],[]⟩⟩,[(1744,.height 6),(3918,.height 7),(7851,.vote 1 2),(40399,.vote 2 3),(21944,.vote 3 4),(23057,.vote 4 5),(1087,.slope 6 7)],0x10000000560ecad0100000004beeef30100000003cbf25c01000000037af37f0100000004701a4901000000035ff3e0010000000329f4a20100000002b076568100000003ce8b6601000000028a8ff201000000028a211b0100000001e82361010000000329f4a20100000002d8f5c501000000027556d70100000001e823610100000001e9387a8100000001473ac08100000001e5f92e010000000194fa510100000000f2fc97010000000143fb740100000000f2fc970100000000a1fdba0100000000a1fdba01000000000000000,0x10001800001c2a10000170190000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,13,77],⟨[0,1],[]⟩⟩,[(11831,.height 7),(24973,.vote 1 2),(37119,.vote 2 3),(6217,.vote 3 4),(1235,.vote 4 5),(319,.both 1 2),(1865,.successor 3),(4664,.both 4 5),(8689,.both 5 6),(3091,.successor 6)],0x10000000b8cf4c0d10000000a836e83810000000a072775a100000008e8660eb100000007a4c23e3100000006864c3e21000000085715c84100000006c7768c9100000005ba30178100000004e4c57771000000044955c4c10000000449573081000000069274eb7100000005a8b253c10000000573f59f1100000004495f111100000002a7cc22d100000002188925a1000000079ca5a3b1000000067e9ad1f100000003d738ef4100000004c04b824100000003d73f7fc100000001f41b5801000000040195af610000000301343081000000011e789aa100000001adb78be1000000011e7ddb01000000000000000,0xa602221010000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,13,79],⟨[0,1],[]⟩⟩,[(10958,.height 7),(26707,.vote 1 2),(36693,.vote 2 3),(6631,.vote 3 4),(1423,.vote 4 5),(1888,.successor 3),(4374,.both 4 5),(8150,.both 5 6),(3176,.successor 6)],0x10000000b297eb6a10000000a2f32b481000000099e0f1ed100000008658612910000000709163fe1000000060eca3dc100000007c03e6301000000065b1c46f100000005632be9a1000000048b1f2d6100000003f5679a0100000003f56439a1000000063917bd310000000550fb33a100000004fee5134100000003f54db4010000000271ad85e100000001eb4bd9c100000007ce7ce8c100000005ff200261000000037c886a6100000004cf0c31d1000000037c75a5b100000001bd4a240100000002dcd64191000000010cbc9781000000010cad93c1000000000000000,0x6022101000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,13,95],⟨[0,1],[]⟩⟩,[(11122,.height 7),(28376,.vote 1 2),(37878,.vote 2 3),(8153,.vote 4 5),(1507,.vote 5 6),(2320,.successor 3),(6482,.both 5 6),(4163,.successor 6)],0x10000000ad838dd2100000009dc6517210000000a60bcd08100000008c1708db100000008cea63e8100000007d2d278810000000961f706a100000007c1cca9f100000007abd4a1410000000638e1efe100000005db2aec810000000571b4c8c100000004aab02c6100000003e393738100000003e38792e1000000031c6cc591000000031c76baa1000000025551f84100000007c6e333c1000000061888afe100000003e373b311000000031c64f40100000002554bb701000000018e327a01000000018e2a1541000000000000000,0x892400000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,13,109],⟨[0,1],[]⟩⟩,[(12113,.height 7),(5746,.vote 1 2),(62465,.vote 2 3),(1111,.vote 3 4),(11298,.vote 5 6),(404,.both 1 2),(646,.nested 2 3),(323,.successor 3),(5895,.both 4 5)],0x10000000b8862d1110000000a547f10810000000aaf0d93510000000944ec18d10000000a5aada7a100000008f08cd31100000009a5a32ba1000000082f1c3c71000000076da7c2310000000611599311000000061c57383100000005674aca610000000a41f20a3100000008df52a861000000083b90c2f100000007004d7311000000054e7fe10100000003fd2f5701000000071586945100000005a941920100000002d7252861000000063e6d34b1000000052705f7b100000002b51c8601000000021f2f3431000000016a1b7361000000000000000,0x400080000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,13,111],⟨[0,1],[]⟩⟩,[(12143,.height 7),(69208,.vote 2 3),(1208,.vote 4 5),(10930,.vote 5 6),(352,.nested 2 3),(176,.successor 3),(5983,.both 4 5)],0x10000000b4d943e710000000a064cada10000000a48ff445100000008f29e57510000000a6505ee61000000090ea32d9100000009ad33d7210000000856d2ea2100000007831ebc910000000613892c91000000062f8a5b310000000577bdbf610000000afb65021100000008e3bd6de100000009159639f100000007155f0891000000055e8cc40100000004082bd70100000007199f4d2100000005be35502100000002d50e05610000000729ef0141000000052fed0b7100000002b6d3fa01000000016f834261000000000000000,0x8001000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,3,5,13,127],⟨[0,1],[]⟩⟩,[(12194,.height 7),(54387,.vote 2 3),(17560,.vote 4 5),(15859,.vote 5 6)],0x10000000da0bb3c010000000c43dbb6010000000c43dbb6010000000ae6fc30010000000c43dbb6010000000ae6fc30010000000ae6fc3001000000098a1caa01000000098a1caa01000000082d3d2401000000082d3d240100000006d05d9e01000000082d3d240100000006d05d9e0100000006d05d9e0100000005737e180100000005737e180100000004169e9201000000082d3d240100000006d05d9e0100000004169e920100000005737e180100000004169e920100000002b9bf0c01000000000000000,0x1000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,15,2],⟨[0,1],[]⟩⟩,[(6014,.height 7),(25185,.vote 2 3),(19769,.vote 3 4),(19787,.vote 4 5),(8832,.vote 5 6),(11080,.vote 6 7),(122,.successor 3),(1786,.both 4 5),(3327,.both 5 6),(4097,.nested 6 7)],0x10000000862f1c2e100000007a0d317410000000648bf970100000005ff99b381000000052deae98100000004a667e76100000004d423d0610000000448df5921000000038ebeaf0100000002ffbcfb91000000031324bba100000002921d2a61000000034e38085100000002ffd5bc210000000278e3a7110000000224764a2100000001b6b7a77100000001491001e10000000224731ce1000000011237134100000001123f9951000000006db10e010000000599f2e7e1000000050eacc34100000003db246d8100000002b8cb286100000002921b212100000001d7fa7701000000017fd14a910000000193390aa100000001490a006100000001b6c1941100000001123ba72100000000a47d0471000000006dade5e10000000149116f81000000006dae34a1000000006db50641000000000000000,0xcc400020400000001800001ec03881c03c0300c000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,15,3],⟨[0,1],[]⟩⟩,[(5708,.height 7),(24325,.vote 2 3),(19771,.vote 3 4),(20082,.vote 4 5),(9441,.vote 5 6),(12609,.vote 6 7),(106,.successor 3),(1543,.both 4 5),(2875,.both 5 6),(3541,.nested 6 7)],0x100000007caa9a8910000000746f5cb01000000060ef0a78100000005c122f621000000050be1f4a100000004882e171100000004afadf4410000000428bb7201000000038811e91100000002fdd6bff1000000030e7cba3100000002905e0001000000033a338a4100000002e7dc5ef1000000027a8090910000000222f441f100000001c4370f310000000156c8616100000001fe77bed100000001117e7591000000011178bcb1000000007bff2a01000000045efacf010000000355272421000000025a31da110000000238beca010000000198154111000000014bd9acf1000000015c7fa731000000011c608201000000017b2cb6a100000000ecf658f1000000008e392631000000005eca0d61000000011c60a1e1000000005ecc6741000000005ec7d361000000000000000,0x198800120100020000007000100003d801c41e00f007007000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,3,5,15,5],⟨[0,1],[]⟩⟩,[(3768,.height 7),(15579,.vote 1 2),(26019,.vote 2 3),(19870,.vote 3 4),(13537,.vote 4 5),(7674,.vote 5 6),(8517,.vote 6 7),(966,.both 4 5),(1800,.both 5 6),(2269,.nested 6 7)],0x1000000051ef02da100000004b52a8c8100000004517772c100000003d97f2ec1000000033e2e810100000002d468dfe1000000034dc4c48100000002d1bc72c10000000239b43ee100000001ff95780100000001f8bd822100000001c267b9c1000000024ce8488100000001ebc8671100000001d28ac3b100000001742fdd510000000133292dc100000000ee6972810000000149c6a99100000000b5690ef100000000b56390b10000000055c602010000000279b667c1000000022ca124c100000001cbc9bb81000000017aa46ac100000000d360710100000000c115b3c100000001274f259100000000f112452100000000d138bdb1000000009dc0d851000000005cba28c10000000042dd6e8100000000b20c1f41000000003b5ad6c1000000003b5671c1000000000000000,0x72000900800000000f600620f1c81800060000000000030000000000040000000000000191040000800001a200881800300000080000000000000000100000000000000002,8⟩,
  ⟨⟨[0,0,1,1,3,5,15,7],⟨[0,1],[]⟩⟩,[(3452,.height 7),(6536,.vote 1 2),(26501,.vote 2 3),(20025,.vote 3 4),(17086,.vote 4 5),(10577,.vote 5 6),(13301,.vote 6 7),(484,.both 4 5),(902,.both 5 6),(1137,.nested 6 7)],0x100000004d68fdc410000000474d1358100000003f596124100000003ad41b301000000035f6e3a4100000002fdaf9381000000032a3b6a0100000002cf9a1ec100000002836b960100000002398d56e1000000023620110100000001ee2764c1000000022ac302e100000001e1af05e100000001cf6219e10000000183a074c10000000179a0b521000000012a6f9d4100000001151cd84100000000bff5ba8100000000bfed070100000000847722010000000116ee090100000000bdbd96c10000000069ec5fe10000000060c1fec10000000078ca3e61000000004f0b5eb1000000002e76e02100000000218159410000000059398b01000000001dbf4c41000000001dbaf281000000000000000,0x3c339e7cffce0664d0c3002201000800400000007e07f80f73270469003800e079ccc001800810f87c7bdcce04406200f32403cc800c1e733000c000040f79cce0000e0038001000401007000000000000000000000000041fc0000000000000000000000000000000,23⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,3,5,15,9],⟨[0,1],[]⟩⟩,[(9323,.height 7),(8603,.vote 1 2),(52440,.vote 2 3),(3531,.vote 3 4),(4722,.vote 4 5),(9819,.vote 6 7),(2202,.both 4 5),(2409,.both 5 6),(5132,.nested 6 7),(1818,.slope 5 6)],0x100000008aa4e0c9100000007a433c2b1000000068847b1d100000005857992710000000743cf7c71000000055f7a21c100000005851120710000000455a0767100000005124e2631000000037ad6a03100000003b0dc175100000002cf2e6f110000000555279211000000047ee54c01000000049592c92100000003a9c3e79100000002cefa11510000000266f3a8a10000000326ffbf8100000001d4d7f59100000001d4d6d55100000000efcf9a010000000326cc49c100000002324689110000000257dd87c100000001a054aac100000000fb904ba10000000091ca706100000001c623fb2100000001523ce69100000000875474a10000000195c9cc0100000000874390e1000000008742aa41000000000000000,0x40e000086c100c180c58198026100c303180180004000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,15,11],⟨[0,1],[]⟩⟩,[(8120,.height 7),(10711,.vote 1 2),(52393,.vote 2 3),(859,.vote 3 4),(4602,.vote 4 5),(16935,.vote 6 7),(1250,.both 4 5),(2329,.both 5 6),(2800,.nested 6 7)],0x10000000827f8e1c100000007424923610000000678b59a41000000058ccfa1c1000000072fc30ba100000005a5d02be100000005878dce8100000004b3441a81000000058f90e541000000044728abe100000004602936010000000394015441000000050c9fd24100000004471f5db10000000441dd8a710000000393f95a61000000033a62105100000002ada03ca1000000029c7a26c100000001c9ffbfc100000001c9fa6e81000000013069b00100000001c17842a1000000017ff61e8100000000f3f0e76100000000bffddda100000000bffa8ad1000000004cccdca100000000e65e6f01000000004ccb07e1000000004cc85f41000000000000000,0xa0760c0106c100381a018b106581040ac0a0801860960400f50202081000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,15,13],⟨[0,1],[]⟩⟩,[(3528,.height 7),(15520,.vote 1 2),(28944,.vote 2 3),(18972,.vote 3 4),(14190,.vote 4 5),(7854,.vote 5 6),(8330,.vote 6 7),(522,.both 4 5),(972,.both 5 6),(1168,.nested 6 7)],0x100000004de960861000000047abf32810000000419496cf100000003aead7e41000000036d8c1d410000000309b5476100000003499dc64100000002dc5342410000000271f86ba1000000021f1c1581000000023da3932100000001f52d2ac10000000237a3df7100000001dd0c1aa100000001eb8f6e61000000018e491441000000016cd259c1000000012e1793810000000120f655b100000000c71af78100000000c72b508100000000870a500100000000e9ef5e4100000000c02a024100000000600e3ac10000000069d982d100000000501850b1000000002002f38100000000602127c100000000200853c10000000020108041000000000000000,0x6000482220000009d901a5a40191802732064d80918027643200018300002001000000000800000002000010020000001040120200001929052a410c013b286a6c49848181000000000000000000000000000000000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,3,5,15,15],⟨[0,1],[]⟩⟩,[(160296,.height 7),(773272,.vote 1 2),(1352085,.vote 2 3),(944276,.vote 3 4),(648208,.vote 4 5),(512326,.vote 5 6),(571888,.vote 6 7),(7378,.both 4 5),(13746,.both 5 6),(16525,.nested 6 7)],0x1000000e543c90ee1000000d36931e381000000c0cad58b41000000af75f45a41000000abdcea41010000009a025315a10000009c9dc83cc10000008b29df72810000008549b5ada1000000745f1c7ae1000000760f158c6100000065b7966a010000006927152fd1000000580a708ac100000057eb68f181000000475a1c768100000051d83b5861000000420a8126c100000028fcb5e80100000023ad15bf0100000023ad0c0c810000002022a482010000000a9f4d6a81000000054fa8e401000000046d06e20100000001c53822c1000000054fa5024100000001c5389e8100000001c533c541000000000000000,0x1ffe8348e8c0480800000000003cfdfefffef5663a538695209fdfffc8400fe7fcffefff7fffddb5ee3a98f17027fcffdffff7480bfe7ff3ffcfff9fffbffffef6eb9ce003f7ffc00d8067bfff92180003f7f2007efc8017800b000ffff87a96780001fc00004e7bfffff62989800bff3ffcfff9fff9fffcffff3fffe7fffcffffcffffdffffff7fc8841fcff3fe7fcffdffffff78400fe60000005fffb4cd2c8ce41001fc0000679fbffffb5dce74b2339007efffff4202f3f9fe7fe7ff7fffde5ef3ce9670005fe7fcffdffffb510077f9ff9ffe7ffcfffcfffe7fff7ffff7edf7cf3802feffff005df00c7fff8e89c0000003ffe78003fe0000000007fffc7a2ce00004007ffff3fe0400f3e7cfffffffcc005fffff8006000000002,53⟩,
  ⟨⟨[0,0,1,1,3,5,15,19],⟨[0,1],[]⟩⟩,[(393,.height 5),(393,.height 6),(2753,.height 7),(7359,.vote 1 2),(25138,.vote 2 3),(22660,.vote 3 4),(19267,.vote 4 5),(11691,.vote 5 6),(10347,.vote 6 7)],0x100000004e0ced301000000047b8e6a0100000004164e010100000003b10d980100000003b10d9801000000034bcd2f01000000034bcd2f0100000002e68cc60100000002db4e5b0100000002760df20100000002814c5d01000000021c0bf401000000025452b10100000001fa50b30100000001fa50b30100000001a04eb50100000001ab8d200100000001518b2201000000012482d00100000000ca80d20100000000ec4ab901000000009d872601000000006531c301000000004eb4ed010000000059f3580100000000437682010000000021bb410100000000167cd60100000000167cd601000000000000000,0x14d21010000012202000000034710c00d342120269800480010d4e000201a620a900b699a080d3000000d4e0048048000080000000000000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,3,5,15,23],⟨[0,1],[2]⟩⟩,[(18874,.vote 1 2),(21307,.vote 2 3),(20497,.vote 3 4),(17193,.vote 4 5),(8995,.vote 5 6),(5061,.vote 6 7),(143,.successor 3),(1,.both 3 4),(1321,.both 5 6),(2594,.both 6 7),(4013,.late 2 8)],0x1000000054b06d9c100000004dc4f336100000003dc5ab85100000003ee7e242100000003745c7f3100000003435b05e10000000326abdbf100000002fb1ed04100000002ccf2d311000000025e3f12310000000265f724410000000207b58a21000000017274191100000001728ebd41000000012471182100000001217679c1000000015fe950b1000000010955d661000000014a0e30d100000000d88fcdd1000000007f320e41000000005c1afd41000000011be09bd100000000f36492610000000079a5d79100000000511fdbe1000000005124daa1000000000000000,0x2400000000000000000900000801008001000000000000004000000000000000000000000000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,15,23],⟨[0,1,2],[3]⟩⟩,[(20171,.vote 1 2),(23540,.vote 2 3),(22476,.vote 3 4),(15734,.vote 4 5),(8955,.vote 5 6),(3605,.vote 6 7),(49,.successor 3),(1331,.both 5 6),(2711,.late 3 7),(1429,.late 3 8)],0x100000004c4daa34100000003caed6d4100000003d5285541000000037985814100000003441d44c10000000315453ae100000002dfdcfe6100000002b1692fe1000000023c5c8d51000000025a0682c100000001ea942aa10000000170c552d1000000016ff38571000000012ab4d4f1000000011e2da5e1000000014711367100000000f54b56e100000001470c303100000000cc686711000000007aa6ed010000000051c49e01000000011e2c645100000000f54650a1000000007aa5ab710000000051c21ae10000000051c21ae1000000000000000,0xc0000000000000000080000000404002000400000000000042000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,15,23],⟨[0,1,2,3],[5]⟩⟩,[(6265,.vote 1 2),(28805,.vote 2 3),(24090,.vote 3 4),(19692,.vote 4 5),(8948,.vote 5 6),(3283,.vote 6 7),(159,.successor 3),(105,.successor 4),(1459,.both 5 6),(2867,.both 6 7),(4328,.late 5 8)],0x1000000049be8b2110000000433ac8c81000000033e7be1c100000002eb79b9410000000395064f310000000326c813a100000002a54c17f100000002738d1dd10000000239713c410000000219e42d0100000001e0ea26d10000000193568851000000017b223e510000000139b3783100000001669e0811000000010cf5a98100000001667bc7a100000000e0163ab100000000866e7c710000000059a610e10000000139c7e2c1000000010cf1fa6100000000867edde10000000059a987c100000000599eeae1000000000000000,0x2000024024a0100100000108400040c28900001000000400020100800000000000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,15,23],⟨[0,1,2,3,5],[7]⟩⟩,[(1213,.vote 1 2),(29666,.vote 2 3),(22977,.vote 3 4),(21805,.vote 4 5),(10440,.vote 5 6),(5761,.vote 6 7),(258,.both 3 4),(1317,.both 5 6),(2455,.both 6 7),(4108,.late 7 8)],0x100000004132602c10000000340629e2100000002f259e0010000000349ad3e51000000032060b62100000002c0e1da91000000028a813a3100000002541cd541000000022d9753410000000174dd999100000001782df1d1000000012819ded100000001274050b1000000017fbb35710000000122cd3841000000014f9bc44100000000e842c6e100000000855ce1f10000000068e91161000000011b517d6100000000f2dc1f210000000079748a010000000050fb15810000000050e5f421000000000000000,0x840133338b8779ef3dcf3787be1f79f79f37c3ef87f0f8fee7923c00020000042400000200010c00000008000000002,15⟩,
  ⟨⟨[0,0,1,1,3,5,15,23],⟨[0,1,2,3,5,7],[]⟩⟩,[(1404,.height 5),(1404,.height 6),(1404,.height 7),(47324,.vote 2 3),(23490,.vote 3 4),(18775,.vote 4 5),(2811,.vote 5 6),(3388,.vote 6 7)],0x100000003c40ce001000000034b8b4401000000034b8b440100000002d309a80100000002aade740100000002325cd801000000025a880c0100000001e206700100000001b9db3c01000000016984d401000000016984d40100000001192e6c01000000014159a00100000000f1033801000000014159a00100000000c8d804010000000078819c01000000005056680100000001192e6c0100000000f10338010000000078819c0100000000505668010000000050566801000000000000000,0x1bb61177e2a4f78dcf3e1ef3cf87ecc0e380200000,13⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,3,5,15,27],⟨[0,1],[2]⟩⟩,[(23615,.vote 1 2),(29119,.vote 2 3),(13710,.vote 3 4),(14200,.vote 4 5),(6095,.vote 5 6),(4167,.vote 6 7),(1568,.both 5 6),(2922,.both 6 7),(4605,.late 2 8)],0x10000000621221881000000059d6211810000000485eb26a10000000495e2038100000004286e416100000003eb772c4100000003be9bd6810000000387c9c181000000030f649081000000028ef0a38100000002e3f71e410000000266cf4b4100000001a31d82e100000001a4b50a41000000015dec18610000000157427d610000000180d8618100000001398ad4c10000000187635d2100000001002257d1000000009698fb21000000006c9752410000000167e57e61000000012109548100000000605c3041000000006050f401000000000000000,0x124a1800000000000200000000000000018000000000209080121200010000000000000002,8⟩,
  ⟨⟨[0,0,1,1,3,5,15,27],⟨[0,1,2],[3]⟩⟩,[(31837,.vote 1 2),(37946,.vote 2 3),(7699,.vote 3 4),(6914,.vote 4 5),(1185,.vote 5 6),(3177,.vote 6 7),(1938,.both 5 6),(3611,.both 6 7),(5692,.late 3 8)],0x1000000058fab0381000000048386e7010000000449f81b8100000004d7e75061000000043bbaa67100000003e3ea4cb100000003a0271c2100000003c85b510100000003149a0c110000000346d94ee100000002ac266c2100000002061eba610000000208158d8100000001b097330100000001a859a11100000001dbbbac61000000018397a8e100000001e3d11b11000000013ca2126100000000ba3501f100000000864337e100000001b40fa741000000015c7e6071000000007711392100000000770b3d41000000000000000,0x2280001000300008000000c00002020082001800002,8⟩,
  ⟨⟨[0,0,1,1,3,5,15,27],⟨[0,1,2,3],[5]⟩⟩,[(6671,.vote 1 2),(33500,.vote 2 3),(19385,.vote 3 4),(18401,.vote 4 5),(8714,.vote 5 6),(4203,.vote 6 7),(1574,.both 5 6),(2932,.both 6 7),(4621,.late 5 8)],0x10000000517fdb4410000000499f2df8100000003c18fb0510000000360de6d410000000408f49c81000000038ae9c7c100000002cb0bd4e100000002912ddaa1000000029f7be7210000000268ed41c100000001fd4f7e6100000001a622996100000001a622996100000001586f6b81000000018224c2e1000000013a9bf7410000000188d875a10000000101139a510000000097223341000000006cf9fa81000000012210fa610000000121ff52410000000060a802410000000060af4dc1000000000000000,0x49184084000000a024000000400000000000000000002,6⟩,
  ⟨⟨[0,0,1,1,3,5,15,27],⟨[0,1,2,3,5],[7]⟩⟩,[(32334,.vote 2 3),(20842,.vote 3 4),(22125,.vote 4 5),(10212,.vote 5 6),(6185,.vote 6 7),(140,.nested 2 3),(1295,.both 5 6),(2412,.both 6 7),(4455,.late 7 8)],0x1000000047c007b4100000003d1eb3c31000000036fb1720100000003b58e7481000000037fa632e100000002cdbe74c1000000028f7acc9100000002ab3ddda1000000026bb1f4a100000001c63d782100000001c36efdb10000000186f716110000000178d4d4a10000000193208431000000014d98cee1000000017b4a97b100000001023d945100000000b46c96c1000000007f0ba98100000000ee950c6100000000ee8ef821000000004f817be1000000004f8c0061000000000000000,0x621b34cb1dcece5c773c38f480f121180000000000000004210400000002,12⟩,
  ⟨⟨[0,0,1,1,3,5,15,27],⟨[0,1,2,3,5,7],[]⟩⟩,[(2418,.height 5),(2418,.height 6),(2418,.height 7),(53591,.vote 2 3),(18939,.vote 3 4),(18967,.vote 4 5),(1250,.vote 6 7)],0x1000000053b08f801000000047174f701000000045f93540100000003900972010000000488844901000000036280f381000000036fea2dc100000002a4428f0100000002f8f99201000000026e9da601000000026e9da60100000001e441ba010000000219e6a301000000018f8ab70100000002296fb0010000000159e5ce0100000000cf89e201000000008a5bec0100000001e441ba010000000159e5ce01000000008a5bec01000000008a5bec01000000000000000,0x240010044400,6⟩,
  ⟨⟨[0,0,1,1,3,5,15,31],⟨[0,1],[2]⟩⟩,[(19362,.vote 1 2),(25842,.vote 2 3),(17365,.vote 3 4),(16293,.vote 4 5),(9226,.vote 5 6),(4976,.vote 6 7),(1112,.both 5 6),(2072,.both 6 7),(3752,.late 2 8)],0x1000000050da5fc0100000004a24d840100000003bf40f28100000003cb9c9401000000036dcd9301000000033c217201000000031d8f1a8100000002f03e6501000000029add85010000000231dbac81000000026570820100000002077c2001000000018147d9c1000000017dd7568100000001442aff81000000013901718100000001567d7d810000000116030401000000013f51410100000000d870278100000000948d7b810000000068d8370100000000ccf37b01000000004452960100000000444e4f01000000000000000,0x2120a8c0000001000000000240400000000000000000000000000001800400000000000090121100048012000000100000000000000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,3,5,15,31],⟨[0,1,2],[3]⟩⟩,[(22856,.vote 1 2),(29091,.vote 2 3),(16327,.vote 3 4),(13642,.vote 4 5),(6210,.vote 5 6),(3951,.vote 6 7),(1366,.both 5 6),(2545,.both 6 7),(4012,.late 3 8)],0x100000004e4500e4100000003f0d6547100000003febe86410000000394afff81000000035f92b001000000034331893100000003136e468100000002aa8e1f01000000023aa4b6e1000000027a0128010000000217ab3561000000016d368ee1000000016e98fe810000000130ed8a01000000012b1e8531000000014f5477210000000111340aa1000000015509253100000000df314d31000000008343efd1000000005ea55ba100000000fbbb22810000000053e953610000000053e87bc1000000000000000,0x108800000400010000000000000000020048000000000400000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,15,31],⟨[0,1,2,3],[5]⟩⟩,[(6899,.vote 1 2),(31199,.vote 2 3),(20630,.vote 3 4),(19255,.vote 4 5),(9399,.vote 5 6),(4669,.vote 6 7),(1332,.both 5 6),(2482,.both 6 7),(4135,.late 5 8)],0x100000004961f1ae10000000425099881000000035ad9f0f100000003045407c100000003a3e9b4610000000332d43201000000028cff576100000002590e3841000000025748356100000002309469c100000001dbe54481000000018bb37b81000000018bb37b81000000014386e3610000000166d8d1c10000000123e45c41000000015fa582e100000000e98df5b1000000009318efa1000000006906234100000000f58200010000000051d815c10000000051d1d481000000000000000,0x1224204200000000104240000000000300040000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,15,31],⟨[0,1,2,3,5],[7]⟩⟩,[(32850,.vote 2 3),(21019,.vote 3 4),(21629,.vote 4 5),(10836,.vote 5 6),(6632,.vote 6 7),(972,.both 5 6),(1811,.both 6 7),(4251,.late 7 8)],0x1000000046734024100000003a44274b1000000034b4f2b4100000003a4576431000000036fdefcc100000002e3e6882100000002adaa78010000000299689861000000026cd59ee10000000200a8e7b100000001f486b5a100000001b32ec681000000019c90c4d100000001b655728100000001622e6c21000000016a802f310000000102ad047100000000d53c327100000000933c04e100000000b3219041000000003bb66261000000003bb4cb81000000000000000,0x445308ec384c61203000000000000000002102000000000006,10⟩,
  ⟨⟨[0,0,1,1,3,5,15,31],⟨[0,1,2,3,5,7],[]⟩⟩,[(1891,.height 5),(1891,.height 6),(1891,.height 7),(55695,.vote 2 3),(19190,.vote 3 4),(18220,.vote 4 5),(1222,.vote 6 7)],0x1000000041dbe4d010000000380c3c70100000003728f0f0100000002d040c401000000039612db0100000002ad4a920100000002bdaa7701000000021b5c2c0100000002531f130100000001e6eae10100000001e6eae101000000017ab6af0100000001af27fa010000000142f3c80100000001b0d0c801000000010e827d0100000000a24e4b01000000006c343201000000010e827d01000000006c343201000000006c343201000000000000000,0x30000840200e41000,8⟩,
  ⟨⟨[0,0,1,1,3,5,15,37],⟨[0,1],[]⟩⟩,[(1306,.height 6),(5020,.height 7),(33928,.vote 2 3),(25977,.vote 3 4),(25742,.vote 4 5),(3185,.vote 5 6),(2424,.both 4 5),(1123,.successor 5),(1295,.slope 6 7)],0x1000000073b7a0e81000000068b95f60100000005e256670100000005176a1f010000000408a36e010000000358bf5581000000042de85e010000000358ca4301000000022efdc98100000001e494b20100000001e4937e81000000019a2a670100000003aefc63c1000000033360a00100000002e9a7d501000000022f0e3cc1000000014fb6620100000001054c1701000000020922870100000000df57410100000001743b16c10000000094e33c0100000002db9bcd4100000002537cf88100000001fed410c1000000017428c74100000000df3ee1010000000094d496010000000094e5a301000000000000000,0x7804d230000011000078e20000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,15,39],⟨[0,1],[]⟩⟩,[(1131,.height 6),(5165,.height 7),(34106,.vote 2 3),(26041,.vote 3 4),(25754,.vote 4 5),(2818,.vote 5 6),(2412,.both 4 5),(1117,.successor 5),(1458,.slope 6 7)],0x1000000071a70c441000000066b61f00100000005c2ec000100000004f8fa788100000003eb9b1381000000033c8c3f4100000004109a3a81000000033c83cb810000000214372ec100000001ca1f858100000001ca24c7c100000001800d1e8100000003f6490b210000000317848c2100000002e859a2a100000002143df1610000000135fde90100000000ebeb8201000000020694888100000000de42a9810000000172737c61000000009433740100000002509d8bc10000000172612ce100000000de373501000000009424ce01000000009428ef81000000000000000,0x3c04d23000001880001f1d500000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,15,45],⟨[0,1],[]⟩⟩,[(1172,.height 6),(4838,.height 7),(5290,.vote 1 2),(38973,.vote 2 3),(24814,.vote 3 4),(20246,.vote 4 5),(2302,.both 4 5),(1067,.successor 5),(1300,.slope 6 7)],0x100000006742bc4e100000005cd10734100000005338abf51000000046b7cde8100000003cb36d0c100000003241b7f2100000003d462d6d10000000309e957d100000002dd5f246100000002093fe2f100000001c287ea61000000017bcfe3c100000003992fb2910000000323f6d21100000002ba696d810000000209264071000000017bbe5b0100000000ee52be0100000001ef04f74100000000d427f7c100000001617e5471000000008d644a0100000001e54f3991000000016190a3f1000000008d72f001000000008d672cc1000000000000000,0x1c0a180003c390000f8790000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,3,5,15,47],⟨[0,1],[]⟩⟩,[(1565,.height 6),(4306,.height 7),(1074,.vote 1 2),(34933,.vote 2 3),(26467,.vote 3 4),(24672,.vote 4 5),(2841,.vote 5 6),(2249,.both 4 5),(1042,.successor 5),(849,.slope 6 7)],0x100000006e8c77e71000000064589b5c100000005a8763d8100000004ec23532100000003f0e657a1000000034da88ef10000000413702ee1000000034da7dbe10000000300402151000000023956264100000001f4422c5100000001af2c64a10000000408aea061000000034545dce100000002f6bf09210000000230f8eb7100000001a6d4a101000000011cabfa0100000001e3a684e100000000cf4c61a100000001596b26c1000000008a2ffa01000000015958d741000000008a215401000000008a25bea1000000000000000,0xf0548c00003c720001f076d000000040000000200000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,15,55],⟨[0,1],[]⟩⟩,[(1261,.height 6),(3856,.height 7),(2732,.vote 1 2),(32752,.vote 2 3),(25677,.vote 3 4),(28864,.vote 4 5),(3560,.vote 5 6),(1297,.slope 6 7)],0x10000000590d16b0100000004fe6b6401000000046c055d0100000003d99f560100000003d99f56010000000347394f010000000347394f0100000002b4d34801000000026b9c9b0100000001d936940100000002226d41010000000190073a0100000003253c23010000000292d61c0100000002226d41010000000190073a010000000146d08d0100000000fda13301000000016e11610100000000dba4070100000000dba4070100000000926d5a0100000000db8e0e0100000000925eb401000000000000000,0x38110000038c00003e3d4620c600000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,15,63],⟨[0,1],[]⟩⟩,[(1170,.height 6),(3648,.height 7),(6756,.vote 1 2),(37014,.vote 2 3),(23847,.vote 3 4),(24554,.vote 4 5),(1772,.vote 5 6),(1239,.slope 6 7)],0x1000000052bc4470100000004a1ec31010000000418141b01000000038e3c0501000000039d8327010000000313ab11010000000313ab11010000000289d2fb010000000313ab110100000001fffae50100000001fffae501000000017622cf0100000002f6247901000000026c4c630100000001fffae501000000017622cf01000000017622cf0100000000ec4ab90100000001589c370100000000cec4210100000000cec421010000000089d816010000000089d81601000000000000000,0x40100001c284020017864000040010000000020000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,15,79],⟨[0,1],[]⟩⟩,[(8261,.height 7),(46766,.vote 2 3),(14714,.vote 3 4),(14400,.vote 4 5),(2601,.vote 5 6),(1423,.successor 3),(3298,.both 4 5),(6144,.both 5 6),(2394,.successor 6)],0x10000000abb9140e100000009fedda8810000000838255e0100000007c6df5d41000000055958cc41000000049ca533e100000005e65012c100000005672b3ec1000000040fa7a4a1000000036cce18410000000307805ca100000003077d3841000000049d1d1f4100000004376f76c10000000315d71b4100000002fbf9eae100000001d7af59010000000172649101000000049b44e3b100000002a0d7139100000002a0deb191000000014fb66201000000025fb3edc100000000ca8f474100000000ca955f41000000000000000,0x6000440000120410000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,15,95],⟨[0,1],[]⟩⟩,[(8120,.height 7),(51208,.vote 2 3),(9703,.vote 3 4),(17722,.vote 4 5),(3208,.vote 5 6),(2249,.both 1 2),(1207,.successor 3),(4498,.both 5 6),(2084,.successor 6)],0x10000000a5a1fabd100000009d96a382100000009d9674fc1000000083af32b81000000061259fbb100000004fe0960c10000000726a4c5e1000000061256604100000004fdf4cde10000000473cc26e100000003e9b3a82100000003e9b0bfc1000000048519d9b10000000370cb741100000002e6a2cd11000000025c7a2611000000024b2f5ba100000001c10b1f4100000004b8cfad21000000030918d291000000020612f401000000015961f80100000001144b7d41000000000000000,0x3001180000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,15,111],⟨[0,1],[]⟩⟩,[(9343,.height 7),(55525,.vote 2 3),(9216,.vote 3 4),(9329,.vote 4 5),(11577,.vote 5 6),(271,.nested 2 3),(135,.successor 3),(4604,.both 4 5)],0x10000000bd19012810000000ad5bd5a81000000096215458100000008a02a168100000007ff81a7c100000006f80da44100000007720d7181000000066a9c098100000005c9b8834100000004ff59516100000004c26bba410000000434ff568100000008da6189b10000000771fecb8100000006f4ccad810000000573510a41000000042193bf01000000031a30fd01000000046b2c4d81000000022dd6108100000003fdc5606100000002169c5a01000000011ace5981000000000000000,0x200400000008000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,15,127],⟨[0,1],[]⟩⟩,[(9429,.height 7),(59092,.vote 2 3),(4055,.vote 3 4),(19223,.vote 4 5),(8201,.vote 5 6)],0x10000000bc29191010000000ab4cd820100000009efe83c01000000091c260781000000097be48701000000086e207801000000086e20780100000007605c690100000007605c6901000000062f7636010000000652985a010000000544d44b010000000698342d0100000005b8d800010000000544d44b010000000437103c010000000437103c0100000003294c2d010000000544d44b0100000003294c2d0100000003294c2d01000000021b881e01000000000000000,0x800000100000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,3,5,19,2],⟨[0,1],[]⟩⟩,[(15969,.height 7),(10223,.vote 2 3),(26419,.vote 3 4),(23641,.vote 6 7),(49,.successor 1),(149,.nested 2 3),(5244,.both 3 4),(2522,.successor 4),(2532,.both 5 6),(10489,.nested 6 7),(2762,.slope 5 6)],0x100000010b1478a810000000efe0e8f0100000009cb3d57010000000b9c0ffd010000000891a67f41000000080a7e0b010000000758122501000000070528dbe10000000b032a4b41000000084194d9c10000000636efb64100000005319b9ca10000000758170201000000088d82d08100000004e4edc68100000004e38be601000000061ff7e3e100000003acc81e0100000007c206c74100000005831a3f0100000004153f64c1000000030fed7621000000030ff38a6100000001399170010000000a9b408f81000000098369690100000006bcccac0100000003f810d501000000035b41f24100000006b9ab4cc10000000494e02a2100000002be7d72410000000221afa5010000000449a1548100000001d66e140100000003100c4be10000000139a53e0100000004e65a0d81000000030ff5688100000001d65e90c1000000013992ee81000000013997cb81000000000000000,0x40300102000020048000000002000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,3],⟨[0,1],[]⟩⟩,[(14511,.height 7),(13104,.vote 2 3),(29056,.vote 3 4),(21913,.vote 6 7),(2,.successor 1),(83,.nested 2 3),(4698,.both 3 4),(2228,.successor 4),(1417,.both 5 6),(9551,.nested 6 7),(3438,.slope 5 6)],0x10000000f0d8f02710000000e06dccf3100000008de61a7810000000a45a213210000000750f4d1f100000006c300441100000006648bbe7100000005d694438100000009712606e100000006f294206100000005197b7aa1000000042d0c8d0100000006a6cf9e3100000007c25f1d51000000046f2aadf1000000046f151851000000058b14f53100000003536f472100000007056be5c100000004fd1d185100000003b1edd50100000002c5790d4100000002c58e2c51000000011bd0400100000008de4344a100000005d69ec88100000003111730e1000000028343ece1000000058fcf2821000000039f267dc100000001f55d3b710000000167870a6100000003e140d55100000001a9a9c45100000002c58c5531000000011bcec721000000046f338e7100000002c57e999100000001a99fd5d1000000011bc3caa1000000011bd4b041000000000000000,0x21060018301080801200000000040000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,5],⟨[0,1],[]⟩⟩,[(1953,.height 5),(4451,.height 7),(8864,.vote 1 2),(31172,.vote 2 3),(29244,.vote 3 4),(7435,.vote 4 5),(10422,.vote 6 7),(1002,.both 1 2),(1819,.both 3 4),(942,.successor 4),(2696,.both 6 7)],0x100000006c196fce1000000064bbed2e10000000574d7801100000004cd396ee100000003643dfd3100000002dcd9fec100000003b5dd3cf1000000030e3e722100000003ff967cf1000000034610a1510000000255715141000000022eb84041000000037df522d1000000030e3744a1000000022ebb45b100000001befcade1000000022eb2b191000000014f3967010000000295e3a7a100000001f6de8d510000000146afcc01000000011763da4100000001175e4b91000000006fc2af01000000037debfed1000000030e2f4521000000022eb46ab100000001bef6f76100000001f6c894510000000117518ac100000001beea66d100000001870de02100000000df7338b100000000a795f86100000001174bfc11000000006fb4090100000001175b7051000000006fc06601000000006fbbf3e1000000000000000,0xc2300000041141088000018000000000018b88608c3118318c000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,3,5,19,7],⟨[0,1],[]⟩⟩,[(1958,.height 5),(2803,.height 6),(1958,.height 7),(9708,.vote 1 2),(31416,.vote 2 3),(30513,.vote 3 4),(8338,.vote 4 5),(10637,.vote 6 7),(1824,.both 3 4),(845,.successor 4)],0x10000000730f7ee010000000690954c01000000050870460100000004d06cdc0100000003f0573c0100000003804e100100000003804d98010000000310446c01000000044db72e01000000034849b60100000002c59264010000000230303401000000031044e4010000000310464c0100000001f82bda0100000001c0278001000000023031600100000001501cec0100000002d8417a0100000001f82cca01000000018821be010000000118181a010000000118194601000000007009a4010000000310464c0100000001c027800100000001f82cca010000000118181a010000000188248e0100000000a80f66010000000118194601000000007009a4010000000118194601000000007009a40100000000700a9401000000000000000,0x18430000008203418c400000600000000000c4c23304c3130631800000000004000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,19,9],⟨[0,1],[]⟩⟩,[(2764,.height 5),(2764,.height 6),(2764,.height 7),(9473,.vote 1 2),(34586,.vote 2 3),(30993,.vote 3 4),(8446,.vote 4 5),(8210,.vote 6 7)],0x100000008f548140100000008080ba801000000071acf3c01000000062d92d00100000005c422a00100000004d6e634010000000540566401000000045319f8010000000438bdec010000000365dd8c0100000003e9a9c8010000000316c96801000000045319f80100000003b4f1b0010000000316c968010000000278a1200100000002298cfc0100000001da78d80100000002c7b54401000000020f30f001000000020f30f001000000018b64b40100000000ed3c6c01000000009e2848010000000365dd8c0100000002c7b544010000000316c968010000000278a12001000000020f30f001000000018b64b401000000013c50900100000000ed3c6c01000000009e28480100000000ed3c6c01000000009e284801000000000000000,0x1804400000020000000880000100000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,11],⟨[0,1],[]⟩⟩,[(2545,.height 5),(2545,.height 6),(2545,.height 7),(9078,.vote 1 2),(29237,.vote 2 3),(35341,.vote 3 4),(9518,.vote 4 5),(9191,.vote 6 7)],0x1000000083f93f7010000000765238e01000000068ab3250100000005b042bc01000000054f2d38010000000474bccf0100000004d5d2530100000003fb61ea0100000003e31c89010000000320f18101000000039a4c660100000002d8215e0100000003fb61ea010000000369c1a40100000002d8215e01000000024681180100000001fdb0f50100000001b4e0d201000000028f513b0100000001e56b940100000001e56b9401000000016c10af0100000000da7069010000000091a04601000000028f513b01000000024681180100000001e56b9401000000016c10af0100000000da7069010000000091a0460100000000da7069010000000091a04601000000000000000,0x40800044088800100100022284440000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,13],⟨[0,1],[]⟩⟩,[(2181,.height 5),(2181,.height 6),(2181,.height 7),(11583,.vote 1 2),(31232,.vote 2 3),(33810,.vote 3 4),(8310,.vote 4 5),(8523,.vote 6 7)],0x1000000071191830100000006565f2601000000059b2cc90100000004dffa6c0100000004a1944d0100000003e661f0010000000424c80f01000000036995b2010000000354c8fd0100000002ae635501000000031662de01000000026ffd3601000000036995b20100000002ecc97401000000026ffd360100000001f330f80100000001b4cad901000000017664ba010000000231971701000000019ffe240100000001b4cad9010000000137fe9b0100000000bb325d01000000007ccc3e01000000026ffd360100000001f330f8010000000137fe9b0100000000f9987c0100000000bb325d01000000007ccc3e01000000007ccc3e01000000000000000,0x10400000280000421000002228444000000800000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,3,5,19,15],⟨[0,1],[]⟩⟩,[(2089,.height 5),(2089,.height 6),(2089,.height 7),(12089,.vote 1 2),(30629,.vote 2 3),(34393,.vote 3 4),(8005,.vote 4 5),(8617,.vote 6 7)],0x100000006c53c7f010000000611ef9e01000000055ea2bd0100000004ab55dc01000000046f91910100000003bc44b00100000003f808fb010000000344bc1a010000000330d0010100000002916f390100000002f50bb6010000000255aaee010000000344bc1a0100000002cd3384010000000255aaee0100000001de22580100000001a25e0d01000000016699c2010000000219e6a301000000018e71f40100000001a25e0d01000000012ad5770100000000b34ce101000000007788960100000001de225801000000012ad5770100000000b34ce10100000000778896010000000077889601000000000000000,0x6040000011044400008420000011141188000000100000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,19,19],⟨[0,1],[]⟩⟩,[(3918,.height 5),(7053,.height 7),(29489,.vote 2 3),(33127,.vote 3 4),(13882,.vote 4 5),(4469,.vote 6 7),(515,.successor 1),(3650,.both 3 4),(762,.successor 4),(3135,.nested 6 7)],0x10000000b7292af410000000a6c93848100000008ac24432100000007cbf9ba0100000006c661a5e100000005e6331581000000060b8e7fe1000000052b5fef81000000085b3ec25100000006501bb1a1000000054a87a4c1000000042a7ffca100000004bb49a921000000044b376a0100000002fae479e1000000028ace3381000000042a8505b10000000275029c81000000058bea69c100000003f0e0a4e100000002eb4c9801000000023079720100000002307e7b1100000000e0309401000000058bfae48100000003f0f11fa100000002eb5d12c10000000230872da100000002308c36b100000000e03b90810000000380cc622100000002307e7b11000000015048de0100000000e030940100000000e0349b41000000000000000,0x3111c000c24462444600000014880000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,23],⟨[0,1],[]⟩⟩,[(3071,.height 5),(3071,.height 6),(3071,.height 7),(2770,.vote 1 2),(34351,.vote 2 3),(33730,.vote 3 4),(12540,.vote 4 5),(4535,.vote 6 7),(2861,.both 3 4)],0x100000009806bb7810000000884de03a100000007015042b1000000065da14f610000000595d53b9100000004e61df52100000004e61be1910000000436649b2100000006c00174210000000525f45db10000000458eb3a01000000036e9ec20100000003ea8e2db1000000039ebbe761000000027f1326910000000227388d21000000036ea3f2e1000000020f2c0e010000000476413e610000000316c84fb1000000026708bb0100000001b74f610100000001b75491e100000000afb95a010000000316c84fb100000001b74f610100000001b75491e100000000afb95a0100000001b75491e100000000afb95a0100000000afbd8121000000000000000,0x1111c000022081800000008881888181c0000004000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,19,27],⟨[0,1],[]⟩⟩,[(3168,.height 5),(3168,.height 6),(3168,.height 7),(4264,.vote 1 2),(30330,.vote 2 3),(38186,.vote 3 4),(12895,.vote 4 5),(4821,.vote 6 7)],0x10000000a447aa00100000009349140010000000824a7e0010000000714be8001000000069be50001000000058bfba0010000000604d5200100000004f4ebc00100000004d6b5600100000003e5026001000000047c124001000000038a5f400100000004f4ebc001000000043fa58001000000038a5f400100000002d5190001000000027a75e001000000021fd2c001000000032fbc2001000000025c3f8001000000025c3f800100000001c52fa001000000010fe9600100000000b5464001000000025c3f800100000001c52fa00100000000b5464001000000010fe9600100000000b5464001000000000000000,0x88c002221000002000c0000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,31],⟨[0,1],[]⟩⟩,[(2765,.height 5),(2765,.height 6),(2765,.height 7),(7643,.vote 1 2),(32011,.vote 2 3),(37877,.vote 3 4),(11189,.vote 4 5),(2983,.vote 6 7)],0x100000008f61c7b010000000808ca1601000000071b77b101000000062e254c0100000005df09d50100000004f1b770010000000540d2e7010000000453808201000000043922050100000003662e1d0100000003ea068e01000000031712a601000000045380820100000003b5499401000000031712a6010000000278dbb8010000000229c0410100000001daa4ca0100000002c7f72f01000000020f61c4010000000229c04101000000018b89530100000000ed526501000000009e36ee01000000018b895301000000009e36ee01000000009e36ee01000000000000000,0x22300094400001008180000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,3,5,19,37],⟨[0,1],[]⟩⟩,[(5174,.height 6),(3237,.height 7),(32358,.vote 2 3),(30318,.vote 3 4),(22882,.vote 4 5),(1079,.successor 1),(3015,.both 3 4),(1936,.successor 4)],0x100000008269fed810000000798ec92e1000000062687a511000000056d3e982100000004577056b1000000039e2d1c6100000003fad3d7b10000000341909d61000000057c9bb32100000003fac47d3100000002e4f29e0100000002697e9d0100000004577f086100000003facf912100000002e50d00b100000002697cb3f100000003418db41100000001cf20ca81000000039e0b7e2100000002695fe811000000017271fc010000000115d57d0100000001cf0733b100000000b938fe0100000002e5072e1100000002885aa02100000001728c5eb10000000115e5a36100000001cf19833100000000b947a40100000000b9332b61000000000000000,0x81442080000038740000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,19,39],⟨[0,1],[]⟩⟩,[(5159,.height 6),(3604,.height 7),(31905,.vote 2 3),(31760,.vote 3 4),(22660,.vote 4 5),(3357,.both 3 4),(1555,.successor 4)],0x100000009355db68100000008754317a1000000060aa58ab1000000060a9fd161000000046e376b91000000040719072100000004071aef91000000039ffc8b21000000061bcf3b61000000046e348ee10000000338e3e00100000002af6890010000000508d755c1000000046e2b04b100000003168280c100000002af641c51000000039ffaa2b100000002038e6c01000000040711656100000002af62d6b1000000019c71f0010000000135557401000000020389a6e100000000ce38f80100000002d1bbf161000000013551a321000000020389a6e100000000ce38f80100000000ce352721000000000000000,0x1055420800000c30000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,19,45],⟨[0,1],[]⟩⟩,[(4196,.height 6),(4196,.height 7),(27468,.vote 2 3),(35272,.vote 3 4),(28868,.vote 4 5)],0x100000008e8ec040100000007f8d32c010000000708ba54010000000618a17c0100000005a095100100000004b07c3801000000052888a40100000004386fcc01000000047476020100000003c063600100000003c0636001000000032052d00100000004b07c380100000004386fcc0100000003c0636001000000032052d001000000032052d00100000002583e1c0100000002d04a880100000001e031b00100000001e031b0010000000168254401000000016825440100000000f018d80100000001e031b001000000016825440100000000f018d801000000000000000,0x20a008000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,47],⟨[0,1],[]⟩⟩,[(4207,.height 6),(4207,.height 7),(29318,.vote 2 3),(37143,.vote 3 4),(25125,.vote 4 5)],0x100000008eee6c70100000007fe2ccd01000000070d72d301000000061cb8d90100000005a45bdc0100000004b3a1e201000000052bfedf01000000043b44e501000000047773638100000003c2e7e80100000003c2e7e80100000003226bec01000000052bfedf01000000043b44e501000000041325e60100000003226bec0100000003226bec010000000259d0f10100000002d22dee0100000001e173f40100000001e173f401000000016916f701000000016916f70100000000f0b9fa01000000016916f70100000000f0b9fa01000000000000000,0x8010000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,55],⟨[0,1],[]⟩⟩,[(4768,.height 6),(4768,.height 7),(5668,.vote 1 2),(39427,.vote 2 3),(31023,.vote 3 4),(3992,.vote 4 5),(5912,.vote 6 7),(4441,.both 3 4)],0x1000000096c73b481000000086e4d6721000000069d0bbaf100000006274b01e100000004f120a8510000000468b27ca10000000468b6c85100000003e0489ca10000000814d6a9e100000005dc81e2c100000004434f000100000003bae520010000000614a1daf1000000059ee121e100000003e04ce8510000000357debca100000005541802c100000003327b4001000000055408f9e1000000038d5f9cf10000000221a7800100000001993da00100000002aa06a2c10000000110d3c00100000002aa06a2c10000000110d3c0010000000110cb28a1000000000000000,0x20c010080000108a08282401c00000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,19,63],⟨[0,1],[]⟩⟩,[(4625,.height 6),(4625,.height 7),(3432,.vote 1 2),(37332,.vote 2 3),(43718,.vote 3 4),(4772,.vote 4 5),(1496,.vote 6 7)],0x100000009d21fb90100000008c97ab30100000007c0d5ad0100000006b830a7010000000633de2401000000052b391e0100000005af8ba10100000004a6e69b0100000004e90fdc8100000004229418010000000422941801000000039cf31c0100000006f864330100000005efbf2d0100000004e71a270100000003de752101000000039cf31c0100000002d5d01b010000000319ef120100000002114a0c0100000002114a0c01000000018cf78901000000018cf789010000000108a506010000000108a50601000000000000000,0x300040000040600000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,19,83],⟨[0,1],[]⟩⟩,[(23263,.height 7),(12538,.vote 2 3),(45601,.vote 3 4),(2392,.vote 4 5),(292,.successor 1),(443,.nested 2 3),(7942,.both 3 4),(7530,.both 5 6)],0x1000000147d6cc3c10000001210ca20c10000000f28a74e010000000e415df0810000000d5a2ec9a10000000c72e56c210000000b8ba3d0410000000aa45c5fe100000012e3210ca10000000f82a389010000000ba9232da10000000a6c75af010000000abe4ab3c100000009d7034361000000072147ea01000000063a0453e10000000a6c65e841000000063d7a6b41000000100a3e58410000000d383c150100000009b780352100000008c212bbd100000008c205963100000005331e9a01000000073a11f80100000004844bd10100000002b5d34ca100000001ce89fc4100000001ce7f77c1000000000000000,0x8883800080c02020800020000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,3,5,19,87],⟨[0,1],[]⟩⟩,[(22362,.height 7),(13927,.vote 2 3),(46345,.vote 3 4),(2368,.vote 4 5),(271,.successor 1),(7364,.both 3 4),(7364,.both 5 6)],0x100000013fba7350100000011a2986a810000000ebf6d9ac10000000ddd2dccc10000000cdc1d75c10000000bf9dda7c10000000b36c03a010000000a5485e2c1000000131c6344810000000efb0d5ac10000000ced3099c10000000a08e9c2010000000a6b80fa01000000098946a2c100000006e2d575810000000600a60bc10000000a08e9c20100000005f8f1f8810000001104e44b610000000ccc5f65810000000bb7dd6fe10000000874e1f9210000000874e1f92100000004ff905c01000000046adb0c4100000001c4579e8100000001c4579e81000000000000000,0x8441c000101804040800020000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,19,91],⟨[0,1],[]⟩⟩,[(19127,.height 7),(8466,.vote 2 3),(54689,.vote 3 4),(8222,.vote 4 5),(527,.nested 2 3),(8970,.both 5 6)],0x1000000131b124e8100000010fb9cf0c10000000f74fef5f10000000e5266def10000000f5c5413010000000d2640e9c10000000d484e85410000000b315ac5510000000cc26276d10000000a888a56510000000b030a92a100000008e631170100000008dff608a100000007c4e7e02100000006c0778321000000059ddf6c210000000614ca1dd1000000048e2427410000000f303604e10000000aedcf646100000009a7e003210000000808cf7cd1000000064b874501000000044674aa01000000033a7534a10000000226fe2041000000000000000,0x830000880108001000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,95],⟨[0,1],[]⟩⟩,[(18548,.height 7),(10264,.vote 2 3),(53429,.vote 3 4),(8813,.vote 4 5),(8945,.both 5 6)],0x100000012d51427a100000010c26a8ba10000000f4bed8c510000000e392f13510000000f1ec89ac10000000d1f271cf10000000cfcac8ba10000000aef19df110000000c7d1b47c10000000a6a71abc10000000ae0ff8ee100000008a8b1ed010000000895efced100000007833155d1000000067072dcd1000000055db463d100000005f9e10081000000045dc547a10000000f3e265e110000000ad1f2bb710000000add3fa7b100000007dd7a45810000000637fcd4010000000425533801000000022574ffa1000000000000000,0x106000110021000200000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,19,119],⟨[0,1],[]⟩⟩,[(20142,.height 7),(21819,.vote 2 3),(34559,.vote 3 4),(4201,.successor 1),(11740,.both 3 4),(7539,.successor 4)],0x100000013853dad4100000012c63b94c10000000f235a46f10000000dccbe1ac10000000b1f8e9f2100000009daed6f0100000009810f5f71000000082a74cfc1000000115dad49410000000c8821590100000008ba42370100000006e5d671810000000d84db07410000000c1c457b8100000007e2901fc10000000679fc30810000000a83697d4100000005116aac0100000011737471e10000000c7ab1d241000000090111a80100000006c0cd3e01000000092618d7e1000000048088d40100000002d124a581000000000000000,0x100060000080000,5⟩,
  ⟨⟨[0,0,1,1,3,5,19,127],⟨[0,1],[]⟩⟩,[(20993,.height 7),(19623,.vote 2 3),(59383,.vote 3 4)],0x1000000174ef3100100000014f655bd0100000012c4ea9801000000106c4d4501000000106c4d45010000000e13aff2010000000e13aff2010000000bbb129f0100000010451b17010000000bbb129f010000000bbb129f010000000962754c01000000106c4d45010000000e13aff2010000000bbb129f010000000962754c010000000962754c010000000709d7f9010000000dec7dc4010000000962754c010000000962754c010000000709d7f9010000000709d7f90100000004b13aa601000000000000000,0x80000000,4⟩,
  ⟨⟨[0,0,1,1,3,5,23,2],⟨[0,1],[]⟩⟩,[(14852,.height 7),(10340,.vote 2 3),(27678,.vote 3 4),(25394,.vote 6 7),(4771,.both 3 4),(2308,.successor 4),(2651,.both 5 6),(9730,.nested 6 7),(2276,.slope 5 6)],0x10000000fad037d410000000e149912a1000000092d4084510000000ae06ed21100000007fd0a82510000000864f8164100000006e2322c4100000006be0d08f10000000aa96ffcd100000007e30ef95100000006a7b4923100000005065fa29100000006e22f89410000000803b502110000000496350c61000000049468db5100000005b96acbb1000000036f44fee10000000526d5392100000002dcb277d100000002dcaf2c110000000125154c0100000009f399014100000008edb93ca1000000064c19a21100000004632e1a51000000034ecdb30100000006a7a737a10000000473cfa3610000000338753c410000000229aaf2a10000000401ea781100000001b7b39d5100000002dcb58db100000001251a66e100000002dcac65f100000001251313e100000001251070e1000000000000000,0x108060008180010140c00000000080000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,3,5,23,3],⟨[0,1],[]⟩⟩,[(13028,.height 7),(16876,.vote 2 3),(30106,.vote 3 4),(20928,.vote 6 7),(4147,.both 3 4),(1956,.successor 4),(950,.both 5 6),(8576,.nested 6 7),(3432,.slope 5 6)],0x10000000dd9998c210000000ceb9bd50100000007fca6719100000009072c339100000006dbba239100000006845680f1000000058e492a81000000050c391e11000000087fce7c01000000060af5529100000005043bc371000000038e1db73100000005fdd4703100000006f72e088100000003fda9235100000003faf73ac100000004f9b36f4100000002fc39f7c1000000047a52a7f1000000027cd9e7b1000000027cd9879100000000febed80100000007f1e19d01000000050c3177a10000000308bb3101000000020ffd3a21000000050433e351000000030eb96ea10000000207ffdf810000000111413f41000000037b921481000000017e1a1ec1000000027cd6534100000000febc47c1000000027cd6534100000000febc47c100000000febbfae1000000000000000,0x20840c00030300420281800000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,23,5],⟨[0,1],[]⟩⟩,[(6380,.height 7),(22103,.vote 1 2),(24022,.vote 2 3),(26171,.vote 3 4),(10873,.vote 6 7),(1109,.both 1 2),(2076,.both 3 4),(1038,.successor 4),(2076,.both 5 6),(4152,.nested 6 7)],0x10000000668b9f41100000005faaeb0a1000000053ace529100000004bb500a4100000004348b267100000003553f3a4100000003cc392961000000032787d501000000047372a84100000003bc4e04c100000002b5223e61000000027d850dc100000003fc05e741000000037c871341000000027d7faba100000001fdffc041000000027d850dc1000000017e7ebd81000000023dcafc81000000013ec286e1000000013ec286e1000000007f7cb80100000002fd1d169100000002bd5d2a4100000001fe13074100000001a911ad01000000023dd7dcc1000000013ecd41c100000001fe13074100000001be528f4100000000ff0983a100000000bf47f441000000013ecd41c1000000007f854d81000000013ecd41c1000000007f854d81000000007f854d81000000000000000,0x41880010180800400000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,23,7],⟨[0,1],[]⟩⟩,[(5423,.height 7),(10479,.vote 1 2),(30039,.vote 2 3),(30611,.vote 3 4),(6527,.vote 4 5),(8982,.vote 6 7),(1764,.both 3 4),(882,.successor 4),(1764,.both 5 6),(3529,.nested 6 7)],0x1000000069a477b61000000061fc76ee1000000047201682100000004a82a93e100000003d62cb3a1000000034effe281000000032cdc792100000002f6a6e8e100000003fa6d3281000000032cd5b681000000027f2d2d61000000021deaeba1000000028a66508100000002f6bd058100000001b19c740100000001b1946d01000000021deaeba100000001452daa0100000001e7a16d81000000010eea0421000000010eea0421000000006c60240100000002f6ab484100000001b187c14100000001e7b54a81000000010efa91a1000000017b6c878100000000a2a41301000000010efa91a1000000006c6d6201000000010ee3ae41000000006c5b1281000000006c5b1281000000000000000,0x182060000001090cc0844000000000000000018000c081180c0000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,23,9],⟨[0,1],[]⟩⟩,[(2232,.height 5),(2232,.height 6),(2232,.height 7),(11196,.vote 1 2),(32918,.vote 2 3),(33025,.vote 3 4),(8456,.vote 4 5),(7708,.vote 6 7)],0x1000000073be20801000000067c4f100100000005bcbc180100000004fd292001000000057ce07001000000043d962801000000043d962801000000037e033001000000037e03300100000002be703801000000033e278801000000027e949001000000037e03300100000002fe4be001000000027e94900100000001fedd400100000001bf019801000000017f25f00100000001a9b86001000000013f4a480100000000bf92f801000000007fb75001000000033e278801000000027e949001000000027e94900100000001fedd400100000001bf019801000000013f4a480100000000ff6ea00100000000bf92f801000000007fb75001000000007fb75001000000000000000,0x88800021080080040004458444000001000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,3,5,23,11],⟨[0,1],[]⟩⟩,[(1938,.height 5),(1938,.height 6),(1938,.height 7),(13591,.vote 1 2),(32958,.vote 2 3),(33341,.vote 3 4),(7523,.vote 4 5),(6772,.vote 6 7)],0x10000000647f3be0100000005a19cbc0100000004fb45ba010000000454eeb80100000004c3d3640100000003ae97b60100000003ae97b601000000030840b401000000030840b4010000000261e9b20100000002d0ce5e01000000022a775c01000000030840b40100000002995c0801000000022a775c0100000001bb92b0010000000184205a01000000014cae04010000000171a4e80100000001153bae0100000000a6570201000000006ee4ac01000000022a775c0100000001bb92b0010000000184205a0100000001153bae0100000000a6570201000000006ee4ac01000000006ee4ac01000000000000000,0x4080000080c00008880000080000044508880000000040000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,23,13],⟨[0,1],[]⟩⟩,[(1462,.height 5),(1462,.height 6),(1883,.height 7),(19861,.vote 1 2),(31078,.vote 2 3),(32043,.vote 3 4),(3627,.vote 4 5),(8583,.vote 6 7)],0x1000000053b7cef8100000004b1f56a8100000004286de581000000039ee6608100000004049fa30100000003155edb8100000003155edb81000000028bd75681000000029de895010000000214611001000000026809140100000001de818f0100000002a9f41401000000024a40910100000001ea8d0e01000000018ad98b010000000161058901000000012b260801000000014304df0100000000ef40c78100000000a19e8301000000006bbf020100000001a2481401000000014ea0100100000000d1240a0100000000a7500801000000007d7c06010000000053a804010000000053a80401000000000000000,0x42000084100040104418000004001020000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,23,15],⟨[0,1],[]⟩⟩,[(1216,.height 5),(1216,.height 6),(2235,.height 7),(13757,.vote 1 2),(32145,.vote 2 3),(33545,.vote 3 4),(4998,.vote 4 5),(10889,.vote 6 7)],0x1000000052306ba81000000049d8099810000000417fa788100000003927457810000000403c3e901000000030cee3681000000030cee3681000000028768158100000002b3232701000000022d9d0601000000027331860100000001edab650100000002d04a8801000000026d8ea701000000020ad2c60100000001a816e50100000001854ca50100000001455b04010000000152d4b90100000000f6d5b28100000000bfd4e301000000007fe34201000000011652000100000000adf3400100000000685ec00100000000459480010000000045948001000000000000000,0x40c080000030c1602112000303046000000900000c0c23609845821180000000008100100000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,23,19],⟨[0,1],[]⟩⟩,[(904,.height 5),(7356,.height 7),(3902,.vote 1 2),(34278,.vote 2 3),(30591,.vote 3 4),(8329,.vote 4 5),(3866,.vote 6 7),(791,.both 1 2),(2894,.both 3 4),(637,.successor 4),(4248,.nested 6 7),(2204,.slope 5 6)],0x10000000794068fb100000006de652c2100000005a4aa16e100000004f2e597410000000489602381000000037e33aa21000000038f4396c100000002dd76bbc100000005af0baea10000000425a5c7f10000000340d2b661000000027247260100000003bfa9eee10000000366d11b41000000025c1ac6c100000002033997c1000000034b68a3f100000001f0f5ae0100000003202cae2100000001bc9a5c0100000001bc82b87100000000b1d7580100000003774b49f1000000023daf91710000000161f9436100000000da1fd80100000001bc5e197100000000b1ba0c0100000001bc82b87100000000b1d7580100000000b1c46ec1000000000000000,0x12107000821480000008a84280c0000008000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,23,23],⟨[0,1],[]⟩⟩,[(1636,.height 5),(5248,.height 7),(12231,.vote 1 2),(32571,.vote 2 3),(31635,.vote 3 4),(6762,.vote 4 5),(3146,.vote 6 7),(474,.both 1 2),(2349,.both 3 4),(336,.successor 4),(2726,.nested 6 7),(886,.slope 5 6)],0x100000006c505f02100000006221ee061000000051aae54b1000000048a5c07e100000004675c1e31000000035fe0c7b10000000369c7b75100000002d97829a10000000501d7d3a100000003de0a98310000000308d2a901000000027a1c274100000003100780b100000002c7dce1e100000001ef703f5100000001a7485fa100000002b974eaa1000000019dace10100000002895d75b10000000168c666010000000168c0046100000000904f5c010000000249f3543100000001295e19410000000168b6dca100000000904809010000000168c0046100000000904f5c0100000000904a4121000000000000000,0xc447000898888000000222000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,3,5,23,27],⟨[0,1],[]⟩⟩,[(2407,.height 5),(2407,.height 6),(2407,.height 7),(10485,.vote 1 2),(33929,.vote 2 3),(35830,.vote 3 4),(9620,.vote 4 5),(2915,.vote 6 7)],0x100000007cd14710100000006fe7c4201000000062fe4130100000005614be40100000005eb06ae010000000492b3b5010000000492b3b50100000003c41b860100000003c41b860100000002f5835701000000037f3e210100000002b0a5f20100000003c41b8601000000033a60bc0100000002b0a5f2010000000226eb280100000001e20dc301000000019d305e0100000001cb194c01000000015852f90100000000ce982f010000000089baca0100000001e20dc301000000015852f9010000000089baca010000000089baca01000000000000000,0x22001040000008080008000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,23,31],⟨[0,1],[]⟩⟩,[(2112,.height 5),(2112,.height 6),(2112,.height 7),(10762,.vote 1 2),(32749,.vote 2 3),(38099,.vote 3 4),(8426,.vote 4 5),(3626,.vote 6 7)],0x100000006d851c00100000006230b8001000000056dc5400100000004b87f00010000000531588001000000040338c001000000040338c001000000034df28001000000034df280010000000298ac4001000000031185c001000000025c3f8001000000034df2800100000002d5190001000000025c3f800100000001e366000100000001a6f94001000000016a8c80010000000192d50001000000012e1fc00100000000b54640010000000078d98001000000012e1fc0010000000078d980010000000078d98001000000000000000,0xc46000420080000000184303000000400000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,23,37],⟨[0,1],[]⟩⟩,[(2833,.height 6),(3888,.height 7),(5223,.vote 1 2),(30891,.vote 2 3),(31830,.vote 3 4),(19027,.vote 4 5),(337,.both 1 2),(2639,.both 3 4),(2278,.both 4 5),(1055,.successor 5)],0x100000006f4434bd1000000064e3685e10000000561dd74b100000004bfb8d1c100000003c9310341000000030dbe7fc1000000037b89e8f100000002d96ab181000000049deba401000000037b7f4051000000026696d621000000021c50636100000003ccc0a211000000037ba2a5410000000288859051000000021c60e7d100000002d978de910000000195438f01000000021c4fa6f100000000f3203ac1000000019542f1f100000000a21b060100000002888512b1000000023769cba10000000144443eb100000000f32e6321000000019542f1f100000000a21b060100000000a21a8861000000000000000,0x622d2114400000004000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,23,39],⟨[0,1],[]⟩⟩,[(2840,.height 6),(3897,.height 7),(4366,.vote 1 2),(32712,.vote 2 3),(32709,.vote 3 4),(17490,.vote 4 5),(2645,.both 3 4),(2283,.both 4 5),(1058,.successor 5)],0x10000000714e223c100000006640fa6d1000000053bc5a4a100000004c2b794b100000003e393bd4100000003260f3bc10000000369034aa100000002db3b72b100000004b2a5d4b1000000037daf1d510000000279febd41000000021da2b331000000043e288831000000037db30d2100000002ab5f7001000000021d9d750100000002db240a310000000196319881000000021d95ae6100000000f3b818e1000000019626bf2100000000a272ea010000000238c2e22100000000f3c564010000000196390ea100000000a281900100000000a278e221000000000000000,0x8833108800000001a36400000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,23,45],⟨[0,1],[]⟩⟩,[(3438,.height 6),(3438,.height 7),(34054,.vote 2 3),(35077,.vote 3 4),(23993,.vote 4 5)],0x1000000074ce09e010000000688274a0100000005c36df60100000004feb4a20100000004feb4a2010000000439fb4e010000000439fb4e01000000037541fa0100000003d79ea4010000000312e550010000000354786c01000000028fbf180100000003d79ea401000000037541fa010000000312e55001000000028fbf1801000000028fbf180100000001ebcf5201000000018972a801000000012715fe01000000012715fe0100000000c4b95401000000018972a801000000012715fe0100000000c4b95401000000000000000,0x8400800030e80000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,23,47],⟨[0,1],[]⟩⟩,[(3443,.height 6),(3443,.height 7),(34166,.vote 2 3),(34967,.vote 3 4),(23981,.vote 4 5)],0x1000000074f986b01000000068a95d90100000005c5934701000000050090b501000000050090b501000000043b8e2301000000043b8e230100000003768b910100000003d90cda0100000003140a48010000000355b5ce010000000290b33c01000000043b8e230100000003768b91010000000355b5ce010000000290b33c010000000290b33c0100000001ec866d01000000018a052401000000012783db01000000012783db0100000000c5029201000000012783db0100000000c5029201000000000000000,0x4200400030e80000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,23,55],⟨[0,1],[]⟩⟩,[(3821,.height 6),(3821,.height 7),(9650,.vote 1 2),(35268,.vote 2 3),(31068,.vote 3 4),(12811,.vote 4 5),(3560,.both 3 4)],0x1000000078d42290100000006c1976401000000054cb24e8100000004ee5e360100000004b02cc04100000003c699d4410000000388720981000000031b25080100000006b0c9d40100000004b29052c100000003b36ff20100000002d8cc440100000004720ea0810000000413ba880100000002adce5b810000000240815a0100000003d7ef0f81000000022299330100000002d8dac4810000000147f585010000000222a548c100000000daa3ae010000000222a548c100000000daa3ae0100000000daad5901000000000000000,0x2008000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,3,5,23,63],⟨[0,1],[]⟩⟩,[(3478,.height 6),(3478,.height 7),(33406,.vote 2 3),(40257,.vote 3 4),(19381,.vote 4 5)],0x100000007629f0601000000069b9bc20100000005d4987e01000000050d953a01000000050d953a01000000044691f601000000044691f601000000037f8eb20100000003e3105401000000031c0d1001000000035e637c010000000297603801000000050d953a01000000044691f601000000037f8eb20100000002b88b6e01000000029760380100000001f1882a01000000018e068801000000012a84e601000000012a84e60100000000c703440100000000c7034401000000000000000,0x2002000069010006000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,23,87],⟨[0,1],[]⟩⟩,[(10171,.height 7),(9750,.vote 1 2),(24006,.vote 2 3),(35173,.vote 3 4),(5197,.vote 4 5),(2921,.both 1 2),(4330,.both 3 4),(2817,.successor 4),(4330,.both 5 6),(1305,.successor 6)],0x10000000ac480b2d10000000a5e06d66100000008f7434c71000000086d2617210000000631965911000000055f7b55f1000000065a4ea6b1000000054f565e6100000007ba43b541000000062f6444410000000417688061000000041769670100000005254b7ec100000004a05075e100000003116f05e1000000028c7a696100000004176967010000000207938c410000000616e696c100000003c69d665100000003c69d665100000001fb510c010000000298f02ea10000000109f9ac410000000109f9ac41000000000000000,0x6111c0084420442220040000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,23,95],⟨[0,1],[]⟩⟩,[(9123,.height 7),(26042,.vote 2 3),(40573,.vote 3 4),(12095,.vote 4 5),(1721,.both 1 2),(1848,.successor 4),(5291,.both 5 6),(3307,.successor 6)],0x10000000b82e1c9e10000000ae7998b310000000a140b994100000008cf1290910000000765576e5100000006591b5c6100000007a1e8e42100000006450df2b10000000519e631d10000000519dd551100000004409461c100000004408b850100000004755f603100000003d2eca6f1000000033063ab91000000028de986f1000000028fda595100000001eb6725e10000000449a1a4d1000000033640015100000001f330f801000000014ccb50010000000145017de1000000000000000,0x8c000224000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,23,119],⟨[0,1],[]⟩⟩,[(12578,.height 7),(38775,.vote 2 3),(33984,.vote 3 4),(2623,.successor 1),(7331,.both 3 4),(4708,.successor 4)],0x10000000c9a1ff8510000000c22d6ca310000000974041da1000000089e26c27100000006dbc5367100000006039dfda100000005ef6038c1000000051976bab10000000b57f60f1100000007d355eee1000000052fdba401000000044eb20a0100000008712c6451000000079014fea100000004ec887f71000000040b64f6e10000000690aa2351000000032a2f3a0100000007caf51f51000000043794120100000005b68aec1100000002cfb80c0100000001c250b0e1000000000000000,0x4430000001000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,23,127],⟨[0,1],[]⟩⟩,[(14964,.height 7),(24959,.vote 2 3),(60077,.vote 3 4)],0x100000010b93c18010000000f0d1c7c010000000d60fce0010000000bb4dd44010000000bb4dd44010000000a08bda8010000000a08bda801000000085c9e0c010000000bb4dd4401000000085c9e0c01000000085c9e0c0100000006b07e70010000000bb4dd44010000000a08bda801000000085c9e0c0100000006b07e700100000006b07e700100000005045ed40100000006b07e700100000005045ed40100000005045ed40100000003583f3801000000000000000,0xc00800000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,27,2],⟨[0,1],[]⟩⟩,[(13466,.height 7),(29939,.vote 2 3),(24497,.vote 3 4),(18632,.vote 6 7),(8287,.nested 6 7),(5179,.slope 5 6)],0x10000000de44f0a010000000c27c528c1000000097e237a8100000008aeb1664100000007728fd581000000062c91dac1000000067b9b9e8100000005359da3c100000008aeb1664100000005359da3c1000000047007f981000000037913c281000000072d72f68100000006f22d03410000000553435c8100000004a17182c100000004a17182c1000000037913c28100000003dbd0dc0100000002e4dca50100000001285842010000000786699f01000000065e0bdec1000000040d505e410000000250c0fec100000001bc94ddc1000000040d505e4100000001bc94ddc10000000128633e810000000094371d8100000002e4f81c4100000001bc94ddc100000001bc94ddc10000000128633e8100000001bc8463010000000128584201000000000000000,0x800000200040060000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,27,3],⟨[0,1],[]⟩⟩,[(12622,.height 7),(29944,.vote 2 3),(26316,.vote 3 4),(642,.vote 4 5),(17854,.vote 6 7),(7767,.nested 6 7),(4855,.slope 5 6)],0x10000000c96451f810000000b64b4a2c100000008e5d1568100000008235c744100000006fb15e58100000005c98568c1000000061394c28100000004e20445c100000008235c744100000004e20445c10000000428d951810000000341582e8100000006ba3502810000000682a7354100000004fdc6988100000004571d30c100000004571d30c10000000341582e81000000039e048c0100000002b68369010000000115ce2a0100000005f7add0c100000003cc23cc41000000022b80dcc100000001a099c7c100000003cc23cc4100000001a099c7c10000000115bbda81000000008ad4c58100000002b655a24100000001a099c7c100000001a099c7c10000000115bbda8100000001a0b53f010000000115ce2a01000000000000000,0x2000000800040060000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,3,5,27,5],⟨[0,1],[]⟩⟩,[(1822,.height 5),(3473,.height 7),(19643,.vote 1 2),(29967,.vote 2 3),(27874,.vote 3 4),(4908,.vote 4 5),(10490,.vote 6 7),(1822,.wait 6 7 7)],0x100000005d9027361000000054184b66100000004aeeab5a10000000412893c6100000003c11218e10000000329945be1000000037627c32100000002d9c649e1000000036c5f3b81000000029444f7810000000288dc4041000000020943bc4100000002d9c48601000000027183c6c1000000020943078100000001a102484100000001a10248410000000138c1890100000001631b24e10000000104a1de210000000068400a8100000002d9ca2c01000000027188b801000000020947440100000001a105d001000000015b84d8010000000104a3a2010000000138c45c010000000104a3a20100000000d082e801000000009c622e01000000009c622e0100000000684174010000000068417401000000000000000,0x800000c0001c003830400006000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,27,7],⟨[0,1],[]⟩⟩,[(1542,.height 5),(1542,.height 6),(2413,.height 7),(12933,.vote 1 2),(31584,.vote 2 3),(29359,.vote 3 4),(6690,.vote 4 5),(13937,.vote 6 7)],0x100000006050c0e810000000567c6d38100000004ca819881000000042d3c5d8100000004011e6b810000000363d93081000000038ff7228100000002f2b1e78100000003b5583a0100000002c455020100000002c45502010000000235c46d010000000330fe640100000002bfd71b01000000024eafd20100000001dd88890100000001dd888901000000016c614001000000018c097f81000000011ae23681000000008a12ae0100000002116758010000000160ef900100000001261cf80100000000dc95ba0100000000dc95ba01000000008459d601000000008459d60100000000583be40100000000583be401000000000000000,0x20000001c0e000007000703100700000080070000039317130c403000038004200100000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,27,9],⟨[0,1],[]⟩⟩,[(12036,.height 7),(10969,.vote 1 2),(55202,.vote 2 3),(4552,.vote 4 5),(5205,.vote 6 7),(7407,.nested 6 7),(4629,.slope 5 6)],0x1000000099f72b34100000008471867410000000723b8ba8100000005b0e11ee100000007120e06010000000584b91ac1000000063553ad0100000004a7fec1c100000006eebe1b41000000043e09834100000003f7642f81000000031aa9d6810000000596694d8100000004a80180e1000000052c740f0100000004238ef2c100000003b999b441000000031aa9d6810000000372e9640100000002962f0b010000000108df9e01000000031ab4d3010000000211cfb6c10000000296450401000000018d5fe7c10000000108ea9a8100000000847acb810000000211d53501000000018d5fe7c10000000108ea9a81000000018d4f6d010000000108df9e01000000000000000,0x310c4207002040c00834010c0c02000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,27,11],⟨[0,1],[]⟩⟩,[(6675,.height 7),(12595,.vote 1 2),(39536,.vote 2 3),(19860,.vote 3 4),(7243,.vote 4 5),(7362,.vote 6 7),(145,.nested 2 3),(91,.successor 4),(2470,.both 5 6),(4024,.nested 6 7)],0x100000007ebb7d1b1000000073062aa71000000064abb7dd100000005ab2854f1000000054911a82100000004a44ba66100000004cab1d8110000000425e9ad31000000044ab4f8410000000367c1272100000003c0b5fae100000002f676afe1000000039ffd06e1000000034c465ce100000002b7ac5ee1000000025ec0b2e100000002127a54e100000001c70c5bc100000001f9acf441000000017b447fb10000000097b1020100000002aaa65981000000025ed4a84100000001f9a2f4e1000000017b3c2ae100000000e3862de10000000097aa57c100000000e3912a610000000097b8fdc1000000000000000,0x4002000210003000040400400000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,3,5,27,13],⟨[0,1],[]⟩⟩,[(1210,.height 5),(1210,.height 6),(2854,.height 7),(14054,.vote 1 2),(35557,.vote 2 3),(28994,.vote 3 4),(4156,.vote 4 5),(11965,.vote 6 7)],0x100000005d9cd80010000000542e9920100000004ac05a401000000041521b60100000003f2836801000000035b9f7a01000000037e3dc80100000002e759da0100000003c4cb4e0100000002d0b5f40100000002c4bb8c0100000002455c2001000000035cf0640100000002e8aac401000000027465240100000002001f840100000002001f8401000000018bd9e4010000000196f3b0010000000122ae100100000000a34ea401000000015a2f0c010000000114f2700100000000ad178601000000008a7938010000000067daea0100000000453c9c0100000000453c9c01000000000000000,0x100004001080c0600200300001818180806002100200000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,27,15],⟨[0,1],[]⟩⟩,[(921,.height 5),(921,.height 6),(2958,.height 7),(14538,.vote 1 2),(35339,.vote 2 3),(28873,.vote 3 4),(3529,.vote 4 5),(12921,.vote 6 7)],0x1000000055d4a800100000004d3f64001000000044aa2000100000003c14dc00100000003a6f42501000000031d9fe5010000000337f9800100000002aea5400100000003922ec30100000002ab70f00100000002944ba5010000000225510001000000034321f20100000002d4274d0100000002652ca80100000001f632030100000001f63203010000000187375e010000000181a325010000000112a8800100000000a942140100000000d2ccd8010000000083c00701000000004f0cd1010000000034b336010000000034b33601000000000000000,0x8008000220008200c182600060300006c000070701c020038018c000200000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,27,19],⟨[0,1],[]⟩⟩,[(8785,.height 7),(8231,.vote 1 2),(30738,.vote 2 3),(33943,.vote 3 4),(5077,.vote 4 5),(4442,.vote 6 7),(5406,.nested 6 7),(3379,.slope 5 6)],0x1000000080164c68100000007060d8381000000060ab64081000000050f5efd8100000004b527498100000003b9d00681000000041407ba810000000318b0778100000005aa09b781000000036605d48100000002e5237201000000024403e3010000000488041c8100000003ed5962810000000352aea88100000002b803ee810000000305594b81000000024403e30100000002847e3c0100000001e35ead0100000000c159120100000002a4a56f810000000121fa9e8100000000c151bf010000000060a536010000000121fa9e8100000000c151bf010000000122059b0100000000c1591201000000000000000,0x8008402201800260204004000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,27,23],⟨[0,1],[]⟩⟩,[(1407,.height 5),(3504,.height 6),(2456,.height 7),(11651,.vote 1 2),(33859,.vote 2 3),(36029,.vote 3 4),(7440,.vote 4 5),(2605,.vote 6 7),(1049,.slope 5 6)],0x1000000075f720901000000068cac840100000005b9e6ff0100000004e7217a0100000004a0e4850100000003ce1f000100000004145bf501000000034196700100000004aa5cd601000000034196700100000002fb597b01000000026ed0eb0100000003d78ffe01000000034b0ec10100000002be8d840100000002320c470100000002320c470100000001a58b0a0100000001ebddf801000000015f556801000000008c889001000000019bfcc001000000010f7b830100000000d2b6df01000000008c79ea01000000008c889001000000000000000,0x20c00218408004300800020000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,27,27],⟨[0,1],[]⟩⟩,[(932,.height 5),(5750,.height 7),(16087,.vote 1 2),(33955,.vote 2 3),(31147,.vote 3 4),(4286,.vote 4 5),(3025,.vote 6 7),(3251,.nested 6 7),(1566,.slope 5 6)],0x10000000696095dc100000005d6dcefc10000000517b081c100000004588413c1000000041078794100000003514c0b41000000039957a5c100000002da2b37c1000000044ae2164100000002da2b37c100000002a9605f8100000002323f8c0100000003747a644100000002fcc5dc410000000285115441000000020d5ccc41000000020d5ccc4100000001ace9068100000001dc8aa101000000016569cd81000000008efe720100000001143efe8100000000ccc71881000000008eec228100000000d667b201000000008eefcc01000000000000000,0x18c24404022000c0050000200000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,27,31],⟨[0,1],[]⟩⟩,[(1049,.height 5),(2893,.height 6),(1971,.height 7),(16619,.vote 1 2),(36027,.vote 2 3),(33484,.vote 3 4),(4189,.vote 4 5),(2847,.vote 6 7),(922,.slope 5 6)],0x100000005df705f010000000536444401000000048d18290100000003e3ec0e0100000003ab88050100000003025bea01000000033abff301000000029193d80100000003bea49901000000029193d80100000002592fcf0100000001e867bd010000000315787e0100000002a4b06c010000000233e85a0100000001c320480100000001c32048010000000152583601000000018abc3f010000000119f42d010000000070c8120100000000ce7390010000000070c812010000000070c81201000000000000000,0x18c0000602004880084000010000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,3,5,27,37],⟨[0,1],[]⟩⟩,[(3925,.height 6),(3925,.height 7),(36862,.vote 2 3),(25492,.vote 3 4),(29797,.vote 4 5)],0x100000008559b9d010000000775047f0100000006946d610100000005b3d6430100000005438ab4010000000462f3960100000004d33f250100000003f2a8070100000004d33f250100000003cd39820100000003825c780100000002eca26401000000042acdce8100000003ba823f8100000003825c780100000002eca2640100000002eca26401000000023179cb0100000001c12e3c010000000150e2ad0100000000e0971e0100000002a1c55a01000000023179cb0100000001c12e3c010000000150e2ad010000000150e2ad0100000000e0971e01000000000000000,0x20100007000710840000000800000,7⟩,
  ⟨⟨[0,0,1,1,3,5,27,39],⟨[0,1],[]⟩⟩,[(3970,.height 6),(3970,.height 7),(34511,.vote 2 3),(34277,.vote 3 4),(23271,.vote 4 5)],0x1000000086e11d201000000078ae7860100000006a7bd3a0100000005c492ee010000000552fdc801000000046fd37c0100000004e168a20100000003fe3e560100000004e168a20100000003d861f401000000038ca9300100000002f537a80100000004bb8c400100000003c573c30100000003d861f40100000002f537a80100000002f537a8010000000237e9be0100000001c65498010000000154bf720100000000e32a4c010000000237e9be010000000154bf72010000000154bf720100000000e32a4c01000000000000000,0x210040018030c00000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,27,45],⟨[0,1],[]⟩⟩,[(2834,.height 6),(4359,.height 7),(2822,.vote 1 2),(36730,.vote 2 3),(23841,.vote 3 4),(28651,.vote 4 5),(763,.slope 6 7)],0x100000007a2fe840100000006d53369010000000607684e0100000005399d330100000004d2b3fc010000000404e8e101000000046bd21801000000039e06fd0100000004f969a701000000035dd37101000000033597c241000000028995f2010000000397e048010000000330f7110100000002ca152d0100000002632bf6010000000299b3ec0100000001cbe8d101000000019b8790010000000134a5ac0100000000cdc3c801000000019ba4dc010000000134bba50100000000cdd26e01000000000000000,0x822001800160000000002000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,27,47],⟨[0,1],[]⟩⟩,[(2732,.height 6),(4277,.height 7),(4744,.vote 1 2),(37068,.vote 2 3),(24398,.vote 3 4),(26008,.vote 4 5),(773,.slope 6 7)],0x10000000770fbc80100000006a874550100000005dfece2010000000517656f0100000004b31e0c0100000003ea969901000000044eddfc01000000038656890100000004d7262b010000000346174501000000031f851fc100000002778fb00100000003e05fda010000000317d867010000000317d86701000000024f50f401000000028690050100000001be0892010000000191004001000000012cc0300100000000c8802001000000012cd6290100000000c88ec601000000000000000,0x80016000000001000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,27,55],⟨[0,1],[]⟩⟩,[(4025,.height 6),(4025,.height 7),(67,.vote 1 2),(35786,.vote 2 3),(34587,.vote 3 4),(21509,.vote 4 5)],0x1000000088bf7a10100000007a5a7ab0100000006bf57b50100000005d907bf010000000565dfc401000000047f8fce0100000004f2b7c901000000040c67d30100000004f2b7c90100000003e6052a0100000003993fd80100000002ffb5340100000005d907bf0100000004f2b7c901000000040c67d301000000032617dd0100000002ffb53401000000023fc7e70100000001cc9fec01000000015977f10100000000e64ff601000000015977f10100000000e64ff601000000000000000,0x200010420000004000,7⟩,
  ⟨⟨[0,0,1,1,3,5,27,63],⟨[0,1],[]⟩⟩,[(3383,.height 6),(3383,.height 7),(3048,.vote 1 2),(32999,.vote 2 3),(35850,.vote 3 4),(21338,.vote 4 5)],0x1000000072efacf01000000066d67250100000005abd37b0100000004ea3fd101000000048975fc0100000003c7e252010000000428ac27010000000367187d0100000004d6e440010000000353bcec0100000003064ea8010000000285418c0100000004ea3fd1010000000428ac27010000000367187d0100000002a584d30100000002a584d30100000001e3f12901000000018327540100000001225d7f0100000000c193aa0100000000c193aa01000000000000000,0xa0080030618082000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,27,91],⟨[0,1],[]⟩⟩,[(8417,.height 7),(9100,.vote 1 2),(34367,.vote 2 3),(31496,.vote 3 4),(12227,.vote 4 5),(296,.nested 2 3),(148,.successor 3),(3949,.wait 5 6 5)],0x10000000a1037b1010000000925c1b801000000082e9ad76100000007376dde0100000006bbbfe76100000005c495fa61000000064040e4a1000000054913eb4100000005491aa6610000000451f3c5c100000004cd6c0d6100000003d436702100000003d663b301000000035acb130100000002df327301000000026399d301000000026399d30100000001e8013301000000044b797361000000038efabef100000001e19fe6010000000172b6f36100000000f728b2c1000000000000000,0x2208004000000000002000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,27,95],⟨[0,1],[]⟩⟩,[(7931,.height 7),(9135,.vote 1 2),(35505,.vote 2 3),(32026,.vote 3 4),(11615,.vote 4 5),(3788,.wait 5 6 5)],0x100000009909f090100000008adb6a80100000007d4f8ad8100000006e7e5e601000000072b95878100000005de55258100000005fad31e81000000050dc0570100000004f964a1810000000420a6a7010000000482dc648100000003a6be048100000003aa19cf01000000033391920100000002bd0955010000000246811801000000024681180100000001cff8db0100000004a4bd6b41000000035f9f4cc100000001c5d0c20100000000ed151501000000000000000,0x22080020000000000008000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,3,5,27,127],⟨[0,1],[]⟩⟩,[(9391,.height 7),(5574,.vote 1 2),(41193,.vote 2 3),(43843,.vote 3 4)],0x10000000a7ec9620100000009721ba50100000008656de8010000000758c02b0100000008181e6701000000064c126e01000000064c126e01000000053f64b1010000000758c02b01000000053f64b101000000053f64b1010000000432b6f4010000000758c02b01000000064c126e01000000053f64b1010000000432b6f4010000000432b6f40100000003260937010000000432b6f401000000032609370100000002195b7a01000000000000000,0x1000000000000002000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,31,2],⟨[0,1],[]⟩⟩,[(11872,.height 7),(28083,.vote 2 3),(29909,.vote 3 4),(18275,.vote 6 7),(127,.wait 5 6 5),(7302,.nested 6 7),(4431,.slope 5 6)],0x10000000c40cf0aa10000000ab8eb8e21000000086d9b085100000007bd066a7100000007422327910000000633f18d8100000005cc56f4d100000004ac90f13100000007bc57ea3100000004ac90f13100000004abe270f1000000032456349100000006557c19010000000620e9d88100000004b2f96d010000000415f273810000000415f27381000000031076c101000000028dbccc5100000001057f5c0100000006a29290a1000000059d6ec22100000003a7094c6100000002a0b41d71000000019c132f2100000003a65acc21000000019c132f21000000019b64aee10000000096982081000000028dac16810000000188340d810000000188340d81000000010578090100000001057e1441000000000000000,0xc00000008000100180000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,31,3],⟨[0,1],[]⟩⟩,[(10912,.height 7),(31862,.vote 2 3),(28096,.vote 3 4),(536,.vote 4 5),(17681,.vote 6 7),(6715,.nested 6 7),(4197,.slope 5 6)],0x10000000ae1bc318100000009d991d9c100000007b13a508100000007091f094100000006990d760100000005a0e5a1010000000540d690810000000438ac38c100000007091f09410000000438ac38c10000000438ac38c100000002d072d08100000005d0eb548100000005a0e3cc410000000450af128100000003c09879c100000003c09879c100000002d072d081000000025862bb0100000000f0277e010000000528cc63c1000000034881114100000002585b6801000000016835bec10000000348811141000000016835bec1000000016835bec100000000781015810000000258599341000000016835bec1000000016835bec100000000f023d48100000000f0277e01000000000000000,0x180000100008002000c0000210000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,31,5],⟨[0,1],[]⟩⟩,[(5068,.height 7),(26241,.vote 1 2),(26701,.vote 2 3),(29007,.vote 3 4),(8011,.vote 6 7),(1028,.wait 5 6 5),(3089,.nested 6 7),(854,.slope 5 6)],0x100000005044fa4010000000473508001000000041778f30100000003a639dc41000000041fb97281000000030a285aa10000000340e27b11000000029e70c7010000000390d25281000000029e70c701000000026cbc068100000001f49742c10000000318b7ca8100000002a778b3c10000000236399d0100000001c4fa864100000001c4fa86410000000153bb6f81000000011b0ea44100000000713d42010000000219e54a0100000001e144d44100000001b48c1411000000014abb1ac1000000014abb1ac100000000d98037810000000153c2c281000000011b224cc100000000e281d70100000000a9e1614100000000a9e16141000000007140eb81000000007134db01000000000000000,0xc000008200002000000000000000011000000000000000000000008180000000008000000000000000000000000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,3,5,31,7],⟨[0,1],[]⟩⟩,[(4162,.height 7),(13532,.vote 1 2),(32067,.vote 2 3),(29756,.vote 3 4),(6188,.vote 4 5),(10413,.vote 6 7),(1451,.wait 5 6 5),(2431,.nested 6 7)],0x100000005105838f1000000049944d2f100000003f1ec65d100000003ab1e06f100000003a1b9de5100000002e98e1c6100000002fbfbe491000000029266ef3100000002fa688aa10000000257edfe21000000023c7fac5100000001dab46c31000000025732c681000000023dccb34100000001bc12dc81000000017fe632c1000000017fe632c10000000120f2f28100000000ed544b9100000000630c72010000000220fb35a1000000016b508fe1000000012ec8a82100000000e3154f3100000000e321244100000000884715c100000000884715c1000000005ada0e81000000005ad09741000000000000000,0x206080000003030000c000706200600000080070000007062e031880100000000600000000080000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,3,5,31,9],⟨[0,1],[]⟩⟩,[(10009,.height 7),(10469,.vote 1 2),(55902,.vote 2 3),(2844,.vote 4 5),(12502,.vote 6 7),(74,.wait 5 6 5),(5095,.nested 6 7),(3107,.slope 5 6)],0x10000000880b1224100000007625507410000000668b667a10000000537eed9410000000800f6ce2100000005928acf81000000059309e861000000045009bd610000000643df80e10000000407274ae1000000044fa40fe1000000030d0992610000000532d1b281000000045d3f51e100000004b85a610100000003d08f63c10000000387acf14100000002e8c4668100000002437ef96100000001192e6c01000000033f6c2ac100000001d31959a100000001d3987281000000011d2f7d81000000011cc9d0010000000066c68881000000016ccf1d0100000001119b55c100000000b6678e8100000000b66a5b81000000000000000,0x10840620200c800300180e010180d8000180e0070000080000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,31,11],⟨[0,1],[]⟩⟩,[(4678,.height 7),(12665,.vote 1 2),(34300,.vote 2 3),(27678,.vote 3 4),(2912,.vote 4 5),(16222,.vote 6 7),(21,.successor 4),(580,.both 5 6),(945,.nested 6 7)],0x1000000056990f4c100000004e45411c10000000455f2374100000003d7730fc1000000045c2a22810000000352e649210000000347d45cc100000002c821974100000003c2af6fc100000002b835a9c100000002c349e4c10000000239bb1f8100000003a3cf6ec10000000337208e8100000002b95222c1000000024b6fa481000000023b83b70100000001ced97401000000011cdbbb0100000000d59a9e0100000000ae75e0a1000000008e7e7dc10000000077d76e61000000005915f82100000000356d19810000000023a438010000000023a08e81000000000000000,0x4000002040e011c270470380001c1c0700400e001860420400000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,31,13],⟨[0,1],[]⟩⟩,[(3755,.height 7),(23546,.vote 1 2),(32492,.vote 2 3),(27282,.vote 3 4),(10911,.vote 6 7),(9,.both 1 2),(9,.successor 4),(255,.both 5 6),(1231,.nested 6 7),(509,.slope 5 6)],0x10000000406096d71000000039b23aac10000000348f67bd100000002d8c01ea1000000032e7ffa91000000025d1fa86100000002755e345100000002004cda4100000002c388066100000001eda91fc100000001ec1c6e01000000018b4aa10100000002b24b3e5100000002580375f1000000020b0685d100000001ac5a25f10000000199b66b71000000014dbce6e100000000ea0090c100000000906ca80100000000974e47f1000000006a7341e1000000003da75ca10000000059c08dd100000000434a81f1000000002ce396e1000000002cc9f461000000000000000,0x1000001038000700e0018081c0102000000000200010010000000800202000600c0208c03010060180000300000000000000000000000000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,3,5,31,15],⟨[0,1],[]⟩⟩,[(3850,.height 7),(15274,.vote 1 2),(35054,.vote 2 3),(29162,.vote 3 4),(1451,.vote 4 5),(14442,.vote 6 7),(11,.successor 4),(288,.both 5 6),(469,.nested 6 7)],0x10000000464fec14100000003f72914410000000384b04781000000031a3b7641000000037dad2fc100000002a44d4da100000002a72db781000000023c17c441000000030fcb52c100000002341ff8c10000000232e9e4c100000001c9a50f81000000032c3c238100000002ca9fbc4100000002606a678100000001fe2cde4100000001f63512c1000000019492938100000000e4d8060100000000c1765e010000000046bf0541000000002c2c5661000000001a84f3410000000011a5d7810000000011b0d401000000000000000,0x807800010100e0001c501c0081c83738001000ce00000714714070000c0080e000c0c084008000000006f800800001fe001200002defdfdffbfffcffffcffffe7ffff9ffffe7ffff9ffffe7ffff9ffffcffffe7fffe7fffe7fffcffff3f7ffffe801ffffffffafffffffe7ffffff3fffff9ffffe7ffff3fffebf00000000,44⟩,
  ⟨⟨[0,0,1,1,3,5,31,19],⟨[0,1],[]⟩⟩,[(7611,.height 7),(10857,.vote 1 2),(32581,.vote 2 3),(33757,.vote 3 4),(4187,.vote 4 5),(3397,.vote 6 7),(4684,.nested 6 7),(2927,.slope 5 6)],0x100000006ef85b1010000000615c51001000000053c046f01000000046243ce01000000054cc4c38100000003994381810000000388832d0100000002aec28c0100000004e6c5ec8100000002f1c3de0100000002f1c3de0100000001f682940100000003ed0c7b01000000036709d70100000002e1073301000000025b048f01000000029e05e10100000001f682940100000001a2b5f10100000000a77bfa01000000024a568a0100000000fb4ff00100000000fb4ff0010000000053cca30100000000fb4ff00100000000a78aa00100000000a77bfa01000000000000000,0x28400820800c0031854000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,31,23],⟨[0,1],[]⟩⟩,[(5762,.height 7),(15225,.vote 1 2),(34630,.vote 2 3),(33349,.vote 3 4),(3457,.vote 4 5),(1817,.vote 6 7),(3546,.nested 6 7),(2216,.slope 5 6)],0x100000005402e1b81000000049b53f58100000003f679cf8100000003519fa98100000003f679cf8100000002acc5838100000002acc583810000000207eb5d8100000003621e1301000000023aa534810000000207eb5d81000000017c6e230100000002f8dfef8100000002936c4181000000022df8938100000001c884e58100000001fb3ebc81000000017c6e2301000000013d005801000000007eccf00100000000be3e6481000000003f6dcb0100000000be3e6481000000007ed44301000000007eccf001000000000000000,0x2226002120401000cb8a400000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,31,27],⟨[0,1],[]⟩⟩,[(324,.height 5),(4739,.height 7),(17053,.vote 1 2),(34763,.vote 2 3),(33817,.vote 3 4),(2902,.vote 4 5),(1986,.vote 6 7),(2817,.nested 6 7),(1598,.slope 5 6)],0x100000004c95378c1000000043878f3c100000003a79e6ec10000000316c3e9c100000003b1b17921000000028ffc6f210000000285e964c100000001f50edfc10000000316c3e9c100000001f50edfc1000000021d5b094100000001785a6f81000000029d509ac10000000243733bc100000001e995dcc1000000018fb87dc1000000018fb87dc1000000014a0133810000000112f1be01000000006dfa4c0100000000d36c2541000000006568b181000000006e0c9b81000000006dfa4c01000000000000000,0x718188c01001880800c40c010c08000001000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,31,31],⟨[0,1],[]⟩⟩,[(183,.height 5),(4146,.height 7),(16940,.vote 1 2),(35130,.vote 2 3),(33230,.vote 3 4),(1872,.vote 4 5),(5578,.vote 6 7),(1854,.nested 6 7),(1067,.slope 5 6)],0x10000000450cc5e8100000003d4f1d381000000035917488100000002dd3cbd8100000003591748810000000261623281000000026162328100000001e587a78100000002dd3cbd8100000001e587a78100000001e587a7810000000176efe30100000002a0f49c810000000248dd578100000001f0c612810000000198aecd810000000198aecd81000000014dda4f0100000000fd57f5010000000083263801000000003df8420100000000478ddf010000000047868c01000000000000000,0x6260020c2008308414080610400420e04460008000001000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,31,37],⟨[0,1],[]⟩⟩,[(3164,.height 6),(3164,.height 7),(718,.vote 1 2),(33777,.vote 2 3),(34754,.vote 3 4),(24423,.vote 4 5)],0x100000006b7eebc010000000602e31401000000054dd76c010000000498cbc40100000004ad568e0100000003e3c01c0100000003e3c01c01000000032eb4740100000003e3c01c01000000031087d801000000031087d801000000025b7c3001000000035bf75e010000000301718a0100000002d42ea001000000025b7c3001000000025b7c300100000001c49d2401000000010f917c0100000000b50ba801000000021f22f80100000001c49d2401000000016a175001000000010f917c01000000010f917c0100000000b50ba801000000000000000,0xc00030e00c00001c027a627a70e080000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,3,5,31,39],⟨[0,1],[]⟩⟩,[(3205,.height 6),(3205,.height 7),(2699,.vote 1 2),(34799,.vote 2 3),(34936,.vote 3 4),(21157,.vote 4 5)],0x100000006ce384d010000000616d40f01000000055f6fd10100000004a80b930100000004f543a40100000003f0a7550100000003f0a75501000000033943170100000003f0a75501000000031ab26201000000031ab2620100000002634e240100000003d216a001000000030b6a0781000000031ab2620100000002634e240100000002634e240100000001ca7a9b010000000113165d0100000000b7643e0100000001ca7a9b010000000113165d010000000113165d0100000000b7643e01000000000000000,0x800010c0100000c00e22718608000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,31,45],⟨[0,1],[]⟩⟩,[(808,.height 6),(4772,.height 7),(4206,.vote 1 2),(36784,.vote 2 3),(25098,.vote 3 4),(26349,.vote 4 5),(1982,.slope 6 7)],0x100000005c0918a010000000520ec6601000000048147420100000003e1a21e0100000003e1a21e010000000341fcfa010000000341fcfa0100000002a257d6010000000341fcfa010000000202b2b2010000000202b2b20100000001630d8e010000000202b2b20100000001b2e0200100000001630d8e0100000001133afc0100000001630d8e0100000000c3686a0100000000ef77b601000000009fa52401000000013f4a480100000000ef77b601000000009fa52401000000000000000,0x10080060007006180000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,31,47],⟨[0,1],[]⟩⟩,[(82,.height 6),(5385,.height 7),(33283,.vote 2 3),(29058,.vote 3 4),(29541,.vote 4 5),(2651,.slope 6 7)],0x1000000053d46b30100000004a0dd3201000000040473b10100000003680a300100000003680a300100000002cba0af0100000002cba0af01000000022f372e0100000002cba0af010000000192cdad010000000192cdad0100000000f6642c0100000001e0fec4010000000144954301000000014495430100000000a82bc20100000000f6642c010000000059faab0100000000eaa93e01000000009c70d40100000000ea934501000000009c622e01000000000000000,0x1000000000070061c00000000080000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,31,55],⟨[0,1],[]⟩⟩,[(3346,.height 6),(3346,.height 7),(6032,.vote 1 2),(36816,.vote 2 3),(35501,.vote 3 4),(14959,.vote 4 5)],0x1000000071adde201000000065b683601000000059bf28a0100000004dc7cde01000000057c099801000000041d073201000000041d073201000000035d918601000000041d073201000000033da89401000000033da89401000000027e32e80100000004dc7cde01000000041d073201000000035d918601000000029e1bda01000000027e32e80100000001dea62e01000000011f30820100000000bf75ac01000000011f30820100000000bf75ac01000000000000000,0x10000002030c2220000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,31,63],⟨[0,1],[]⟩⟩,[(2815,.height 6),(2815,.height 7),(8268,.vote 1 2),(34799,.vote 2 3),(35132,.vote 3 4),(16173,.vote 4 5)],0x100000005fa37d7010000000559247d0100000004b81123010000000416fdc901000000049d3894010000000375ea6f010000000375ea6f0100000002d4d715010000000406e2400100000002c4bb8c0100000002b9fe86010000000218eb2c010000000416fdc9010000000375ea6f0100000002d4d715010000000233c3bb010000000233c3bb010000000192b0610100000000f19d070100000000a1135a0100000000a1135a01000000000000000,0x21000081116210400000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,31,95],⟨[0,1],[]⟩⟩,[(5238,.height 7),(14633,.vote 1 2),(37287,.vote 2 3),(32269,.vote 3 4),(8069,.vote 4 5),(2502,.wait 5 6 5)],0x1000000065135220100000005bb58e001000000052c338541000000048fa05c0100000004ba14948100000003df15379100000003f30d32c100000003567a09810000000348fd1f4100000002b9d7c48100000002f87fce8100000002695a73c1000000026b86a201000000021d3f920100000001cef882010000000180b172010000000180b1720100000001326a6201000000023a64e421000000012bb88401000000009c983281000000000000000,0x4000000000000000000080000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,31,127],⟨[0,1],[]⟩⟩,[(6377,.height 7),(10580,.vote 1 2),(36639,.vote 2 3),(42179,.vote 3 4),(4225,.vote 4 5)],0x100000007995a410100000006e2e7b601000000062c752b01000000057602a00100000005b3945801000000048f36270100000004fc007e8100000004091d8a0100000004fd21cd0100000003903cb70100000003903cb70100000002d9ca2c0100000004fd21cd010000000446af420100000003903cb70100000002d9ca2c0100000002d9ca2c01000000022357a101000000022357a101000000016ce51601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,5,37],⟨[0,1],[]⟩⟩,[(11223,.height 6),(18385,.vote 2 3),(27985,.vote 3 4),(22783,.vote 4 5),(482,.successor 1),(2221,.successor 2),(4425,.both 3 4),(8694,.both 4 5),(3803,.successor 5)],0x10000000b31926b210000000a62b489a10000000843089df100000007333a90a1000000059b77e611000000048ba64d410000000513921f910000000403c075e1000000059b6a8ec100000003efdd2f51000000026bfbe2e100000001e415e9c100000006960db071000000060e278c31000000045038073100000003668e2df100000003667bb44100000001a893680100000003b7742dd1000000032f8c3b610000000197c9e531000000010fde5661000000010fcf8ea1000000000000000,0xda453298000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,39],⟨[0,1],[]⟩⟩,[(11192,.height 6),(18173,.vote 2 3),(28258,.vote 3 4),(23079,.vote 4 5),(2268,.successor 2),(4583,.both 3 4),(8539,.both 4 5),(3908,.successor 5)],0x10000000b906e7fd10000000ab6584e210000000814e072910000000769b21181000000058c457a9100000004a9e45b3100000004ff6fc351000000041d11730100000005c34e9c1100000004049f90410000000276c23df100000001e9f4f3e100000007aeaa49b10000000628c40f51000000048eeab7710000000368ee77110000000368e32d3100000001a0cb3801000000034c9e6de100000001198d27410000000119841f61000000000000000,0x36914cd30000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,45],⟨[0,1],[]⟩⟩,[(10407,.height 6),(21837,.vote 2 3),(24123,.vote 3 4),(31523,.vote 4 5),(221,.successor 1),(1704,.successor 2),(537,.nested 2 3),(6012,.both 4 5),(3637,.successor 5)],0x10000000ba1e4f5010000000abfb4a6810000000962b9fda100000007f6634b810000000762d9b84100000005eed2354100000006a11c2581000000052d175481000000043d57094100000002e058eb610000000306c6a441000000024511278100000006544ef0c100000005a1f7a0c100000004d2efde0100000003a209e161000000022658ac01000000018361ec010000000216fab3c10000000164a5fb81000000000000000,0x69a4c000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,3,5,47],⟨[0,1],[]⟩⟩,[(9937,.height 6),(28072,.vote 2 3),(25127,.vote 3 4),(25281,.vote 4 5),(2072,.successor 2),(5792,.both 4 5),(3719,.successor 5)],0x10000000b4128e5010000000a6c51ec0100000008d7dc8e0100000007a4ccd20100000006da72d901000000058f0c50010000000628a90a0100000004dd3d4a01000000042b50080100000002c792b20100000002c78736010000000215adc20100000006d47c3f01000000058f25640100000004c4e68c01000000037978b0010000000215b1fa010000000163cbfc010000000163c7c401000000000000000,0x6440000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,55],⟨[0,1],[]⟩⟩,[(10765,.height 6),(20858,.vote 2 3),(24338,.vote 3 4),(31589,.vote 4 5),(331,.successor 1),(1115,.successor 2),(5889,.both 3 4),(3115,.both 4 5),(2000,.successor 5)],0x10000000aec1cc1d10000000a00cfb66100000007e232c5f1000000072d56354100000005db0080d10000000531c90bb1000000050ec598710000000459ec0c41000000082842bcd100000005b605eea100000003eb0b6ff100000002f03efce100000005ecdeec610000000537faafa100000003196266c10000000264812e81000000043718518100000001f5898e010000000169bd19a1000000000000000,0x5282a120010000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,63],⟨[0,1],[]⟩⟩,[(9750,.height 6),(17444,.vote 2 3),(37594,.vote 3 4),(35212,.vote 4 5)],0x10000000ae57f540100000009ce8c320100000008b799100100000007a0a5ee0100000007a0a5ee010000000689b2cc010000000689b2cc010000000572bfaa010000000689b2cc01000000045bcc8801000000045bcc88010000000344d966010000000689b2cc010000000572bfaa01000000045bcc88010000000344d966010000000344d96601000000022de64401000000000000000,0x200000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,2],⟨[0,1],[]⟩⟩,[(6311,.height 6),(19821,.vote 2 3),(21147,.vote 3 4),(20273,.vote 4 5),(30784,.vote 5 6),(319,.both 3 4),(595,.both 4 5),(750,.nested 5 6)],0x100000007a65865d100000006ef03b9210000000607cd27d10000000575fb54810000000543bd5311000000049f97ee31000000049d57697100000003fa725301000000037ebcea4100000002cd4a8b01000000033a27d7f10000000292819fe100000001a04dae8100000001657a088100000001656492c1000000013e33f60100000000d03a9cd100000000b7ffeb21000000007d2b7c810000000045e21131000000003fd67101000000004fa2b4e100000000341e82d1000000001ea5f0f1000000001619b3e1000000003ade60e10000000013a309410000000013984e61000000000000000,0x1c006e737547c70e2400000664005cc93a96821000c00080ad00000000574000000000,15⟩,
  ⟨⟨[0,0,1,1,3,7,3,2],⟨[0,1],[]⟩⟩,[(12284,.height 7),(13567,.vote 3 4),(10280,.vote 4 5),(22645,.vote 5 6),(15402,.vote 6 7),(223,.successor 2),(3260,.both 3 4),(6074,.both 4 5),(7481,.nested 5 6),(8784,.nested 6 7)],0x10000000e302ca4010000000ce8451a610000000af988be010000000bbbf26041000000097f919a0100000008fef96da10000000839b0068100000007d2a0454100000008154fa48100000006a62fde9100000005dded926100000004b18dfbc1000000064214c5b100000003e94a3e3100000003e94234610000000258c1f201000000070a7e4c6100000006a66cfe61000000044d8d855100000003e975c911000000044d857b8100000003853f75e1000000029b9d704100000001f4ba71b100000003e9564f4100000001f4aeb9b100000001f4a6afe100000000c8458801000000097e8b7401000000089ac6ae6100000007d296b8410000000579c089a100000004b18a254100000004f439848100000003e93c82910000000320fa36610000000258bd63c100000003e943ffc100000001f49c6a3100000001f494606100000000c836e2010000000515cfb56100000004b1bb304100000002bd0072a10000000258e57f41000000029b94de8100000001f4b34d91000000012c71016100000000c84f9fc10000000258cc510100000000c8463fc100000000c83fd181000000000000000,0xf1960cc03038070007080000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,3,7,3,3],⟨[0,1],[]⟩⟩,[(11319,.height 7),(3540,.vote 2 3),(16068,.vote 3 4),(11887,.vote 4 5),(21910,.vote 5 6),(11483,.vote 6 7),(206,.successor 2),(3004,.both 3 4),(5597,.both 4 5),(6893,.nested 5 6),(8094,.nested 6 7)],0x10000000dc15d2f610000000d07047ab10000000a1cb70f410000000acfdea6a100000008c098eae1000000084a177171000000079430afc100000007353dd2e100000007d80d11c10000000620716d210000000567f3b85100000004532330a100000005c443bfd1000000039aa81381000000039aa120a10000000229944f0100000007acb6c98100000006207de12100000003f6fc4751000000039aa3a9d1000000047af70251000000033e5cc83100000002671f5b8100000001cd503e41000000039ab0a2f100000001cd5a344100000001cd53416100000000b8893601000000091011d1b100000007353098a1000000050badfe71000000045318fae100000004f5e839c1000000039a91302100000002e2137b510000000229878ea1000000039aa77b3100000001cd510c8100000001cd4a19a100000000b881e30100000005d1c954310000000453290ca10000000285e763f100000002299351e100000002cc6290c100000001cd4c78a10000000114cec3d100000000b883c8a100000002299db2c100000000b88bc0a100000000b8863181000000000000000,0xf3ac1ce0381c00e0003c90000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,3,5],⟨[0,1],[]⟩⟩,[(6685,.height 7),(18527,.vote 2 3),(19335,.vote 3 4),(15344,.vote 4 5),(16148,.vote 5 6),(10042,.vote 6 7),(1700,.both 3 4),(3167,.both 4 5),(3807,.nested 5 6),(5246,.both 6 7)],0x1000000088fed5cf10000000804bd1441000000061243cd41000000061e1409a100000004c7ffebc10000000469dfa5d100000004768884010000000414090de100000004591b8ca1000000037773703100000002eba345b100000002726abca10000000343469f81000000020a06ee61000000020a0b0f71000000013935c84100000004c1865541000000037776d4d1000000025fdb2311000000020a04dcb100000002834c053100000001d5d78a31000000014a0605b10000000105011e01000000020a1050c1000000010504c781000000010508e89100000000686742c100000003d40bde2100000004140fbbe100000002a0b7d7a100000002726c02e1000000020a0a0691000000013934f461000000020a1050c1000000010504c781000000010508e89100000000686742c1000000027272b0e10000000139363aa1000000010507dfb10000000068666ee100000001393f64410000000068695ce100000000686caa81000000000000000,0x8000000f34c0e400ec01cea0010010000008000000218301a0000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,3,7],⟨[0,1],[]⟩⟩,[(6822,.height 7),(18948,.vote 2 3),(19871,.vote 3 4),(15124,.vote 4 5),(15892,.vote 5 6),(9138,.vote 6 7),(1735,.both 3 4),(3232,.both 4 5),(3885,.nested 5 6),(5354,.both 6 7)],0x100000008bcd46421000000082eca536100000006050de9d1000000063e272ce100000004e10be0110000000480ff53a10000000477664471000000042967d221000000046fea83710000000389a11b9100000002faef3881000000027f3b82c100000003545dd1f10000000214b234a10000000214ba68a1000000013f9baec100000004da6bd12100000003899a2831000000026c375eb10000000214aa424100000002907363f100000001df6fd1b10000000150ba41d1000000010a500b310000000214bc70f1000000010a550881000000010a5d3c81000000006a84584100000004299173a1000000027f5671210000000214d1e6b1000000013fae7a010000000214cec071000000010a675801000000010a6f8c01000000006a92fe41000000027f457aa1000000013f9d7661000000010a626b11000000006a887d81000000013fac0221000000006a8c7b61000000006a930b61000000000000000,0x3cd3039003a01ce0004400800001000002186060000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,3,7,3,9],⟨[0,1],[]⟩⟩,[(7940,.height 7),(26331,.vote 2 3),(20519,.vote 3 4),(15617,.vote 4 5),(12646,.vote 5 6),(4973,.vote 6 7),(83,.successor 2),(210,.successor 3),(2269,.both 4 5),(3698,.nested 5 6),(5714,.both 6 7)],0x10000000a7cbea65100000009cd33140100000007f666c081000000079fa108a100000007035ae42100000006430b7b310000000628cdce81000000057203b021000000045b2c76d1000000038a193741000000041579be91000000034466a66100000003acd6350100000002b8eca19100000001e7dc1de100000001a229dbc100000005b7d261010000000415a39ee100000002febad20100000002b91bf6c1000000027350a7b100000001d0bd0bb100000001d0b5d021000000015c8fe1b1000000022d85da71000000015c746a7100000000d1153ca1000000008b634941000000044a6a75e100000003cfccb19100000003b58f04e10000000344768b21000000022d9e3e3100000001a23ccaa1000000015c746a71000000008b63494100000001e7f1313100000001a24caf6100000000d1260711000000008b763821000000008b603f21000000000000000,0x769c8220c0000006800003581a0404000000000800000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,3,11],⟨[0,1],[]⟩⟩,[(7698,.height 7),(26157,.vote 2 3),(20316,.vote 3 4),(15822,.vote 4 5),(13369,.vote 5 6),(5028,.vote 6 7),(81,.successor 2),(204,.successor 3),(2200,.both 4 5),(3585,.nested 5 6),(5540,.both 6 7)],0x10000000a2ac7220100000009809bb48100000007a0c94e410000000763fb378100000006b546058100000006121e6b4100000005e143e04100000005475f1f810000000439413241000000036e805cc100000003f589cbc1000000032acee501000000039030f5a100000002a3a65ea100000001d9077bc1000000019561e181000000058b0baf0100000003f595968100000002e74e50e100000002a3afe42100000002602f9b0100000001c27b05c100000001c27604810000000151d346c1000000021c8d84c10000000151ceb2e100000000cab57b4100000000871bbe8100000003b2219201000000032af02581000000021ca8b10100000001957ba9810000000151e1026100000000872a648100000001d90d3241000000019570f80100000000cabeb5c1000000008726e0810000000087233701000000000000000,0x3b4e411230000006800007581a0408000040002000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,3,13],⟨[0,1],[]⟩⟩,[(6429,.height 7),(22767,.vote 2 3),(20561,.vote 3 4),(18976,.vote 4 5),(14603,.vote 5 6),(7479,.vote 6 7),(1,.both 3 4),(1805,.both 4 5),(2887,.nested 5 6),(4493,.both 6 7)],0x100000008a4768201000000080e6cd70100000006ab0ab751000000065ac2910100000005b02cc121000000051a29df51000000053b2ad5b1000000049f80ebe100000003785f2e6100000002d9bed85100000003668f52f100000002d169914100000003084fc0210000000259345721000000018d4f6df10000000172247161000000048d69bea100000003488a4bc100000002c179b1710000000241a0866100000001f48d04f1000000017df7b9c1000000018a593811000000012c98dff100000001c4bb1411000000012c9ecc5100000000afad81310000000081accf2100000002f3a131a10000000298cdaf61000000014c6323e10000000115045151000000006ecad321000000014c6d3601000000006ecd7da1000000006ed23ac1000000000000000,0x200074c03269823000040000000042000100341a8001000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,3,7,3,15],⟨[0,1],[]⟩⟩,[(6441,.height 7),(22687,.vote 2 3),(20426,.vote 3 4),(18993,.vote 4 5),(14566,.vote 5 6),(7687,.vote 6 7),(1807,.both 4 5),(2892,.nested 5 6),(4501,.both 6 7)],0x100000008a8b0d82100000008125cbf61000000069b782981000000065de7c4e100000005b31cde11000000051cc8c551000000052ae9938100000004a1d944010000000379f8ae9100000002db0a94b1000000036853cad100000002d2dcb7010000000309a7a7e1000000025a565571000000018dfb54310000000172df6a61000000048f9e59b1000000034a28c15100000002c2ed1b010000000242cdd59100000001f5784141000000017eb72851000000018b34c7e1000000012d3d652100000001c5781b01000000012d2b15a100000000aff9fa110000000081f00421000000029a193381000000014d0caaa100000001157e4b21000000006eff6221000000014d1b0d21000000006f0de661000000006eff4061000000000000000,0x4003a6031a608c000800000010800040206400000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,3,19],⟨[0,1],[]⟩⟩,[(4657,.height 6),(3704,.height 7),(25830,.vote 2 3),(22078,.vote 3 4),(18798,.vote 4 5),(14123,.vote 5 6),(5213,.vote 6 7),(2410,.both 3 4),(1117,.successor 4),(2070,.nested 5 6)],0x10000000a8b225e8100000009d4d2c34100000007935ecbe100000007849acdc100000006779dfd01000000061271c4c100000005aad075a1000000053462d841000000065c6302b100000004ea4b71910000000456434b810000000378345f01000000032e55547100000002063b878100000002e42802d100000001bc16860100000005c8a1dec1000000040c716b41000000029a486241000000025040f7c100000003a9983e41000000029a2fbce100000001ed7bc98100000001721becc100000002063d81c100000000de1be3410000000172153dd10000000094078201000000040c44fab100000002e4312a91000000025029048100000001bc1dd9010000000172153dd1000000009407820100000002502df62100000001721e659100000000de163f8100000000940ed5010000000094097c41000000000000000,0x1ccc08060da0080048000698103502354048000000400000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,3,23],⟨[0,1],[]⟩⟩,[(3957,.height 6),(3218,.height 7),(25414,.vote 2 3),(21674,.vote 3 4),(18373,.vote 4 5),(15963,.vote 5 6),(6716,.vote 6 7),(2048,.both 3 4),(878,.successor 4),(1759,.nested 5 6)],0x10000000911c325c10000000872cc5e0100000006904626c1000000067b9cd981000000059d249941000000054324ad4100000004ed1a9cc100000004846d550100000005881ffbc10000000449946ea100000003cbc83ec1000000030b0ad08100000002b7ea010100000001bc51f001000000028934310100000001898ff40100000004ee1cce410000000374b28dc1000000027b1d038100000001fb484d41000000033fe4cae1000000024243e4c100000001c67dcae10000000144a2fea100000001bc59ac0100000000c0bfac0100000001449eee010000000085e558010000000274f1baa100000001795ac881000000013a76d501000000007dc54401000000013a8490a1000000007dd04081000000007dcd0001000000000000000,0x1ccd88200c0d480080012020034c06034c848d3210880000000080000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,3,7,3,27],⟨[0,1],[]⟩⟩,[(5044,.height 6),(2802,.height 7),(23711,.vote 2 3),(24245,.vote 3 4),(19281,.vote 4 5),(17314,.vote 5 6),(5361,.vote 6 7),(2242,.nested 5 6)],0x10000000a3587b881000000096517200100000008346f2e810000000784110901000000075ea62d8100000006938dfd8100000006737b8a8100000005a30af2010000000502b25c8100000004122f510100000004b287e68100000003c204db0100000002a968eb010000000231293a010000000231293a0100000001e0fec4010000000502c8558100000003c2172a8100000002d1941f01000000028165ff8100000002d189228100000002167b648100000002167dd5810000000190dd75c10000000190d44e0100000000f07f620100000000f07f620100000000a054ec0100000002815eac8100000001e106170100000000a054ec0100000000f08a5e8100000000a05c3f01000000000000000,0x194c04100210002400034c00108000000004000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,3,31],⟨[0,1],[]⟩⟩,[(4496,.height 6),(2498,.height 7),(24361,.vote 2 3),(23093,.vote 3 4),(19130,.vote 4 5),(17605,.vote 5 6),(6818,.vote 6 7),(1998,.nested 5 6)],0x10000000919becb81000000085fefa801000000075061d58100000006b32797010000000691cf368100000005dcc38e8100000005c02ea98100000005065f8601000000047773638100000003a10f5b01000000042ffb7d810000000359977501000000025f7b230100000001f4474a0100000001f4474a0100000001accf640100000004775d6a81000000035985258100000002ca990301000000023bace08100000002832c198100000001dc69ab8100000001f43a78c100000001654e56410000000165577e0100000000d667b20100000000d667b201000000008eefcc0100000001acc81101000000008eefcc01000000008ee87901000000000000000,0xca6020200210000240000326008086000000000040000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,3,39],⟨[0,1],[]⟩⟩,[(2142,.height 6),(5723,.height 7),(13729,.vote 2 3),(18893,.vote 3 4),(15938,.vote 4 5),(25512,.vote 5 6),(12214,.vote 6 7),(137,.successor 2),(1995,.both 3 4),(3718,.both 4 5)],0x10000000a0fc08d210000000942dc6fe100000007c1178451000000075890be610000000688c9bab100000005e8f0a08100000005fe807471000000056e4fb321000000068c911001000000054590fe0100000004793080e100000003fe9a39c100000006082385c10000000465297b810000000465122c51000000030982f80100000004f2d228e10000000383176b610000000250bfc781000000021367542100000002cb335181000000021354ae61000000015b909be1000000011e42cec100000003651143e100000002329d0801000000023285b8d100000001477902010000000264ef326100000001327af681000000013263a751000000007a90f401000000016fc80121000000007a9e37a1000000007a8b91e1000000000000000,0x108d0800224c040000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,3,47],⟨[0,1],[]⟩⟩,[(2544,.height 6),(4066,.height 7),(21881,.vote 2 3),(25444,.vote 3 4),(17002,.vote 4 5),(17466,.vote 5 6),(6858,.vote 6 7),(848,.successor 2),(2370,.both 4 5),(1522,.successor 5)],0x10000000895e631e100000007f607e3810000000645a0de81000000064150284100000005ee871741000000051e22e8e100000004fbec9281000000048c9591c100000003b233fda10000000320a3cb4100000003696b2da100000002d7dafb4100000003d69ed2f100000002d7dbb21100000001fd7db00100000001b4b4e0010000000443d553810000000320af384100000002464ac8e100000001fd8641c100000001b4b64da1000000012326d211000000012324ada100000000da5d4b4100000002464da421000000016befa21100000000da5a7001000000009191a001000000016befa211000000009191a0010000000091947b41000000000000000,0x601201253000000000022c612602000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,3,7,3,55],⟨[0,1],[]⟩⟩,[(50,.height 6),(4560,.height 7),(15126,.vote 2 3),(22924,.vote 3 4),(21308,.vote 4 5),(22630,.vote 5 6),(13356,.vote 6 7),(47,.both 3 4)],0x100000006add9f181000000062a27e5e100000005a439e6910000000521f96521000000051f459741000000049d101271000000049c3e00310000000419cae46100000003a561f9b100000003200bc9810000000398641e0100000003147f7801000000030fbb5161000000028a30dcc100000002155f6921000000020cb62c0100000004947679e1000000038f246521000000030ba948710000000289d25061000000021282fd21000000018e9b02f10000000209d9c0010000000187635001000000028a3785210000000184e57061000000010ab308c10000000104ece00100000000072f60710000000002dc6c010000000002e31461000000000000000,0x40000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,3,63],⟨[0,1],[]⟩⟩,[(3456,.height 6),(3456,.height 7),(13980,.vote 2 3),(21792,.vote 3 4),(19628,.vote 4 5),(27595,.vote 5 6),(10093,.vote 6 7)],0x100000009450c0001000000087f4b000100000007b98a000100000006f3c9000100000006f3c90001000000062e080001000000062e08000100000005684700010000000505668001000000043fa5800100000004a286000100000003dcc50001000000034874400100000002b423800100000002b423800100000002514300010000000379e4800100000002b4238001000000025143000100000001ee6280010000000251430001000000018b820001000000018b8200010000000128a1800100000001ee6280010000000128a180010000000128a1800100000000c5c1000100000000c5c10001000000000000000,0x308080081002000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,3,67],⟨[0,1],[]⟩⟩,[(5576,.height 3),(36377,.height 7),(11453,.gap 3 6),(13623,.nested 4 6),(13623,.nested 5 6),(19349,.successor 6)],0x1000000268e9c86a100000024cac8cd210000001e2c151cc10000001e72d7bc8100000018f43ab8010000001a0207910100000014cb8336c100000014eee39c410000001a020d0f4100000014eee83021000000107e332dc10000000cafd4b3c100000014eee830210000000cafd4b3c10000000cafda320100000005b577be010000001e7319a7810000001aa4b33e4100000014ef1b75210000001120b4218100000014ef2009010000001120b99fc10000000cafe974410000000983edb7a10000001120b99fc10000000983edb7a10000000983f24b8100000003ce59980100000014ef2dc4a10000001120ca1a810000000caff9ef010000000983fb73410000000cafff6d41000000098400072100000005b596dec100000003ce649481000000098400072100000003ce64948100000003ce683e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,7,3,71],⟨[0,1],[]⟩⟩,[(6613,.height 3),(36244,.height 7),(10583,.gap 3 6),(13756,.nested 4 6),(13756,.nested 5 6),(19048,.successor 6)],0x1000000270c04b68100000025279e5d810000001eb08317010000001ebfb4400100000019550a69010000001a43ba6a01000000151c3701010000001523cbec010000001a43d063010000001523de3b8100000010e965af010000000ccfdb8e010000001523de3b810000000ccfdb8e010000000ccff1870100000005c400720100000021a16d0fc10000001ae78a73010000001694908621000000114ba972010000001694aa28a1000000114bbf6b010000000d73c53981000000099bd60481000000114bbf6b01000000099bd60481000000099be8540100000003d7f68801000000114ba97201000000099bc3b501000000099bd6048100000003d7e7e201000000099bd6048100000003d7e7e20100000003d7f68801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,7,3,75],⟨[0,1],[]⟩⟩,[(41059,.height 7),(4195,.vote 5 6),(18249,.nested 4 6),(18249,.nested 5 6),(18249,.successor 6)],0x100000026eb3d99810000002563b20101000000201eea87410000001e975eeec1000000237c64fb0100000022d71893010000001d925119410000001c0ac580c1000000197e19c3410000001464ddbf8100000016f180554100000011d84451810000001464ddbf8100000010fec4ff410000000a3265b80100000007a5cc4a0100000022d71893010000001c0ac580c10000001c0ae58be100000016f19bcc81000000161804104100000010fec4ff4100000010fecb19c10000000cbf16096100000010fec4ff410000000cbf16096100000007a5cc4a01000000051932dc0100000010fee691010000000cbf2cecc100000007a5e7c1410000000519452b810000000519452b81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,7,3,79],⟨[0,1],[]⟩⟩,[(41220,.height 7),(3820,.vote 5 6),(18320,.nested 4 6),(18320,.nested 5 6),(18320,.successor 6)],0x1000000271253b401000000258938f001000000203f3214010000001eb617500100000023a006900100000022fa0c54010000001db00578010000001c26eab4010000001997be1801000000147964e0010000001708917c0100000011ea384401000000147964e001000000110fd410010000000a3cb2700100000007ad85d40100000022fa0c54010000001c26eab4010000001e124c29010000001708917c010000001685889001000000110fd4100100000011ea3844010000000ccbdf0c01000000110fd410010000000ccbdf0c0100000007ad85d401000000051e5938010000000ccbdf0c01000000051e593801000000051e593801000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,3,7,3,83],⟨[0,1],[]⟩⟩,[(26901,.height 7),(6910,.gap 3 6),(11150,.both 4 5),(37331,.nested 5 6),(17708,.successor 6)],0x10000001892220c4100000018ad93fce1000000127930da0100000012ac152c010000001190e5f69100000013f65740e10000000dc1f41e010000000eba8aca01000000112cd04a210000000c7bfa88410000000d3b45e8210000000950228041000000068206887100000003de07a1c100000002bc857f01000000011c122b010000001e62c626610000001764cb1a8100000018d9f42801000000129be119c100000015e58638a10000001038343bc10000001122af84210000000c3b0fe141000000093486b0e100000005c1f177c1000000047fc6bc81000000020e0716010000000fdc198f210000000b35cb1d410000000bff9dcd21000000081f01b541000000018b64b401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,3,87],⟨[0,1],[]⟩⟩,[(26654,.height 7),(6841,.gap 3 6),(10994,.both 4 5),(37481,.nested 5 6),(18030,.successor 6)],0x10000001878d5d3c100000018a54ded210000001258ea0c81000000129c808c8100000011709660f100000013f44d5f010000000da635b8410000000ead853341000000112e9df6e10000000c75c5acc10000000d474a53e100000009522b04c1000000065ff9811100000003c37b414100000002a79b7e01000000010b72cc010000001e0159d2a1000000170c2bc001000000187d7a1d01000000124a513f41000000159e492a610000000ff9102e4100000010ee71bde10000000c0cf1bcc100000008e7bbd921000000058785e9410000000452249b8100000001ed7820010000000b40e568c10000000832017cc1000000018771f601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,3,91],⟨[0,1],[]⟩⟩,[(28352,.height 7),(8209,.gap 3 6),(10447,.both 4 5),(36392,.nested 5 6),(16600,.successor 6)],0x10000001993b926a1000000195dc29bd100000013705d709100000013505ed4f100000011810ef75100000013b08dca210000000dc62a5fc10000000e910847210000001202901c310000000d390a22610000000d582bf3310000000979827c6100000006efbd9ef100000003fa1d8461000000034e1e720100000001644fd20100000020eec983d1000000199b3651f100000019fb6547210000001395b05921000000184d679931000000123db234610000001266ded2310000000d4205f0610000000aae3645f1000000067266c06100000005c667ae0100000002a07470010000000bd5bbba3100000008011d1061000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,3,95],⟨[0,1],[]⟩⟩,[(27961,.height 7),(8172,.gap 3 6),(10410,.both 4 5),(36449,.nested 5 6),(17008,.successor 6)],0x100000019667aa4c10000001947b49aa10000001341350d0100000013385307010000001150ff48b1000000139c9ffb010000000d9a3b19410000000e7b26974100000011ef05e4610000000d23781ec10000000d4a18a86100000009685866c100000006d2f6ee5100000003e0a3bf410000000334cc8301000000014d47d301000000205042fca100000019117812010000001975c506010000001324e24b4100000017c82aef6100000011cd33d2c100000011fdc930610000000cec9f97c10000000a4d494b51000000062b8cc541000000057fb589010000000272bc5601000000080726ebc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,3,103],⟨[0,1],[]⟩⟩,[(39172,.height 7),(2069,.vote 5 6),(19586,.gap 3 6),(19586,.gap 4 6),(19586,.successor 6)],0x10000001f1b6db2010000001ceb118c010000001a9d1c7e810000001a9d1c7e810000001429a0f4010000001429a0f40100000011dbabe68100000011dbabe6810000001429a0f40100000011dbabe6810000000b68305c01000000091a3b4e810000001813f5a2010000000e97bba8010000000e97bba80100000006911472010000001a4451c8010000001813f5a2010000001182e130010000000e97bba8010000001182e130010000000e97bba80100000008c1709801000000069114720100000013b33d56010000000af1ccbe010000000af1ccbe010000000460b84c010000000af1ccbe010000000460b84c010000000460b84c01000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,1,3,7,3,111],⟨[0,1],[]⟩⟩,[(35959,.height 7),(30499,.vote 5 6),(12692,.gap 4 6),(9669,.nested 4 6),(11181,.successor 6)],0x100000020f5e68a010000001e762783c10000001cce830fa10000001a4ec409610000001e232506c10000001bb13c5c410000001a0997e8210000001789d8e1e100000013627cba81000000109d8de981000000109d9193010000000dd8a2c2010000001627608f0100000012761ddd410000000b13b04781000000084ec5200100000018ec27178100000016273f998100000016273f998100000012760cc6410000000dd88576010000000b139df8010000000b139df801000000084eb67a0100000012760cc6410000000dd88a09e1000000084eb67a010000000589cefc010000000589d2a581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,3,119],⟨[0,1],[]⟩⟩,[(23461,.height 7),(7268,.gap 3 5),(9644,.both 4 5),(41384,.nested 5 6),(18242,.successor 6)],0x100000016ccd8d0a10000001773cfbd6100000010e76ee5e100000011a2ad7a610000000f44ec39e1000000125eebc8810000000bd28af1010000000d5db9f18100000010a5a1c9c10000000bfcb1f2810000000c83aed3c100000008aaaf688100000005af4a5561000000030a37a4810000000259b3a50100000000a791f3010000001a72579f41000000140678bbc100000014c2c4ab410000000f26d633c100000012f5a285c10000000dc08202810000000e15fffdc100000009b0cfe68100000007467045c10000000410582281000000037d23cc81000000012aa23201000000019fe0d801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,3,7,3,127],⟨[0,1],[]⟩⟩,[(22511,.height 7),(7822,.vote 5 6),(7270,.gap 3 5),(9417,.both 4 5),(37587,.nested 5 6),(15393,.successor 6)],0x1000000158784796100000015dc83fdf1000000102b19f7910000001096ad55b10000000e5befc74100000010ea6603f10000000b3b5ddb810000000c7429e6610000000f574f1c110000000b2f3fb1210000000b3530341100000007dd1fdb2100000005d40c684100000003326024a1000000028feb0a0100000000ddc958010000001a59d881f10000001431b375a100000013e29281f10000000eaa26e8b100000012eee2da010000000ddf1487610000000d6ac8af1100000009502453210000000809a4e34100000004a5649ca10000000402ef820100000001974b9401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,5,2],⟨[0,1],[]⟩⟩,[(6916,.height 7),(9358,.vote 2 3),(18327,.vote 3 4),(14898,.vote 4 5),(19145,.vote 5 6),(20768,.vote 6 7),(1293,.both 3 4),(2409,.both 4 5),(2896,.nested 5 6),(3991,.both 6 7)],0x1000000092861a36100000008649fd32100000007315905f100000006b3185ce10000000570be1ac100000004e00b65510000000565f5e37100000004bd38cea100000004c84b10510000000411b508f1000000037df07c310000000316c5cd81000000039b6ee7310000000292f920d10000000292f8009100000001bfc0402100000003c32bbe410000000326081eb100000002910f451100000002100aaef1000000020281abb1000000014979b40100000002100adb8100000001497a5a610000000149793a2100000000b827a161000000047b600a710000000413b20ae1000000031a52360100000001a3590f2100000001dc9a492100000001e7ac8ad1000000018d2a542100000000f965c76100000000ee4ee961000000018d268e8100000000c6960d6100000000c694ed21000000004f70fd6100000001dc8e408100000000ee47510100000000c68fdab1000000004f6ceea100000000ee4774a1000000004f6d73c1000000004f6c8d21000000000000000,0x4300001db8bc072c000600038c00020324000399800000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,3,7,5,3],⟨[0,1],[]⟩⟩,[(6844,.height 7),(9394,.vote 2 3),(18736,.vote 3 4),(15142,.vote 4 5),(19849,.vote 5 6),(20367,.vote 6 7),(1181,.both 3 4),(2199,.both 4 5),(2644,.nested 5 6),(3644,.both 6 7)],0x1000000091218c751000000085f8ad2e10000000737d3e67100000006b56aebc1000000058f1ba73100000004fbdbd5310000000576187dd100000004cce579c100000004d72093e1000000042138cd21000000039a474531000000032ceb5ee1000000039e543a4100000002a557a24100000002a570c88100000001d5687c8100000003a6e2ed810000000305c0c7d1000000028ce1f4410000000207f4d4f1000000020343a8010000000152b4df110000000207e22a0100000001529ef6810000000152b81cc100000000c66e598100000003b8f4b9e100000002d5432c41000000017eeb427100000001b32c13c100000001bd672de1000000016ab693e100000000e3c50bf100000000d9a05261000000016a86f60100000000b543c28100000000b55ce8c100000000488bc98100000001b314064100000000d988b74100000000b5591c21000000004888bf6100000000d979c821000000004877388100000000488b5721000000000000000,0x400003b74f01cb800064001c6000101c9000073300000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,3,7,5,5],⟨[0,1],[]⟩⟩,[(6224,.height 7),(11801,.vote 2 3),(19867,.vote 3 4),(14766,.vote 4 5),(20442,.vote 5 6),(18635,.vote 6 7),(1066,.both 3 4),(1986,.both 4 5),(2388,.nested 5 6),(2826,.nested 6 7)],0x10000000879fc46e100000007d0932ec100000006f432bd61000000065b1d9f01000000051cb638e1000000048f8ee2a10000000540fce8210000000492b7930100000004813d619100000003effd7261000000035b944721000000030bcc7b41000000036e7964b10000000289cc0f210000000289cc971100000001c65beb0100000002da6c20f100000002cde5617100000002210f69a100000001e8ae7d8100000001e82592410000000144f0489100000001e89741110000000144e466610000000144e4ee5100000000c26f640100000002c6ce1761000000028ef0ab0100000001d607a6210000000188fa0301000000014777946100000000c47e4f410000000147686fd100000000a3b5952100000000a3b61d1100000000417d230100000001a01af9e10000000188fc1f0100000000f0d1aba100000000c4829a0100000000a3bebce1000000004184094100000000c470034100000000417a878100000000417af441000000000000000,0xe5e678072708001e6080398000e260000807260000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,3,7,5,7],⟨[0,1],[]⟩⟩,[(5835,.height 7),(10384,.vote 2 3),(19206,.vote 3 4),(15521,.vote 4 5),(22148,.vote 5 6),(21458,.vote 6 7),(665,.both 3 4),(1239,.both 4 5),(1490,.nested 5 6),(2053,.both 6 7)],0x100000007f80c78310000000756829f81000000067fef3c3100000005fdd30ce1000000054b0e96b100000004bb255bb100000005114eb2710000000479582fa1000000044320548100000003c11b4581000000038b4ef9b1000000031db683010000000308e33a4100000002657d7e6100000002657a924100000001eaef006100000002de767241000000024199dac10000000230f2bc0100000001ad68f3410000000198f2d6610000000132d156e100000001ad4ba5610000000132bf1a210000000132bd276100000000e10ac62100000001989d2e4100000000f52d172100000000cc4b3991000000007a9630a100000000cc40b6f100000000662085a100000000661f4df10000000028d9742100000000f5375dc1000000007aa0bac100000000662b97410000000028e34861000000007a8d84a10000000028da2a010000000028d930a1000000000000000,0x86101800737330e0e04e4e1000064001d0c000040e9980000080719800000000000020000000000000000000000000000002000000000000000002000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,3,7,5,9],⟨[0,1],[]⟩⟩,[(3865,.height 7),(7031,.vote 1 2),(26141,.vote 2 3),(24246,.vote 3 4),(15342,.vote 4 5),(11908,.vote 5 6),(6275,.vote 6 7),(1020,.both 4 5),(1632,.nested 5 6),(2540,.both 6 7)],0x10000000527862b4100000004bb1729010000000451b5478100000003d9a4c1810000000360e9cc4100000002ef236e41000000035285ca0100000002d1e0e1010000000208debfc100000001caa215410000000203024f4100000001bf6e490100000001db1e97410000000174dd9d01000000010185ce4100000000eba34a810000000218335bc100000001eefeb9c100000001a69220010000000157145e8100000000f01a0a4100000000ba715ec10000000113b4208100000000ba715ec100000000771120c100000000567fe58100000001b06a50c10000000169e3e58100000001cd4641410000000177e14b0100000000d442ac0100000000bbee9881000000009c9ddf41000000003ea37f8100000000f20a030100000000bbf6cc81000000003ea79981000000003ea79981000000000000000,0x1c1c040380822039027b30b88600cd400b8000000180c640ea000e3a888000102001201838000000c01da08063b40504e39d6020002000040000000c0000080000002000000000000000000000002400000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,3,7,5,11],⟨[0,1],[]⟩⟩,[(4125,.height 7),(22675,.vote 2 3),(22401,.vote 3 4),(18197,.vote 4 5),(17216,.vote 5 6),(11575,.vote 6 7),(749,.both 4 5),(1198,.nested 5 6),(1864,.both 6 7)],0x100000005a79c1d3100000005332aebc100000004b91e72c10000000443fbb2a100000003e382ee210000000372fd2f3100000003b41b8ac10000000338abf46100000002a522711100000002529c23a1000000027bf711110000000225855121000000021655d67100000001c9fb982100000001754e7e81000000014060c7010000000240bd069100000001d9ee93c100000001bc7088510000000157fa52710000000137624e3100000000e4fe3b61000000013900de5100000000e507632100000000c5fb9f810000000089370301000000010985a1b10000000113cfe861000000009bb686910000000089e048210000000072f210a1000000002df2c1010000000089f7a561000000002dfac621000000002e021921000000000000000,0x22c70004000d8408028c01ba8ed3a0e4a0e013800199900000000010010070084000104002c0008802c00ed00c1d73980c0031cca1020301300040000068000006018080c06000010000080000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,3,5,9],⟨[0],[1]⟩⟩,[(6677,.vote 1 2),(39872,.vote 2 3),(19537,.vote 3 4),(10295,.vote 4 5),(256,.both 1 2),(821,.nested 2 3),(667,.successor 3),(3745,.both 4 5),(6978,.both 5 6),(11152,.late 1 7)],0x10000000be746f6c100000009da9e2251000000096faba0e100000007a37639f100000006bd756fc1000000062438859100000004f17b89c100000005b1042341000000047e4deec1000000040b43fe9100000002fed8fad100000002feecefe1000000023f2389a1000000040b18867100000003982372b100000002febddca1000000023f135e9100000001590938a100000000e6050141000000040b7170010000000325602b11000000039843d50100000002b2395761000000015930b1f100000000e6176ce100000001590944d100000000e60a7da1000000000000000,0xc0c8213284018040000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,11],⟨[0],[1]⟩⟩,[(7913,.vote 1 2),(34834,.vote 2 3),(21584,.vote 3 4),(13554,.vote 4 5),(4436,.vote 5 6),(485,.nested 2 3),(40,.successor 3),(2881,.both 4 5),(5368,.both 5 6),(8906,.late 1 7)],0x10000000adbe6eac100000009404dc5f100000008d511df4100000007b3a9a28100000006c21ef8210000000674afd6e1000000057707b17100000005acd3d5e100000004af2b4fe100000003335236510000000282552421000000033654a951000000026e7786a1000000038265265100000002dac581910000000298c9327100000001f3a0b0c10000000120597d8100000000debbbf01000000026b7694f10000000212f812e100000001097f4bd100000000b10008a100000000b0f801a1000000000000000,0x18240a022800400c40404000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,1,3,5,13],⟨[0],[1]⟩⟩,[(8348,.vote 1 2),(30128,.vote 2 3),(23557,.vote 3 4),(18890,.vote 4 5),(8017,.vote 5 6),(109,.both 1 2),(1592,.both 4 5),(2965,.both 5 6),(6395,.late 1 7)],0x100000007fced0c2100000006dc0d37b1000000068e1593e100000005e640bc81000000051f3e19c1000000049d484f3100000003e5dc9401000000046195abe1000000039774f5a100000002ccaedfc10000000252a1253100000002770519e10000000203338561000000025201686100000002211c3f9100000001c5364fe1000000017f287de1000000012ca25c1100000000d0bc7021000000018702237100000001253fa5410000000061baa5210000000092af86a10000000061ca5b01000000000000000,0x2200124020c820000000880120040000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,15],⟨[0],[1]⟩⟩,[(6483,.vote 1 2),(28970,.vote 2 3),(23952,.vote 3 4),(21430,.vote 4 5),(10488,.vote 5 6),(1001,.both 4 5),(1865,.both 5 6),(5811,.late 1 7)],0x1000000076f603f81000000066db1b8110000000622de2d81000000057431ab4100000004d2265ee100000004854bfee100000003e125d431000000041ba1e401000000037560db0100000002f97b6af10000000275e4c79100000002906e05910000000210c35e81000000027ab4c06100000001f05424e100000001ec1e684100000001649c59e100000001569c165100000000e9a2b4a100000000b878bd21000000003d7df541000000003d7cd2a1000000000000000,0x89040492028c9080000100000002000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,19],⟨[0],[1]⟩⟩,[(117,.vote 1 2),(33013,.vote 2 3),(29741,.vote 3 4),(16128,.vote 4 5),(1569,.successor 1),(4385,.both 3 4),(2816,.successor 4),(4707,.late 1 6),(7523,.late 1 7)],0x10000000b9cc9d8110000000a977751410000000a8573be21000000086ab81971000000075d6870e100000005c95c40d100000004bc083ca10000000542b127d100000004355d23a100000006a9d9a4e100000004bc0a6a710000000381c9fc0100000002a1577d0100000004355f517100000003aebac1e1000000021aae91d1000000019405a6a100000002a15cef81000000010d563201000000043563ad1100000002a15cef810000000194014b01000000010d563201000000010d5a8da1000000000000000,0xa60420003043000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,23],⟨[0],[1]⟩⟩,[(6590,.vote 1 2),(37225,.vote 2 3),(28186,.vote 3 4),(9028,.vote 4 5),(1757,.both 1 2),(3394,.both 3 4),(1636,.successor 4),(1738,.both 5 6),(8668,.late 1 7),(1778,.slope 5 6)],0x100000008cf1fafe100000006c1cb991100000006c21576610000000585a6344100000004b51534c100000003b2b20f110000000294b8558100000003142721a10000000243a01a0100000004495229a100000003141e340100000001d7e02da10000000173251ec1000000034201f14100000002d9b083e100000001a10202e10000000138ba8d61000000020938a76100000000d07f2441000000020938a76100000000d07f244100000000d07afb41000000000000000,0x13011000084c0020000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,27],⟨[0],[1]⟩⟩,[(13877,.vote 1 2),(37372,.vote 2 3),(29674,.vote 3 4),(5204,.vote 4 5),(1256,.late 1 6),(8829,.late 1 7),(3787,.slope 5 6)],0x10000000927a2b401000000076c14e42100000006e691360100000005c608770100000004a57fb80100000004153f020100000002f4b643010000000384f6f90100000002646e3a0100000004a57fb80100000002646e3a0100000001d42d84010000000143e57b01000000036184440100000002d1438e01000000024102d80100000001b0c2220100000001b0c222010000000120816c0100000001b0d81b010000000120901201000000000000000,0x8a020040000100000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,31],⟨[0],[1]⟩⟩,[(13545,.vote 1 2),(34864,.vote 2 3),(33062,.vote 3 4),(6623,.vote 4 5),(1292,.wait 5 6 5),(7978,.late 1 7),(2636,.slope 5 6)],0x1000000078638bf810000000627563bc100000005bdb7838100000004dcee840100000003f536478100000004cb986b810000000304d2fec1000000030d7e0b010000000225c5ce8100000003ee470a810000000225c5ce81000000021ed69181000000013e0d920100000002b73a840100000002435b6e0100000001cf7c5801000000015b9d4201000000015b9d420100000000e7be2c0100000000e7b24d01000000000000000,0x8000000000400000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,37],⟨[0],[1]⟩⟩,[(18156,.vote 2 3),(22004,.vote 3 4),(46433,.vote 4 5),(5,.successor 1),(133,.gap 3 5),(129,.both 4 5),(13141,.late 1 7)],0x10000000e9825fe810000000dd10e64110000000d237f80c10000000ba7eda2810000000a334ebd210000000a268d38a100000008b23b5d7100000008b72a62e100000007429315e100000005e07b91d1000000046c7a47a100000005c9a6d7d1000000045973aca10000000319f9ebd10000000316117ce10000000303168bd100000002ff35b54100000002ff279a0100000002efef1e01000000001ac3abd10000000016e2d541000000000b7c89d10000000007a34ba100000000079c3e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,5,39],⟨[0],[1]⟩⟩,[(24868,.vote 4 5),(529,.successor 2),(15449,.gap 3 5),(14392,.both 4 5),(44762,.late 1 7)],0x10000001c52f93a810000001a2211f48100000017fede86c10000001a98eb2a010000001644d1d6c1000000144e5a7f010000001116d4ce8100000012944dcf010000000f5cc97f010000001116c8e9810000000f5cbd9a010000000a2ebad7810000000874b249010000002188eec791000000195e0503810000001750d4654100000010d2af34c100000010d2a056810000000a014d5c0100000008a20e254100000003740b9b010000000373ffb601000000000000000,0x40000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,5,45],⟨[0],[1]⟩⟩,[(14661,.vote 3 4),(22047,.vote 4 5),(757,.successor 1),(757,.successor 2),(20593,.both 4 5),(41186,.late 1 7)],0x10000001fb1454f910000001d22290dc10000001b5785cd510000001d4e620fa100000018f4a596910000001a13c5d5a1000000154e1aa87100000017b0e59ee100000012eb3d7ae10000000ee2cf3dc10000000cde8d7f010000000bc2d072d1000000095ff957a10000001c1ffb34d100000019ac7ccf710000001522cfdcd10000001178e4c5010000000dcf05d2010000000934ae8c010000000728792cd100000004c5a211a1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group55 : List Query := [
  ⟨⟨[0,0,1,1,3,5,47],⟨[0],[1]⟩⟩,[(14582,.vote 3 4),(22818,.vote 4 5),(749,.successor 2),(20368,.both 4 5),(41484,.late 1 7)],0x10000001ff0c4c6010000001dbedc2c010000001bd9eacc810000001d7f11de0100000019683edd810000001a4b3ef20100000015bdc7ec0100000017d9930301000000134c22f6010000000f242eb7010000000d102383010000000bf7870c010000000985f00801000000202a7a830100000019f5bb35010000001871d8958100000011b313b6810000000de899ac010000000945bbc80100000004e320ca01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,5,55],⟨[0],[1]⟩⟩,[(11373,.vote 3 4),(30219,.vote 4 5),(59,.successor 1),(1616,.both 3 4),(17813,.gap 3 5),(38918,.late 1 7)],0x10000001a9a2369010000001a6d1b89c100000018725c3701000000185c026b01000000162ccda40100000011dd0f61010000000fb53cd1010000000f9eee63010000000d6fae3e01000000148314810100000011db504f010000000b6ce8db0100000009111738010000001d988ab00100000018a356c00100000010e0320a010000000cb34f96010000001055cc550100000008b2e7e401000000045e886001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,5,63],⟨[0],[1]⟩⟩,[(7126,.height 0),(11353,.vote 3 4),(54995,.vote 4 5),(26526,.late 1 7)],0x100000018fc21ab01000000199e8cff4100000016a79f5e81000000160537710100000013b0b5248100000014c067960100000011c97d5c0100000011c97d5c010000000ed29322010000000ed29322010000000bdba8e8010000000bdba8e80100000008e4beae01000000101762fd010000000dc2e0b0810000000bdba8e80100000008e4beae0100000008e4beae0100000005edd47401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,1],⟨[0],[]⟩⟩,[(7433,.height 6),(22653,.vote 2 3),(21915,.vote 3 4),(16736,.vote 4 5),(22413,.vote 5 6),(1698,.both 3 4),(3163,.both 4 5),(3988,.nested 5 6)],0x100000008258323e1000000085650975100000007abf8d381000000063c00a4a100000005ae04af2100000004dbe1548100000004257f831100000004527e256100000003a2c310e100000003dff4e561000000030222d961000000028fd895f100000001ffcea9e1000000027d765e610000000178bed7610000000178c85a9100000000c51fde0100000003e953dee100000003d2597d8100000002c4f13da1000000029985372100000001c761dc8100000001738ffa1100000001a08e9c6100000001536376e100000001a7c9f5110000000115532e6100000000a308eaf100000000758eede10000000138d86d810000000068459b2100000000684d3741000000000000000,0x17008840000024842000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,2],⟨[0],[1]⟩⟩,[(23221,.vote 2 3),(23090,.vote 3 4),(15680,.vote 4 5),(12018,.vote 5 6),(207,.successor 2),(3024,.both 3 4),(5634,.both 4 5),(6939,.nested 5 6),(10186,.late 1 7)],0x100000009792527410000000ac2e39b610000000a28e4d1810000000719bc1f410000000741ceafc100000005a37c314100000005147e932100000004d2038b41000000045ab71ac100000005146deb6100000003a0e9243100000002e7292361000000022d6037c100000003a0d4942100000001d071071100000001d06f370100000000b9cb7a0100000006c5047c610000000687eb6f81000000045aa0c7c1000000028a366821000000022d54acc100000002e70e2f6100000001d06c73310000000116ac726100000000b9c943c1000000022d44fc8100000000b9c2254100000000b9c0b201000000000000000,0x222100000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,3],⟨[0],[1]⟩⟩,[(20494,.vote 2 3),(22233,.vote 3 4),(15557,.vote 4 5),(10821,.vote 5 6),(246,.successor 2),(3595,.both 3 4),(6698,.both 4 5),(8249,.nested 5 6),(12108,.late 1 7)],0x10000000b42a7e5710000000c54ac49a10000000c139ecae10000000870a2819100000008a04e996100000006b3b8e4310000000609c5760100000005bac425b1000000052cf9f7a10000000609c3520100000004501ffc01000000037348fe610000000296790fc100000004502978210000000228129b2100000002280d0ed100000000dcd0520100000007c38d30e1000000052d0d51610000000304ec570100000002968901a100000003735182110000000228172f01000000014b40316100000000dcd86bc10000000296840e2100000000dcd82a2100000000dcd3b9e1000000000000000,0x2080000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,5],⟨[0],[1]⟩⟩,[(3451,.vote 1 2),(26516,.vote 2 3),(24908,.vote 3 4),(17297,.vote 4 5),(16374,.vote 5 6),(1016,.both 3 4),(1892,.both 4 5),(2275,.nested 5 6),(6272,.late 1 7)],0x100000007c93e9d8100000006cb622141000000068099b981000000059193b341000000050935e901000000043a23f44100000003a9e153010000000405df83c1000000036951c181000000034b54a80100000002c31066010000000270e635810000000207d64d010000000207c9870100000001616bb901000000016187340100000000e4b5ce01000000018c61944100000001765eb10100000000e56332c100000000bb305781000000009c083d01000000003e6ab10100000000bb1e9e01000000003e5af581000000003e68b301000000000000000,0x2371a38da3c3b268250110405314c11244200000408000049200200000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated55 : group55.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,3,5,9,45,0,0,0,0,0] [0,0,1,1,3,7,5,11,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.join (Vetted.all validated5) (Vetted.all validated6))) (Vetted.join (Vetted.all validated7) (Vetted.join (Vetted.all validated8) (Vetted.all validated9)))) (Vetted.join (Vetted.join (Vetted.all validated10) (Vetted.join (Vetted.all validated11) (Vetted.all validated12))) (Vetted.join (Vetted.join (Vetted.all validated13) (Vetted.all validated14)) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19))) (Vetted.join (Vetted.all validated20) (Vetted.join (Vetted.all validated21) (Vetted.all validated22)))) (Vetted.join (Vetted.join (Vetted.all validated23) (Vetted.join (Vetted.all validated24) (Vetted.all validated25))) (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.all validated27)) (Vetted.join (Vetted.all validated28) (Vetted.all validated29)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated30) (Vetted.join (Vetted.all validated31) (Vetted.all validated32))) (Vetted.join (Vetted.all validated33) (Vetted.join (Vetted.all validated34) (Vetted.all validated35)))) (Vetted.join (Vetted.join (Vetted.all validated36) (Vetted.join (Vetted.all validated37) (Vetted.all validated38))) (Vetted.join (Vetted.join (Vetted.all validated39) (Vetted.all validated40)) (Vetted.join (Vetted.all validated41) (Vetted.all validated42))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45))) (Vetted.join (Vetted.all validated46) (Vetted.join (Vetted.all validated47) (Vetted.all validated48)))) (Vetted.join (Vetted.join (Vetted.all validated49) (Vetted.join (Vetted.all validated50) (Vetted.all validated51))) (Vetted.join (Vetted.join (Vetted.all validated52) (Vetted.all validated53)) (Vetted.join (Vetted.all validated54) (Vetted.all validated55)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H2_R1.H1 := by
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
