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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,3,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,7,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,1,3,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,23],true⟩ [⟨[],[0]⟩],.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,3,7,15,23,39,0,0,0,0] [0,0,1,1,3,23,0,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15],⟨[],[0]⟩⟩,[(9181,.height 7),(34804,.vote 3 4),(21566,.vote 4 5),(18314,.vote 5 6),(9332,.vote 6 7),(2376,.both 5 6),(4427,.both 6 7)],0x10000000b293c4b810000000a2290a4810000000a6ac6e5c100000009691a514100000008153956810000000751c4de41000000069b5872c10000000599abde410000000607e20881000000051dd2e66100000003f7bb616100000003435854d10000000382566b4100000002d7428ea1000000030e3846710000000221bdd91100000001a15931f10000000122a50be100000001b5e3c2c10000000091f876e10000000091f2d501000000000000000,0x1100012001000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,19],⟨[],[0]⟩⟩,[(8252,.height 6),(21641,.height 7),(16464,.vote 3 4),(32844,.vote 4 5),(11452,.both 4 5),(5305,.successor 5),(4042,.slope 6 7)],0x10000001967b8ba2100000016288ecfe1000000172d4e2d41000000149e0032c100000010a68908810000000f1d0420a10000000b7b1ef4c10000000a1b60f98100000009c7e1610100000008682365c10000000fe5c6c8810000000b3c7a2b41000000075bed280100000005bd907f01000000099e176681000000041f2fc38100000006dea6a2e100000002bf77e4010000000afdd561c100000006dea6a2e1000000041f33d60100000002bf77e40100000002bf73d181000000000000000,0xc0810000,5⟩,
  ⟨⟨[0,0,1,1,3,7,23],⟨[],[0]⟩⟩,[(7241,.height 6),(19286,.height 7),(21049,.vote 3 4),(33885,.vote 4 5),(10162,.both 4 5),(4708,.successor 5),(3669,.slope 6 7)],0x1000000179bd8a1f100000014b4e20e6100000015497797610000001303f57ba10000000ec2afebc10000000d6964bfb10000000ae3f1cc4100000009e8cf62c100000008aa0fcc810000000771ebe4210000000ed312e1c100000009f2a1a76100000007826f8e010000000512306d010000000888dc86c100000003a860fe41000000061889cf11000000027037ce0100000006189c1e9100000002704674010000000270367141000000000000000,0x31100000,5⟩,
  ⟨⟨[0,0,1,1,3,7,27],⟨[],[0]⟩⟩,[(5739,.height 6),(17653,.height 7),(36496,.vote 3 4),(34155,.vote 4 5),(5957,.slope 6 7)],0x1000000139b60f00100000010fe20d00100000010fe20d0010000000e60e0b0010000000df15600010000000b1c5088010000000b0cb8d501000000086f78b50100000009be18c5010000000720d8a5010000000bc3a090010000000720d8a50100000005d23895010000000483988501000000068920500100000003ebe0300100000003ebe03001000000029d40200100000003ebe03001000000029d402001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,31],⟨[],[0]⟩⟩,[(5016,.height 6),(15105,.height 7),(39435,.vote 3 4),(35399,.vote 4 5),(5045,.slope 6 7)],0x100000010dd6d3b010000000e9dc2a0010000000e9dc2a0010000000c5e1805010000000bfe2c5b01000000098e8841810000000aac558a01000000086caaef01000000086caaef01000000062d0054010000000a1e74bd01000000062d005401000000062d00540100000003ed55b901000000059f183401000000035f74ec01000000035f74ec01000000023fa34801000000023fb1ee01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,39],⟨[],[0]⟩⟩,[(818,.height 4),(48858,.height 7),(18512,.vote 5 6),(16228,.gap 4 6),(15584,.wait 5 6 5)],0x100000024f12bd2610000001f1d53d2010000001fcdd519010000001a6a6999010000001d35a330010000001882b8f701000000164762be0100000012cba7e001000000145fb21c0100000010e3f73e0100000012cbab1c0100000010e3fa7a010000000b2ce89401000000094537f2010000001bcfa2fc010000001269ce3d010000001269d248010000000aebad5c0100000009866f1f0100000003cf5e080100000003cf614401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,47],⟨[],[0]⟩⟩,[(50384,.height 7),(3267,.vote 4 5),(20703,.vote 5 6),(909,.successor 3),(24737,.both 5 6)],0x10000002a5d44651100000024e2c7879100000024aec419910000001f5b4b0c6100000021bca1e3110000001c6ff76b910000001fef5aaaa10000001a67de2f710000001c8f90564100000017701bf4e10000001263d6bbc10000000fddb124810000000e88d289d10000000b910dd3a10000001dea35c571000000157f1e450100000010e47e50010000000b42fee00100000005ef7fbda1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,7,55],⟨[],[0]⟩⟩,[(56374,.height 7),(14931,.vote 4 5),(1017,.successor 2),(27678,.both 4 5)],0x10000002ccd575c41000000269d9305a1000000299d7ee8e100000023e21feea100000022698d5a510000001f177c287100000019553abee10000001699c2c721000000152135139100000011cf1f00f1000000298c6a5ad1000000211019132100000019337e080100000012e69e86010000001aadd57c410000000d2b46dec1000000180d5fd5f10000000c99bf040100000006a42740c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,7,63],⟨[],[0]⟩⟩,[(35166,.height 7),(64834,.vote 4 5)],0x1000000235ef74a010000001f70dbd0010000001f70dbd0010000001b82c056010000001b82c056010000001794a4dc010000001794a4dc0100000013a689620100000013a68962010000000fb86de80100000013a68962010000000fb86de8010000000fb86de8010000000bca526e0100000013a68962010000000bca526e010000000bca526e0100000007dc36f401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,9],⟨[],[0]⟩⟩,[(14959,.height 5),(26518,.height 6),(35462,.vote 3 4),(13825,.nested 3 4),(6913,.successor 4),(2323,.slope 5 6)],0x10000001daabc51c10000001a657b294100000018b8f37ca1000000153ef385610000001015ba2f010000000c7193d00100000013f280196100000010bbc274c10000000c02bdca0100000009020e57810000000d852a598100000005cb62180100000009a828026100000003dce24c010000000ce0372d4100000009a828026100000005cb53720100000003dce24c0100000003dcd74f81000000000000000,0x30200,5⟩,
  ⟨⟨[0,0,1,1,3,11],⟨[],[0]⟩⟩,[(14467,.height 5),(27123,.height 6),(34753,.vote 3 4),(13863,.nested 3 4),(6932,.successor 4),(2862,.slope 5 6)],0x10000001dbf6ded410000001a77e6bcc100000018ca3228e1000000154dc74c2100000010673ce2010000000c60d7250100000015f4c319a100000010a15a33c10000000cc1ccec0100000008e23a26010000000d8e9b578100000005cf6acf0100000009aeea5b2100000003df92c60100000009aeea5b2100000003df92c60100000003df8f1c81000000000000000,0x30200,5⟩,
  ⟨⟨[0,0,1,1,3,13],⟨[],[0]⟩⟩,[(7456,.height 5),(18073,.height 6),(5312,.vote 2 3),(63850,.vote 3 4),(5309,.slope 5 6)],0x10000001254992d010000000fb11395010000000efa8014810000000c201c198100000009df578301000000087221dc010000000ba7464301000000087221dc010000000704f388010000000597bde1010000000721e7a40100000004478afc0100000004478afc0100000002da5ca8010000000447a0f50100000002da6b4e01000000000000000,0x30100000000,5⟩,
  ⟨⟨[0,0,1,1,3,15],⟨[],[0]⟩⟩,[(7608,.height 5),(19230,.height 6),(67351,.vote 3 4),(5811,.slope 5 6)],0x100000012e56683010000000fff2760010000000fbf2ac2810000000cbf5360810000000bbfefbd0100000008c0185b010000000bbfefbd0100000008c0185b0100000008c0185b0100000005c040f901000000077f9a7501000000047fc31301000000047fc3130100000002ffd7620100000002ffd76201000000000000000,0x8040000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,3,19],⟨[],[0]⟩⟩,[(43460,.height 6),(14356,.vote 3 5),(1024,.successor 2),(13295,.nested 3 4),(27865,.both 4 5)],0x10000001da888dba1000000194986c0310000001b57e15e91000000176e0fd47100000011dba9f0f100000010003273e100000011dbb3cad100000010003c4dc10000000a6dd2b05100000008925a10a100000019b6f106b100000010c91e744100000010c92ac4a100000009b6cd18010000000949487ce100000003b6e4dea100000003b6eeb881000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,23],⟨[],[0]⟩⟩,[(38555,.height 6),(14579,.vote 3 4),(27240,.vote 4 5),(696,.successor 2),(18930,.both 4 5)],0x10000001e49b659110000001a0e8a06b10000001bb49e19f100000017c913ae310000001434c9dfe100000011ef5840c10000000e127d5a810000000c2406b1910000000b1f36e0a100000008d9ceb441000000183de287e100000010732a42110000000ced33c301000000089e228201000000048acc1941000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,3,7,15,23,39,0,0,0,0] [0,0,1,1,3,23,0,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,3,7,15,23,39,0,0,0,0] [0,0,1,1,3,23,0,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,3,7,15,23,39,0,0,0,0] [0,0,1,1,3,23,0,0,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,3,7,15,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,151],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,183],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,23,255],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,15,27,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,155],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,27,255],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,15,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,31,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,7,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,19,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,83],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,19,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,27,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,27,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,7,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,7,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,41],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,9,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,11,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,19],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,3,13,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,23,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,13,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,13,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,19],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,3,15,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,23,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,15,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,15,63],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,23],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,3,7,15,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,15,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,3,7,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,7,63],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,3,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,23],true⟩ [⟨[0],[1]⟩],.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,3,7,15,23,39,0,0,0,0] [0,0,1,1,3,23,0,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,23,39],⟨[0,1],[]⟩⟩,[(1017,.height 6),(1017,.height 7),(1702,.height 8),(22702,.vote 2 3),(23417,.vote 3 4),(23194,.vote 4 5),(13410,.vote 5 6),(9201,.vote 6 7),(4342,.vote 7 8)],0x10000000594bcd6010000000529d98e0100000004bef64601000000045412fe01000000045412fe0100000003e92fb60100000003e92fb601000000037e4c6e01000000037e4c6e010000000313692601000000031369260100000002a885de01000000028b6d2301000000022089db01000000023da2960100000001d2bf4e01000000017b751d01000000012daa9001000000014ac34b0100000000fcf8be010000000140a9d8010000000123911d0100000000f2df4b0100000000c27a60810000000092157601000000006163a4010000000105de930100000000cbad1d0100000000e8c5d80100000000ae94620100000000574a3101000000003a31760100000000574a3101000000003a317601000000000000000,0x25830000d30220000000010004003000000000000000280040000000000029c8240035208900316004404601a370034c82280002200010480000000002570010008000040000000000004000000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,23,47],⟨[0,1],[]⟩⟩,[(403,.height 6),(403,.height 7),(1597,.height 8),(8112,.vote 1 2),(24147,.vote 2 3),(22663,.vote 3 4),(17221,.vote 4 5),(11452,.vote 5 6),(8351,.vote 6 7),(5650,.vote 7 8)],0x100000003c2138101000000037d5368010000000338934f0100000002f3d3360100000002f3d3360100000002af131d0100000002af131d01000000026a530401000000026a530401000000022592eb01000000022592eb0100000001e0d2d20100000001d54b290100000001908b1001000000019c12b901000000015752a0010000000134bba50100000000fb83350100000001070ade0100000000cdd26e0100000000fbf1120100000000c2b8a20100000000c2b8a20100000000898032010000000089125501000000005b618e010000000050b59f0100000000452df601000000002296fb0100000000170f520100000000170f5201000000000000000,0x88309000000480000000000000000000000000000000000960c0000032000022840920420008a0000000000000000000208b0600000c980040008a102481040045830024c082000000000000829000000000000000000011600000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,23,55],⟨[0,1],[]⟩⟩,[(401,.height 6),(401,.height 7),(1747,.height 8),(9225,.vote 1 2),(23979,.vote 2 3),(25151,.vote 3 4),(15224,.vote 4 5),(11162,.vote 5 6),(7823,.vote 6 7),(4886,.vote 7 8)],0x10000000401136f0100000003b8260001000000036f38910100000003264b220100000003264b220100000002dd5db30100000002dd5db30100000002947044010000000294704401000000024b82d501000000024b82d501000000020295660100000001f71c630100000001ae2ef40100000001b9a7f7010000000170ba8801000000014e4f7f010000000110db1301000000011c54160100000000dedfaa0100000000dac84d0100000000cf4f4a01000000009d53e1010000000091dade010000000095f23b010000000063f6d201000000005bc818010000000044d612010000000016f2060100000000226b09010000000016f20601000000000000000,0x301864008808000000240c0100000005011100000000000000348121a6000000640984848124120080000312000000000000000464090900100064098484c900512000046409802648028900001120000200000000000000040000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,63],⟨[0,1],[2]⟩⟩,[(13986,.vote 2 3),(22634,.vote 3 4),(16372,.vote 4 5),(15280,.vote 5 6),(12260,.vote 6 7),(8238,.vote 7 8),(1621,.both 6 7),(3020,.both 7 8),(6589,.late 2 9)],0x10000000a773e70c100000009babb29c100000008303f0cf10000000841b49bc100000007c6ffa5710000000771350ac1000000071c8098d100000006c8ae0dc100000006b14921b100000005fe883e8100000005f82e7cc10000000548d63ba100000004cc628e21000000041347e9310000000471fce8e100000003b579a1e100000002ecd8b6910000000268786261000000029370171100000002156984a100000002c0fbdef100000002319c201100000002165804b1000000018b9db6810000000138ae2ac100000000d8ebc981000000012ab64561000000006391f1a10000000063926221000000000000000,0xa0000000000000001000000000000000000000004002484000000521000000000800012408000000000000000010000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,23,63],⟨[0,1,2],[3]⟩⟩,[(15238,.vote 2 3),(24502,.vote 3 4),(15047,.vote 4 5),(14061,.vote 5 6),(11545,.vote 6 7),(8760,.vote 7 8),(1475,.both 6 7),(2749,.both 7 8),(6623,.late 3 9)],0x100000009d5b0160100000008497df651000000085ab77c0100000007dfcf3a01000000078b0b2ab100000007345340f100000006dfbee20100000006ca74d4410000000615da6f4100000006101290b1000000055e92352100000004ed4fbc210000000432ed789100000004891e054100000003cba1b8410000000315071491000000028a9fe89100000002b1c0cbb1000000022d217e4100000002c92e6d910000000234cc3cc10000000224f338810000000194cbe181000000015249f09100000000e93bc921000000010fee5ce1000000005aa9ec01000000005a9a84e1000000000000000,0x500000000000000000000000000000000000400092100000049080000000080001010000000000000002000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,63],⟨[0,1,2,3],[5]⟩⟩,[(43703,.vote 2 3),(33253,.vote 3 4),(530,.vote 5 6),(4161,.vote 7 8),(217,.successor 5),(3164,.both 6 7),(5895,.both 7 8),(9076,.late 5 9)],0x10000000790dc3a61000000069681a6e10000000669cf21a1000000058b287ba1000000062838017100000005316a073100000005e438f541000000054e55610100000004b2ebc5f1000000045aad1ea100000005c9ac62410000000485add1b100000004a2992b8100000003cbe2e5610000000344bcf92100000002a86f919100000002caa558810000000247281ba1000000034b79a2510000000297210681000000028234f12100000001e5eedc910000000123a1d4b100000000c264e16100000001e5e6b1f100000000c25e58e100000000c25a3581000000000000000,0x2000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,63],⟨[0,1,2,3,5],[]⟩⟩,[(1035,.height 6),(1035,.height 7),(1747,.height 8),(29079,.vote 2 3),(29010,.vote 3 4),(15076,.vote 4 5),(10878,.vote 5 6),(7856,.vote 6 7),(4285,.vote 7 8)],0x1000000046ccb1e01000000046ccb1e0100000003ff96930100000003ff9693010000000392620801000000039262080100000003252d7d0100000003252d7d0100000002b7f8f201000000029a5c6101000000022d27d601000000024ac4670100000001dd8fdc010000000184ba29010000000135222f010000000152bec001000000010326c6010000000179990a01000000012a011001000000011693eb0100000000c6fbf1010000000095f23b010000000063f6d20100000000b1ab6601000000003b392201000000003b392201000000000000000,0x240121460002000002400000648108c0004820000048000000002,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,79],⟨[0,1],[]⟩⟩,[(1766,.height 7),(2977,.height 8),(29335,.vote 2 3),(28094,.vote 3 4),(17918,.vote 4 5),(14389,.vote 5 6),(2698,.vote 6 7),(433,.successor 3),(1645,.both 5 6),(745,.successor 6)],0x100000006d238e2c10000000656e980c10000000586e5d181000000052ebd30c100000004a19197410000000426423541000000045eb9818100000003ffa5c5a100000003c63829210000000335978eb1000000032fa3714100000002d08fb561000000023906b59100000001d4003721000000020680239100000001a179a52100000002a7f9156100000001eeb85bb10000000178d5ba01000000011df5910100000001a162feb1000000016ee1b76100000000d758b79100000000a4d8cb21000000011df3df61000000007fb750010000000194312cd100000000fc9f2861000000009793b60100000000650d240100000000650bc921000000000000000,0x60269502040000000000000000000000000006026aa6008001865000386b400000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,23,95],⟨[0,1],[]⟩⟩,[(1551,.height 7),(2567,.height 8),(26243,.vote 2 3),(29974,.vote 3 4),(20482,.vote 4 5),(15168,.vote 5 6),(1851,.vote 6 7),(398,.both 3 4),(1444,.both 5 6),(322,.successor 6)],0x100000005bbb3b08100000005478f114100000004ab2350a1000000045893c7c100000004273d5d8100000003bd22e4b100000003bdd489e1000000036385cbc100000003460f99e100000002c70e85c100000002e7985f010000000281105581000000024d0e4c8100000001b0b35b0100000001cf8fae010000000176dbe08100000002711d204100000001cadcc3c100000001670400c1000000010f82d6010000000176b85341000000014a714a8100000000c55080010000000098fc8f81000000010f72faa1000000008075be0100000000ddcf75a10000000058bfba010000000058b30a81000000000000000,0x180cd23010000000c200000000000000000000000000604d2301000386400070d6c2000010000100000000000000000000000000001000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,111],⟨[0,1],[]⟩⟩,[(1841,.height 7),(1841,.height 8),(25354,.vote 2 3),(27210,.vote 3 4),(22416,.vote 4 5),(16990,.vote 5 6),(4347,.vote 6 7)],0x10000000559750e0100000004f01d48010000000486c58201000000041d6dbc01000000041d6dbc0100000003b415f60100000003b415f601000000034abe3001000000034abe300100000002e1666a0100000002e1666a0100000002780ea401000000024362c10100000001da0afb01000000020eb6de0100000001a55f180100000001da0afb01000000015f249401000000015f24940100000001075b6f01000000013c07520100000001075b6f0100000000d2af8c01000000009e03a901000000009e03a901000000006957c601000000009e03a901000000006957c601000000000000000,0x40500000000000000000000000000000000000000010100400c1000303140400020000400000000000000000000000000004000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,127],⟨[0,1],[]⟩⟩,[(44,.height 7),(3052,.height 8),(2024,.vote 1 2),(29049,.vote 2 3),(26791,.vote 3 4),(21628,.vote 4 5),(16935,.vote 5 6),(477,.vote 7 8)],0x1000000045262dd0100000003f9cf150100000003a13b4d010000000348a785010000000348a7850100000002f013bd0100000002f013bd0100000002977ff50100000002977ff501000000023eec2d01000000023eec2d0100000001e6586501000000023eec2d01000000018dc49d01000000018dc49d01000000013530d50100000001e6586501000000013530d501000000013530d50100000000dc9d0d01000000020be9180100000001b4979401000000015d4610010000000105f48c010000000105f48c0100000000aea308010000000002848801000000000000000,0xa0200000000000000000000000000000000000000202004000000000100000000000000000800000000000000000100000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,151],⟨[0,1],[]⟩⟩,[(12162,.height 8),(46150,.vote 2 3),(398,.vote 5 6),(15051,.vote 6 7),(567,.successor 3),(3661,.successor 4),(5208,.both 5 6),(10232,.both 6 7),(6571,.successor 7)],0x10000000cac5cbd010000000bc95e63010000000a0a582701000000093581fe0100000009c85a75410000000919bb16c100000008483f28c10000000790ac3f4100000009869758810000000895b2cf8100000006d6e4a34100000006f0d55c41000000063fa6ed8100000004ffc1aa81000000059fd00a81000000045fe3130100000004ffb24181000000042a735e01000000027fde888100000001dff0880100000006df910c4100000005b0c5b881000000042a6e4001000000031fdbea81000000031fc8a741000000013feb6a010000000435cca1810000000330ec97c100000001dfe74601000000013ff7b801000000013fe84f01000000000000000,0x2980053000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,159],⟨[0,1],[]⟩⟩,[(13026,.height 8),(42952,.vote 2 3),(1813,.vote 5 6),(15088,.vote 6 7),(3826,.successor 4),(5739,.both 5 6),(10691,.both 6 7),(6866,.successor 7)],0x10000000d571f8ec10000000c4fe8bec10000000aed55784100000009fc50d4c10000000b14dfa7610000000a4464126100000009697726610000000890de93b100000009e9c2a4f1000000094c0492f100000007de4111b100000007e093de71000000069d6c10d1000000058206c93100000005ed215b9100000004d1bda081000000058218885100000004970caa8100000002c1092c710000000210c31ce1000000080375e471000000067ffe2971000000048c88a91100000003712ab471000000037140e35100000001607a600100000003bf07de4100000001607496c100000001608655e1000000000000000,0x1a6014c000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,23,183],⟨[0,1],[]⟩⟩,[(12366,.height 8),(52657,.vote 2 3),(1621,.vote 5 6),(18354,.vote 6 7),(271,.successor 3),(2636,.successor 4),(7365,.both 6 7),(4730,.successor 7)],0x10000000e66f975d10000000d5859acd10000000adf176ad100000009ee6c16d10000000ab85319d100000009cf68a2d10000000938935ad10000000839705ee10000000b501a4f610000000913d7496100000007c7331f41000000075ee07e610000000888cf702100000006d3d3b83100000007ae3cad6100000005f945e26100000004446af5c10000000369e4ef210000000369effc11000000028f6c0021000000077c8b19f100000005dec5583100000005b06cfec100000004444a5ba1000000028f67340100000001b4ef7801000000028f62471100000001b4e59e21000000000000000,0x48200000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,191],⟨[0,1],[]⟩⟩,[(12882,.height 8),(51973,.vote 2 3),(1999,.vote 5 6),(18130,.vote 6 7),(2687,.successor 4),(7508,.both 6 7),(4821,.successor 7)],0x10000000f134ca1410000000def9e38410000000b71ff04c10000000a74c0b2410000000b71ff04c10000000a74c0b24100000009db00584100000008c71bb7810000000bd5598721000000098dfcb521000000085a8d06a100000007e0603d2100000008e28faa810000000734eaafc100000007fbcd1881000000064e30a0810000000481174a01000000039a6cd521000000039a79994100000002b3d08f8100000007e9cd4941000000063a9b18c1000000062eb256e100000004810d5c2100000002b3e1950100000001cd410e0100000001cd300881000000000000000,0x4a100000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,223],⟨[0,1],[]⟩⟩,[(13637,.height 8),(36885,.vote 2 3),(1549,.vote 5 6),(40988,.vote 6 7),(246,.successor 3),(6695,.both 5 6)],0x10000000e3b5d9af10000000cbc3efdf10000000cbc3efdf10000000b3d20fba10000000d7051b6910000000bf13319910000000bf13319910000000a8e3cb9f10000000bb117ad610000000a31f9ab110000000ac74b5ec1000000096454ff210000000806947c410000000757af053100000006fb6d2bb1000000062dc74a610000000a0ceef02100000007ff7352110000000618a17c010000000492791d010000000725a8ed11000000065804412100000003ef1c6db10000000321768c6100000005d17456b1000000030c50be01000000019b3f8761000000000000000,0x900000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,23,255],⟨[0,1],[]⟩⟩,[(12653,.height 8),(21334,.vote 2 3),(22878,.vote 5 6),(43134,.vote 6 7)],0x10000000f8e0ebd010000000e240d66010000000e240d66010000000cba0c0f010000000e240d66010000000cba0c0f010000000cba0c0f010000000b500ab8010000000cba0c0f010000000b500ab8010000000b500ab80100000009e609610100000009e6096101000000087c080a01000000087c080a01000000071206b301000000071206b30100000005a8055c0100000005a8055c01000000043e040501000000087c080a01000000071206b30100000005a8055c01000000043e040501000000043e04050100000002d402ae01000000000000000,0x30004000000000000000000000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,2],⟨[0,1],[]⟩⟩,[(16717,.height 8),(26618,.vote 2 3),(5564,.vote 6 7),(21559,.vote 7 8),(3604,.nested 2 3),(340,.successor 4),(4963,.both 5 6),(9247,.both 6 7),(11388,.nested 7 8)],0x1000000117041b4a10000000f64080ba10000000d815bff410000000c492878010000000ff95fb8410000000e636c61410000000cab4899410000000b508152510000000dc4a281210000000ac22585210000000d1c1d3ec100000009dd7894c100000008e0c6ce31000000082a3af521000000077bbeabb100000006e3489081000000078afc9f9100000005f474a69100000004c39d97310000000392b4dc6100000007c6867e11000000055c05a53100000002fa47769100000002fa3b7a910000000130ed86010000000a7f958241000000090bd29c4100000006da9920b100000009073f8641000000068ccb3a51000000081217c4a100000005f452c111000000086ec36f3100000005f451ab110000000451f5a7d1000000042b0fe7710000000392983831000000039298e00100000003f8340d9100000002fa22d79100000001c94bc8310000000130d9d06100000004dc35fe1100000002fa3122210000000130e53f410000000130dba8e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,3],⟨[0,1],[]⟩⟩,[(15927,.height 8),(27507,.vote 2 3),(5958,.vote 6 7),(22461,.vote 7 8),(3434,.nested 2 3),(324,.successor 4),(4729,.both 5 6),(8810,.both 6 7),(10850,.nested 7 8)],0x100000010188be9e10000000ec04ee9e10000000cddf38c810000000bb48274d10000000f38285f410000000db563ebc10000000c120585c10000000ac7a2e5010000000d3a2c2be10000000a5c252d510000000c92d46fe100000009824e9c21000000088bd65e1100000007da330e51000000073d51e81100000006ac194821000000072fc793f100000005ac7140d10000000489fa13a100000003677837410000000768785741000000051b2ceb4100000002d6351d9100000002d63da1410000000122821e01000000089e6278610000000687a96b31000000089a1a64c1000000063d9a6d0100000007b06bcb2100000005ac3cd5f10000000808cbf7e100000005ac4f6801000000041dad199100000003f8a4c081000000036754b45100000003675d236100000003c84139f100000002d62bf5d100000001b3b4c8a1000000012273fb4100000004a170062100000002d62d73e10000000122752ce100000001227bfca1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,5],⟨[0,1],[]⟩⟩,[(1865,.height 5),(1865,.height 6),(5709,.height 8),(50067,.vote 2 3),(2014,.vote 4 5),(8678,.vote 6 7),(27937,.vote 7 8),(1865,.wait 7 8 8)],0x10000000a462e1441000000093820c741000000088a2d24d100000007771e90f1000000087da9f3a1000000076d1c033100000007771e90f100000006640ffd1100000007fee78a01000000063bbb0d01000000064381b841000000053a75b2210000000578159a01000000049a62b12100000004cfbe5c2100000003f20b7341000000043df2d5510000000349b4356100000002defcdf610000000236a5a181000000036cc915c1000000029918baa100000001a4da1ab100000001a4da1ab100000000e5f725c10000000410f2bf51000000036de8df81000000037068858100000002d055848100000002a3de7601000000021594ae0100000001e0390301000000017581ad0100000001aadd58010000000140260201000000019d576e01000000010aca570100000000a0130101000000006ab75601000000010aca5701000000006ab75601000000006ab75601000000000000000,0x10000000000000c040000000020010008000000000c12000000000100000000003808000000000000000007048000000000000000040000200001000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,7],⟨[0,1],[]⟩⟩,[(1827,.height 5),(1827,.height 6),(5338,.height 8),(47083,.vote 2 3),(5374,.vote 4 5),(2670,.vote 5 6),(9214,.vote 6 7),(24840,.vote 7 8),(65,.successor 4),(1762,.both 7 8)],0x10000000a177901a1000000091811b4a100000008f5f0f20100000007f2e9d07100000008f416ad3100000007ee70172100000007f1e543b100000006f63280510000000782b5b2e10000000629e15da10000000662bbd381000000056354868100000005268c11a10000000453fd6e010000000480cb424100000003b5a94e4100000004035f89110000000317656e3100000002aee026c10000000210933fc1000000035c3787f1000000029111f791000000018bb73a91000000018bb73a9100000000d407e34100000004067f86e100000003a6c85a6100000002ccdf70e100000002732a81c100000001d66c84a1000000016de1d2a1000000019aafa6e1000000013991a48100000001a2272ba1000000010551b611000000009ccc6ea100000000688379410000000139a0160100000000688ab20100000000688ab201000000000000000,0x40000000008000000000000001000000000000000000000000006090000000000800000000018000000000000000000c1200000000000000000000000040000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,9],⟨[0,1],[]⟩⟩,[(5290,.height 5),(13320,.height 8),(48519,.vote 2 3),(6647,.vote 4 5),(5236,.vote 7 8),(7849,.nested 2 3),(181,.successor 4),(4928,.both 6 7),(8030,.nested 7 8)],0x10000000f1dd702410000000d46b8ee010000000af86f09c100000009c9bccdc10000001339f6cac10000001063654e610000000dd34f7a010000000b94faf8810000000b0faa4dc100000007af9096410000000d7622cb7100000008de4ce2810000000695951641000000077d27838100000005522c1e4100000005e98bf1c1000000083b4f068100000005e98822c100000004bad57281000000038c2113010000000952a0d331000000055226a00100000002f4c1650100000002f4bd9601000000012eb23c010000000de7d4bcc10000000ba89c5e610000000918868a0100000007718b26810000000952b2f9710000000552362e8100000003f110cf8100000002f4ce5bc100000004af38528100000002f4ca8cc100000001c617dc81000000012ebc9b01000000064022da8100000002f4c16501000000012eb54801000000012eb23c01000000000000000,0x24110000008000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,11],⟨[0,1],[]⟩⟩,[(4863,.height 5),(12245,.height 8),(49026,.vote 2 3),(7293,.vote 4 5),(7279,.vote 7 8),(7215,.nested 2 3),(166,.successor 4),(4530,.both 6 7),(7382,.nested 7 8)],0x10000000e076ab2a10000000c564ed7e10000000a48a17aa1000000093256cda10000001148a301a10000000f250769810000000c56ba27c10000000ab056b8e10000000a2b3bd8210000000710e292a10000000c5ffcd9c10000000827181e41000000060d948c8100000006e26afde100000004e44d38a1000000056f6a9361000000079be97121000000056f6b665100000004591f63210000000342df5e410000000891ebd25100000004e42e17e100000002b7a78e1100000002b7a861010000000116435a010000000acbfa018100000006e26afde10000000892111ec100000004e44e1041000000039fa0efe100000002b7c2326100000004591f632100000002b7c3055100000001a1770221000000011658aa4100000005beebe6f100000002b7a78e11000000011642b1410000000116435a01000000000000000,0x1091110020000c22408081000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,13],⟨[0,1],[]⟩⟩,[(3243,.height 5),(3243,.height 6),(3243,.height 7),(3243,.height 8),(62612,.vote 2 3),(7288,.vote 4 5),(6452,.vote 6 7),(10675,.vote 7 8)],0x10000000d4a0ada010000000bd6e916010000000aba604401000000094d6dff010000000aba604401000000094d6dff01000000093df7418100000007cad57d8100000009c923eb01000000077d83ca01000000079c71450100000006294f810100000006294f81010000000512f62e01000000056fbe9f010000000459654c010000000512f62e01000000039fd46a0100000002e6438801000000022cb2a6010000000459654c0100000003430bf90100000001cfea350100000001cfea350100000000b990e20100000005faeb488100000004e491f581000000039fd46a0100000002897b1701000000022cb2a60100000002e643880100000001cfea3501000000011659530100000000b990e20100000001cfea350100000000b990e20100000000b990e201000000000000000,0x440080008001000008000000080000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,15],⟨[0,1],[]⟩⟩,[(3069,.height 5),(3069,.height 6),(3069,.height 7),(3069,.height 8),(60510,.vote 2 3),(8180,.vote 4 5),(1197,.vote 5 6),(7393,.vote 6 7),(10444,.vote 7 8)],0x10000000cb5c16d010000000b568951010000000a8dc2e1010000000934654e010000000a8dc2e1010000000934654e010000000925c2f78100000007c68adb810000000942babd010000000738e0fd01000000076745358100000006080d198100000005d4ae770100000004cd4462010000000525126901000000041da8540100000004cd446201000000036e0c460100000002be703801000000020ed42a01000000045106f68100000003499ce18100000001b706230100000001b706230100000000af9c0e0100000005081aa38100000003a16ae8810000000266a23101000000020ed42a0100000002be70380100000001b706230100000001076a150100000000af9c0e0100000001ea64c58100000000af9c0e0100000000af9c0e01000000000000000,0x200000000000000000080840001000200000880000000000001800000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,19],⟨[0,1],[]⟩⟩,[(8675,.height 8),(40143,.vote 2 3),(28509,.vote 3 4),(522,.vote 4 5),(11488,.vote 7 8),(2090,.both 5 6),(3893,.both 6 7),(4680,.nested 7 8)],0x100000008fc72cd6100000008044134610000000783868ec100000006873f37b1000000076d155f010000000674e3c601000000067e7cb9b100000005974511010000000796d8f98100000005e36f7b6100000005a65b3b1100000004ef62892100000004ea79934100000003f86409510000000445731061000000037c584ba10000000407664621000000037c681ff100000002a8b2ce1100000002498b72210000000362a5ecf100000002d7f620f100000001be289f7100000001be3873d100000000e498820100000003922ab08100000002c359b46100000002cbe3c52100000002419903210000000197a98a610000000140db06a10000000140eadaf100000000805a6e21000000019f4b0cf10000000140e3ce41000000008054ca610000000080617441000000000000000,0x40408a0810000000000000106044288002000c006000002800000000020000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,23],⟨[0,1],[]⟩⟩,[(852,.height 5),(852,.height 6),(852,.height 7),(4843,.height 8),(41436,.vote 2 3),(28230,.vote 3 4),(1386,.vote 5 6),(2951,.vote 6 7),(18598,.vote 7 8)],0x1000000087e9b380100000007aaeb53010000000732b17e010000000653d34b010000000710394601000000063c8961010000000641c5b601000000056e15d10100000006e3b12081000000058139b8010000000568d97c0100000004ad89d301000000052fdba40100000004364a7b010000000468a1718100000003ad51c88100000003a88e4d0100000002ed3ea40100000002fdeca901000000025afd3c0100000002c43063010000000208e0ba0100000001769f520100000001769f520100000001151e62010000000155434801000000012482d00100000000c301e00100000000924168010000000079e12c010000000030c0780100000000924168010000000030c078010000000030c07801000000000000000,0x10018113020200000050404080014004000e1301820e240821e000fd10000078210001001000d8360302000f000fd0000d000000682002002000000001800000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,27],⟨[0,1],[]⟩⟩,[(2562,.height 5),(8421,.height 8),(58571,.vote 2 3),(4679,.vote 4 5),(6878,.vote 6 7),(12685,.vote 7 8),(2386,.both 6 7),(3818,.nested 7 8)],0x10000000c2a0d26010000000aefd3410100000009f09d734100000008b6638e4100000009f09d734100000008b6638e4100000008b6638e4100000007812e1de100000009482a39010000000766c7a2a100000007cc50c1b10000000676c7e53100000006057f5ac1000000051996906100000005997c8a0100000004cde72bc10000000502b16aa10000000400f3c651000000032db3292100000002a15cec41000000041982baf10000000342d234e100000002006f8d1100000002007b1181000000010762c20100000003aec5b9b100000002dcee3e3100000001b7bee5c1000000016e7ce151000000009297684100000001f6ff80f1000000016e73b99100000000929015410000000092994c01000000000000000,0xa403020000000000000012001200080061000089000040020008000c0000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,31],⟨[0,1],[]⟩⟩,[(1490,.height 5),(1490,.height 6),(1490,.height 7),(3510,.height 8),(11976,.vote 1 2),(56191,.vote 2 3),(4746,.vote 4 5),(7584,.vote 6 7),(11521,.vote 7 8)],0x100000008d0958c0100000007ec4648010000000723e85601000000063f99120100000007fa7bfa01000000063f991201000000063f991201000000055b49ce0100000006c0ea8a01000000053f587c01000000054d8e2e0100000004693eea0100000004a309d60100000003e95ba8010000000413fcbe01000000035a4e90010000000392ab460100000002cb4178010000000275ff4c0100000001e6f2340100000002e6b8b801000000022d0a8a010000000165a0bc010000000165a0bc0100000000c8d8040100000001aa4adc0100000000ffc6840100000000d5256e010000000055422c0100000000d5256e010000000055422c010000000055422c01000000000000000,0x100101200060000000902084800001800044800000480100000d410424000800044800010020003120000400800100030000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,39],⟨[0,1],[]⟩⟩,[(678,.height 6),(678,.height 7),(1993,.height 8),(8657,.vote 1 2),(29887,.vote 2 3),(18591,.vote 3 4),(16738,.vote 4 5),(9611,.vote 5 6),(6989,.vote 6 7),(6177,.vote 7 8)],0x10000000528d9350100000004c90866010000000469379701000000040966c801000000040966c80100000003a995f90100000003a995f9010000000349c52a010000000349c52a0100000002e9f45b0100000002e9f45b01000000028a238c010000000276bdba010000000216eceb01000000022a52bd0100000001ca81ee0100000001905078010000000143e57b0100000001574b4d01000000010ae050010000000158779801000000010c0c9b0100000000bf0b788100000000ab0f810100000000720a560100000000ae9462010000000087c8be01000000009b2e9001000000007462ec01000000003a3176010000000026cba4010000000026cba401000000000000000,0x7ff0004000000000400000000000000025000000201000000000a0000000000000000000003000a00000200840000000000088a00004000000045800040080004000020000000044000000000180000000000000000000000000000000000000000000000000000000000000000,16⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,47],⟨[0,1],[]⟩⟩,[(1061,.height 6),(1061,.height 7),(4164,.height 8),(10077,.vote 1 2),(47295,.vote 2 3),(6346,.vote 4 5),(4585,.vote 5 6),(11999,.vote 6 7),(13411,.vote 7 8)],0x100000008310db401000000077d35aa01000000077d35aa0100000006c95da00100000007b7fe7e0100000006caee040100000006caee0401000000061715fa0100000006504e6a010000000561ad8c01000000059c76600100000004e89e560100000004ca43570100000004166b4d010000000434c64c010000000380ee42010000000325dd45010000000290603a0100000002aebb390100000002193e2e010000000292aa2a0100000001fd2d1f010000000167b01401000000016566240100000000ee44180100000000d47cf90100000000b621fa01000000005b10fd01000000003cb5fe01000000003cb5fe01000000000000000,0x1000000040000000150400004800004011800000000000000646080001200001000c000000004000010c0000000080000800000600000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,55],⟨[0,1],[2]⟩⟩,[(33297,.vote 1 2),(43035,.vote 2 3),(7208,.vote 6 7),(5681,.vote 7 8),(1803,.both 6 7),(3360,.both 7 8),(5615,.late 2 9)],0x100000005e253d4e10000000541ae57e1000000043525a9910000000400635de100000004eb5efd410000000400635de100000003aa1403410000000363887cd100000004ea5537c100000003a90a3dc100000003bec109a100000003170ac2a100000003ce00d4e1000000033125f3d10000000392eadcc100000002f9da97a1000000021aa84af100000001b873c4e100000001e845c1f1000000018d2205e1000000020c6a65e1000000019c1b53d1000000013d64b1d100000000c89d2101000000008f29ce01000000019dd88bc1000000014c5d2da1000000006ece69e1000000006ec059e1000000000000000,0x381009000000000000000020000000002000050000000040000024800000000000000060000000000000000000000000000000600009000000000000240004800000921000000000000c00000000000000000000000000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,55],⟨[0,1,2],[3]⟩⟩,[(32348,.vote 1 2),(43911,.vote 2 3),(31,.vote 4 5),(7269,.vote 6 7),(6049,.vote 7 8),(1730,.both 6 7),(3223,.both 7 8),(5441,.late 3 9)],0x1000000051c0ff2a10000000417d98e6100000003e4b9cca100000004c86d4b4100000003e4b9cca10000000391172541000000034cb2094100000004c6b87841000000038f62524100000003a43704e10000000301c4e83100000003b2d2c201000000031acafea10000000378976e6100000002e432faa1000000020e15440100000001ae53705100000001dc2e39610000000183336f6100000001fe6e258100000001911d712100000001346be94100000000c52663b1000000008c784f61000000018cf25891000000013eca0c81000000006a42d0a1000000006a446b41000000000000000,0x3c080280048200000000000008001200000440000000000030a000000009200000008c0000000000000000c0000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,55],⟨[0,1,2,3],[5]⟩⟩,[(54297,.vote 2 3),(11459,.vote 6 7),(9415,.vote 7 8),(5127,.nested 2 3),(3338,.both 6 7),(2035,.late 5 7),(8710,.late 5 8),(5618,.late 5 9)],0x10000000b81665bc100000009f697cd410000000d80198b710000000b8f2726a10000000b1bf65741000000094ed518610000000bc0532ee100000008ca3487810000000a70cdc521000000082976c4c10000000955dc574100000008ae19a26100000008297911810000000788bb4ec100000005987ed2210000000465169a4100000004f7c35c2100000003c45b244100000005d6344ba1000000042f93f1610000000323af95d100000001e2326201000000014176ec0100000003c458d78100000003c4568ac100000001416d4c4100000001417bf241000000000000000,0x2,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,55],⟨[0,1,2,3,5],[]⟩⟩,[(1253,.height 6),(1253,.height 7),(1583,.height 8),(35173,.vote 2 3),(28644,.vote 3 4),(15456,.vote 4 5),(9242,.vote 5 6),(4420,.vote 6 7),(2976,.vote 7 8)],0x100000004a4c14a0100000004a4c14a01000000042fc48f01000000042fc48f0100000003bac7d40100000003bac7d4010000000345cb19010000000345cb190100000002d0ce5e0100000002acf51f010000000237f86401000000025bd1a30100000001e6d4e801000000017b492b01000000012a25af01000000014dfeee0100000000fcdb7201000000018c406e01000000013b1cf20100000000cad8b6010000000087deb701000000005a947a01000000011ec9f80100000000d7177a010000000047b27e010000000047b27e01000000000000000,0x800002520400120400100000006,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,63],⟨[0,1],[2]⟩⟩,[(32659,.vote 1 2),(45074,.vote 2 3),(6940,.vote 6 7),(4516,.vote 7 8),(2654,.both 6 7),(5308,.late 2 8),(2849,.late 2 9)],0x1000000085042fec10000000766e357c100000005e0c8d96100000005942409c100000006e98111e100000005942409c10000000516c1c3e100000004b0591d2100000006d49b9f810000000501dc5181000000050d05c6410000000423a61f410000000542a156c1000000045ed66a2100000004b0599e8100000003d2236c4100000002d2705a61000000023a93e7c10000000280eda76100000001e91134c100000002b7454ac1000000021f68d82100000001978ec27100000000f488190100000000a305660100000001e9133a4100000000a30668c100000000a30668c1000000000000000,0x3800040012c8000080000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,63],⟨[0,1,2],[3]⟩⟩,[(31218,.vote 1 2),(46666,.vote 2 3),(6963,.vote 6 7),(4519,.vote 7 8),(2611,.both 6 7),(5221,.late 3 8),(2802,.late 3 9)],0x10000000747b197e100000005c7ffaad1000000057c9d2de100000006cc5e9e41000000057c9d2de100000005014a3441000000049c908d5100000006b7d614c100000004ecc1aac100000004f7bcd3a10000000412329ea1000000052c72b7e1000000044c661751000000049c9734c100000003c20828a100000002c680fa71000000023127e2e1000000027656847100000001e0fd6ce100000002abe4c8e10000000216845e510000000190e4f09100000000f07f620100000000a054ec0100000001e10964a100000000a05394e100000000a0623ae1000000000000000,0x3800010004b200008000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,63],⟨[0,1,2,3],[5]⟩⟩,[(45626,.vote 2 3),(10741,.vote 6 7),(7702,.vote 7 8),(12337,.nested 2 3),(4741,.both 6 7),(1428,.late 5 7),(10909,.late 5 8),(6517,.late 5 9)],0x10000000aecc29c410000000a1462142100000011d67ab3310000000f26e979610000000cd64fda210000000ac4dd41310000000c82e84c8100000008bd66cf410000000de3dea6a10000000977da35610000000959ee25210000000a0a6952310000000802f2e04100000008bd664661000000067a172b11000000051923ad2100000005bfa33c11000000045eafbe21000000088ca3836100000004db0f133100000003a44c27a1000000022f5bcd010000000174e7de01000000045eaeac610000000174e002210000000174eea821000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,63],⟨[0,1,2,3,5],[]⟩⟩,[(1214,.height 6),(1214,.height 7),(5721,.height 8),(63598,.vote 2 3),(3503,.vote 4 5),(501,.vote 5 6),(11714,.vote 6 7),(12535,.vote 7 8)],0x10000000724b56a01000000080dda79010000000724b56a010000000724b56a01000000063b905b010000000830961301000000065e4bf501000000065e4bf501000000057526e6010000000656074201000000056ce23301000000058f9dcd0100000004a678be01000000043e45f0010000000377dc7b01000000039a98150100000002d42ea001000000035f1d08010000000298b3930100000001d24a1e0100000001eb09910100000001475bb60100000000d0659c0100000000457734010000000045773401000000000000000,0x92200000000006,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,79],⟨[0,1],[]⟩⟩,[(4808,.height 7),(7339,.height 8),(68035,.vote 2 3),(10373,.vote 4 5),(3346,.vote 5 6),(4479,.both 5 6),(1620,.successor 6)],0x10000000c2fc2d1810000000ad43b88810000000ae58c2a8100000009832eeb0100000009dc04a0c100000008807d57c100000009b55d4351000000089b0592b1000000087781757100000006f01fd14100000006da26bcf10000000603639be10000000561d6f64100000004d3b37b81000000045b806c4100000003b7e2ba71000000071ca0da2100000005243b389100000003e33eb70100000002f0f32081000000046de77cc100000003dd1ea42100000001b6ce916100000002f0f6e87100000001473e6a01000000044c7e4ff100000002afcdfff1000000019cac880100000001131db001000000011320b661000000000000000,0x11068822006000002000004443100200000000800000080000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,95],⟨[0,1],[]⟩⟩,[(3633,.height 7),(7030,.height 8),(68836,.vote 2 3),(10476,.vote 4 5),(6584,.vote 5 6),(56,.vote 7 8),(3385,.both 5 6)],0x10000000ad1c94c6100000009a0b72761000000096addf091000000084219c01100000008d5d8274100000007a4c6024100000008376c6121000000071496bac100000007acf9a6110000000609f198c100000005f959949100000004fde76ad100000004f3835591000000042df70a910000000412a4f7c10000000349898d11000000069def1b6100000004cd81d9f1000000042e26bd8100000002fd14988100000004118f93410000000356aacfe100000001a7ef4ea100000002fabbf6c100000001924284010000000207c3094100000000cfe1c60100000000cfed74a1000000000000000,0xe0018008003800000080000000000000110310080030000000000000000000000000400000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,111],⟨[0,1],[]⟩⟩,[(22,.height 7),(8834,.height 8),(60360,.vote 2 3),(13037,.vote 4 5),(12151,.vote 5 6),(5598,.vote 7 8)],0x10000000ae0fefc0100000009e39fb40100000009e293260100000008e533de0100000009dec5d75100000008a32a598100000008e533de0100000007e7d49601000000083642b60100000006eb81dc0100000006eb16700100000005ee07b90100000005d7db740100000004da7c2c01000000053e24de010000000440c5960100000005ee584a010000000440c5960100000003dd1ce4010000000369abab0100000005ec74e40100000004efb6be0100000002f63a720100000002f63a720100000001f97c4c010000000001e366010000000001424401000000000000000,0x4000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,127],⟨[0,1],[]⟩⟩,[(88,.height 7),(8789,.height 8),(60323,.vote 2 3),(12985,.vote 4 5),(13574,.vote 5 6),(4240,.vote 7 8)],0x10000000ae14f8d0100000009e356760100000009df243e0100000008e12b270100000009dc79765100000008a04ded8100000008e12b270100000007e33210010000000812c15b0100000006e96b310100000006e7bd810100000005eb06ae01000000061bcf63610000000520d66d010000000518d61601000000041adcff0100000005ec48f201000000041adcff01000000042eddd8810000000330e4c18100000005e4bb5a0100000004e946cb0100000002f25dad0100000002f25dad0100000001f6e91e010000000005091001000000000000000,0xc0000000000000020000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,155],⟨[0,1],[]⟩⟩,[(669,.height 5),(22121,.height 8),(38429,.vote 2 3),(10966,.vote 6 7),(5857,.nested 2 3),(521,.successor 4),(7270,.both 5 6),(14168,.both 6 7)],0x100000013350edd8100000010e1d453410000000f21179dc10000000d5ad432a100000013c39005c100000010e529bc610000000f246d06e10000000ce3ac61210000000f5a4a2a410000000bf119dfa10000000ff2a06de10000000bf127d9210000000955870ce10000000919f3c74100000008276c65e100000008277405c10000000919eeae4100000008276eecc10000000550328e81000000045dbc5a0100000011b0df49610000000d193c91c1000000088c4d8f71000000088c47303100000004f1c6160100000007cb3175e100000004bc2588a100000001e4de5cc100000001e4d943c1000000000000000,0x24000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,159],⟨[0,1],[]⟩⟩,[(19799,.height 8),(41642,.vote 2 3),(8373,.vote 6 7),(1222,.nested 2 3),(2694,.successor 4),(7660,.both 5 6),(14270,.both 6 7),(4340,.successor 7)],0x100000012390d714100000010586a3ac10000000f5574f1810000000d8c41a521000000104b82ed710000000e72d204310000000d8143a3310000000bd61c10110000000cf8a861010000000aeaf1eec10000000d87ade9110000000aeaf1c491000000095d6a0981000000082913dea1000000073de59541000000073de362c1000000082924c9e10000000734806521000000047c1870610000000390db93c10000000e1e10a8c10000000ab254a8a1000000069dc967d1000000069dde8de1000000037492320100000004983a78b100000001d675544100000001d6863f81000000000000000,0x90010000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,27,191],⟨[0,1],[]⟩⟩,[(18496,.height 8),(52510,.vote 2 3),(4369,.vote 6 7),(3065,.nested 2 3),(3858,.successor 4),(10780,.both 6 7),(6923,.successor 7)],0x10000001300fac40100000011741b08c10000000e9d51db410000000d5d8eb9c1000000108a93f7210000000ee82a03410000000d302e83c10000000ba40dcc810000000dca4c01810000000a58dd05610000000d9cf1d6610000000a58da87e10000000c12704b810000000a58ef5e41000000090dc0a101000000090dbe238100000006779c3b01000000052c72c6e1000000052c7dccc100000003e15662810000000be3660f01000000089f512b4100000006777ba66100000003e1518d010000000296365e0100000002962c8d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,223],⟨[0,1],[]⟩⟩,[(16716,.height 8),(41333,.vote 2 3),(32643,.vote 6 7),(534,.successor 3),(8319,.both 5 6),(456,.successor 6)],0x1000000116098a3710000000f91a021710000000f91a021710000000db597b9a10000001046e142510000000e77e8c0510000000e77e8c0510000000cd8f8d2b10000000e4c37d1610000000c702f69910000000cf8a7ef910000000b59b801f100000009b78d714100000008daf6a5f1000000087225213100000007729c7a610000000c1ff7f02100000009a83f8d910000000744cf300100000005739b64010000000990cfaaa100000007e2989b0100000003eec326610000000709c2d9f100000003a267980100000001ff011661000000000000000,0x80000010000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,27,255],⟨[0,1],[]⟩⟩,[(17952,.height 8),(80034,.vote 2 3),(2014,.vote 5 6)],0x100000014101bc001000000120e7f60010000001052f760710000000e4981ae0100000010635177010000000e61b517010000000e61b517010000000c6018b701000000100ce300010000000c4a7d19410000000c6018b7010000000a5e7c57010000000c09aa40010000000a080de0010000000a080de00100000008067180010000000a080de001000000080671800100000008067180010000000604d520010000000a5e7c5701000000085cdff7010000000604d520010000000604d52001000000040338c001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,2],⟨[0,1],[]⟩⟩,[(15007,.height 8),(34010,.vote 2 3),(662,.vote 6 7),(23799,.vote 7 8),(3236,.nested 2 3),(305,.successor 4),(4456,.both 5 6),(8302,.both 6 7),(10224,.nested 7 8)],0x10000000f12ae54010000000d3c1241010000000baa18b7210000000aa6ee8b310000000e431378c10000000cd89639310000000b1728399100000009dfdb13f10000000ba21061e100000008ee6a5af10000000ac0ba9f8100000008212c5b4100000007635e9e8100000006d859932100000005fdb811610000000574e6fea100000006c5649d0100000005587a70310000000446bf596100000003351150c100000004cfb0a62100000002ac43bf3100000002ac4023c10000000111af7a01000000093169350100000007e3a4df0100000005e4f714a1000000081afc95f100000005e15d115100000006d27abce100000004ec1026610000000702d4748100000004ec1ded4100000003a578738100000003a34b252100000002c8a9a36100000002c8b04da10000000390562f0100000002ac43bf31000000019a88a8610000000111b25cc100000002ac4d31f10000000111b9ebc10000000111b70901000000000000000,0x1804003000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,3],⟨[0,1],[]⟩⟩,[(14194,.height 8),(32016,.vote 2 3),(7471,.vote 6 7),(21235,.vote 7 8),(3060,.nested 2 3),(289,.successor 4),(4214,.both 5 6),(7852,.both 6 7),(9670,.nested 7 8)],0x10000000e711756410000000d3e5166c10000000b7787cb010000000a6e77b9610000000d9024f5c10000000c377bed810000000ac1bfa881000000099b52b5810000000be8b45ac10000000944ef73e10000000b1374a541000000089857cb0100000007b6a60e6100000007142710810000000692a534610000000611329441000000066779ee21000000050e47c5d1000000040b7aae410000000308930e81000000048cf1a2810000000287396911000000028724ddb10000000102dd880100000007ae8efac100000005d201252100000007aa970981000000058fdc958100000006da60b2c1000000050e5c43210000000707fe8541000000050e506f0100000003ab2fee61000000038a1fb48100000003089dd861000000030899fc41000000035ee1562100000002871df1d1000000018450da410000000102d7fe8100000002873472c10000000102e9ff410000000102d98fc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,5],⟨[0,1],[]⟩⟩,[(7737,.height 8),(45661,.vote 2 3),(6248,.vote 4 5),(1669,.vote 5 6),(8747,.vote 6 7),(18095,.vote 7 8),(155,.successor 4),(2266,.both 5 6),(4222,.both 6 7),(5200,.nested 7 8)],0x10000000934a8d621000000085bbc9c210000000875d379810000000781cb51010000000809df6f01000000071fe43061000000076b4bf6f1000000067f96cb9100000006b0ad17c100000005b195e3c100000005943f90f100000004fbce31f1000000049bdccfe100000003e359f56100000003fbf312a100000003552f8e8100000003ded33a1100000002c6f46b41000000023bc1826100000001ad9276c100000002bf797bd10000000163790041000000016373325100000000912b1601000000059ffc0b8100000004f33e9c0100000004de0a13f1000000043aea7391000000036ce98bc100000002ffb764f100000002573077e100000001e743286100000001ffdc45a100000001a1ae4c81000000022cd07901000000015c08b44100000000d0d5cb61000000008b3c4ac100000001a19c8041000000008b35b701000000008b311241000000000000000,0x400000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,7],⟨[0,1],[]⟩⟩,[(7295,.height 8),(46576,.vote 2 3),(6487,.vote 4 5),(2742,.vote 5 6),(8632,.vote 6 7),(17503,.vote 7 8),(141,.successor 4),(2060,.both 5 6),(3837,.both 6 7),(4726,.nested 7 8)],0x100000008cf4c360100000008029ec0010000000813cea9a1000000077f9e7b2100000007f54ca4a10000000726a341e10000000727905ac1000000068d6bf351000000065fcf64c1000000058c0207110000000582e154d100000004f0ce7ff1000000046c8c7ce100000003bd5674b100000003d3a47c8100000003349174e100000003ae0ae63100000002abd9d901000000022d50431100000001a48afa2100000002922044710000000155d9f7c10000000155ebebe10000000092ffd601000000048688308100000004416c9b510000000323c5320100000002ee4f12f100000002208d24e100000001bad707b100000001d1250f81000000017b91f2e100000001fa28ecd1000000013c5a420100000000bdd0ac11000000007e8b4e21000000017b8060c1000000007e7b56a1000000007e89b381000000000000000,0x80000000200000000000000000000000000000002000000000000000000000000000080000000000000000001000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,9],⟨[0,1],[]⟩⟩,[(4754,.height 5),(11969,.height 8),(52351,.vote 2 3),(6096,.vote 4 5),(303,.vote 6 7),(5670,.vote 7 8),(7052,.nested 2 3),(163,.successor 4),(4428,.both 6 7),(7215,.nested 7 8)],0x10000000da6076da10000000bfeaef6a100000009ee1723a100000008de1077a1000000113c04c1810000000eadba1b010000000c789e1ea10000000a7489b92100000009fd8a37a100000006f51d91a10000000bf8403b8100000008051595c100000005f52270c100000006c3683e8100000004d51039a1000000055d09ca610000000769315a41000000055012db8100000004401139810000000330086a0100000004c8121d4100000002a806c16100000002a810ae01000000011006ac010000000c73e6bb810000000a6d9f6b010000000838836ea100000006bc725f21000000084028e18100000004d50191c10000000393543a8100000002b4f91c6100000004391d564100000002a8022d810000000198008b81000000010ffb120100000002a806c161000000010ffebb81000000011006ac01000000000000000,0x220884080200004480000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,11],⟨[0,1],[]⟩⟩,[(4251,.height 5),(10705,.height 8),(57938,.vote 2 3),(6696,.vote 4 5),(625,.vote 6 7),(6414,.vote 7 8),(2812,.nested 2 3),(146,.successor 4),(3960,.both 6 7),(6453,.nested 7 8)],0x10000000db50211210000000c216750210000000b7e1773a100000009fe4016810000000dc4c52c010000000c20a4cb410000000adb4db581000000096a119cc100000009f8853a2100000007c123ffc100000009c9b47f81000000073b5b56c100000006503c69410000000616b32c410000000529980a2100000004db3663e100000006a6f26b4100000004c062d62100000003cd333bc100000002d9dd5c810000000446b0938100000002602fadc100000002602e948100000000f34d28010000000853702b410000000616873a410000000676267381000000046173dec1000000033ccbb441000000027af57fe100000003cd0e9cc1000000026021f221000000016cf257c100000000f3430c8100000002601d5e4100000000f33f630100000000f33e8201000000000000000,0x22164880040000c2200100400100000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,13],⟨[0,1],[]⟩⟩,[(2829,.height 5),(8628,.height 8),(59482,.vote 2 3),(5465,.vote 4 5),(6442,.vote 6 7),(7793,.vote 7 8),(127,.successor 4),(447,.both 5 6),(3468,.both 6 7),(5319,.nested 7 8)],0x10000000c09cb3a310000000ac5a3d4310000000a60b7c6f1000000090f49fc310000000a5ff74531000000090d1881c100000009544c1f9100000007f3458a7100000008ee425b21000000072771add10000000756fa15b100000006495530d100000005eca599b1000000052d3aeee10000000520db86f100000004700023e1000000052d4b020100000003b2ad49f100000002f549d481000000023801e201000000035401ec6100000001d956aad100000001d95888f100000000bd57ae01000000060041909100000004fde6d27100000003b2a24fd10000000296880de10000000237f919e100000002f544807100000001d95216f1000000011beea18100000000bd52860100000001d95400d100000000bd540de100000000bd558c61000000000000000,0x200000000008000000000000010000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,15],⟨[0,1],[]⟩⟩,[(9891,.height 8),(54912,.vote 2 3),(4922,.vote 4 5),(6603,.vote 6 7),(8324,.vote 7 8),(201,.successor 4),(2937,.both 5 6),(5472,.both 6 7),(6739,.nested 7 8)],0x10000000ab3d9b5d1000000099e9e07d1000000097c1009e1000000086d78fd2100000009771f2da1000000085f0fd011000000086060dbf10000000793348cd100000007f402ec6100000006937a4bf100000006befd5bf100000005fd52cad1000000057982095100000004eeaf8be100000004ae22cf11000000043a5265a100000004eeb809710000000385ec8b6100000002d18162c1000000021d216c81000000032bc7dde100000001c2f91fc100000001c2f59bc100000000b45be00100000004c1c50cd10000000386113ad100000002776dfbe1000000021d3ec5a100000002d1a13a5100000001c306db61000000010e9bb2c100000000b469ac8100000001c3090b9100000000b46b6ca100000000b4689ca1000000000000000,0x40000000000100000000000000010000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,19],⟨[0,1],[]⟩⟩,[(7374,.height 8),(42066,.vote 2 3),(29582,.vote 3 4),(787,.vote 6 7),(13347,.vote 7 8),(1341,.both 5 6),(2499,.both 6 7),(3004,.nested 7 8)],0x10000000813d16d010000000740d8a30100000006ba83934100000005e4ec542100000006b5bac6e100000005ebb5ced100000005d55441f1000000050d408e8100000006d1da063100000005530017e1000000055981ea01000000048133030100000004c51c5e7100000003d8ecc9410000000415a84aa10000000360e5441100000003c259c2f1000000033d9a6c4100000002b738257100000002467c5ae1000000026cd11201000000019ee03401000000019ecc624100000000fa0dac01000000026c9c803100000001e7d03de100000001efccc181000000019484b08100000001277f46a100000000efc3161100000000cdf0758100000000526102e100000000cdfac6e1000000005269440100000000525f5b21000000000000000,0x20448101000050040000000001c2818a0e28005400500034000000078502080a002800600000a00000000018000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,23],⟨[0,1],[]⟩⟩,[(4115,.height 8),(12935,.vote 1 2),(40274,.vote 2 3),(26507,.vote 3 4),(586,.vote 4 5),(1617,.vote 6 7),(12079,.vote 7 8),(370,.both 5 6),(689,.both 6 7),(828,.nested 7 8)],0x10000000500015b81000000048a4632810000000413604391000000039ecfe0810000000460a1864100000003752b3441000000036a9f070100000002f7e5241100000004081f3861000000031ca8e661000000030f424f2100000002a3e77201000000032d2c7241000000029cfbff1100000002c1bfc16100000002545b71a100000002390ec23100000001d30bdd6100000001e982c1d1000000018edd01a100000001224fe2c100000000e97f7bc100000000e989fc8100000000bc156a0100000000873b867100000000718898b1000000005372fee100000000441964210000000038c794910000000016b22da10000000038cb26a10000000016b508e10000000016ba4941000000000000000,0xa08030308c182c4c080c000781300c182c4c08087820001b54580408100f9000d0001d81300c182c4c080803f44020fd100876a8b010010d0018001db46c06040403da2010fb44020341000100000680800010008004020180000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,27],⟨[0,1],[]⟩⟩,[(1468,.height 5),(6027,.height 8),(11462,.vote 1 2),(52181,.vote 2 3),(4867,.vote 4 5),(8667,.vote 6 7),(11773,.vote 7 8),(1367,.both 6 7),(2188,.nested 7 8)],0x100000008a58ec4e100000007cf1fbfe100000006f8b0bae1000000062241b5e100000007cf1fbfe1000000062241b5e1000000062241b5e1000000054eb2969100000006a95df5c10000000550c5387100000005853496c100000004a4df0421000000048657456100000003dcc81a11000000042610e6c1000000038f07fa21000000039c14c13100000002f734d531000000027e2a2cb1000000020b5d8f610000000245753311000000017b8c7331000000017b96128100000000dbab5a010000000216872ec100000001a407492100000000fc05ec2100000000d2087431000000005406db6100000000d1f624b10000000053f835610000000053ffe801000000000000000,0x10240120200000011208120002000112000000040001d2801200024001a4000000148000000200080030000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,31],⟨[0,1],[]⟩⟩,[(827,.height 5),(5558,.height 8),(10402,.vote 1 2),(49544,.vote 2 3),(4615,.vote 4 5),(1454,.vote 5 6),(10516,.vote 6 7),(15083,.vote 7 8),(770,.both 6 7),(1232,.nested 7 8)],0x100000007f1eb6921000000073b3e4621000000069babcc4100000005e4fea941000000075258ef4100000005e4fea94100000005e4fea941000000052ff009e1000000062b7eed81000000051736dd210000000537eb6771000000048d4b27b1000000047b97214100000003de31a2e1000000040777848100000003748065c100000003428c7ea100000002ac556141000000029cec97a1000000021e5e9b4100000001e412a1c1000000015621ca8100000001562da80100000000f7892401000000011bcfe241000000008de4f9c10000000076463a91000000002f4c5341000000008deae881000000002f4c5341000000002f524201000000000000000,0x200900100200000000089a10120002200000189a000040401000289a00240004400000c4d00004040100031340000200000008000008000000003000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,39],⟨[0,1],[2]⟩⟩,[(23264,.vote 2 3),(23254,.vote 4 5),(15030,.vote 5 6),(14143,.vote 6 7),(6612,.vote 7 8),(2795,.both 6 7),(5795,.both 7 8),(9106,.late 2 9)],0x10000000be0ab0c210000000adc24b6210000000a502c116100000009d79e60210000000a73de389100000009fb508751000000098d2967d1000000091a7c588100000008d3180a2100000007ce91b42100000007f243db510000000705ae68a100000006622349d100000005574df65100000005c585082100000004ccbff60100000003581cc6d100000002b59de331000000032a20c791000000027b72448100000002d596352100000001e1e4d67100000001285f167100000000d5d438e1000000030ad26651000000026ae72f4100000002d91e4111000000024b434b6100000001138e396100000000cfc9d2c100000000abafa5e1000000000000000,0x20002200000000004400014008080100018c508100401002000200004000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,39],⟨[0,1,2],[3]⟩⟩,[(23986,.vote 2 3),(20119,.vote 4 5),(15705,.vote 5 6),(15753,.vote 6 7),(8342,.vote 7 8),(2523,.both 6 7),(5232,.both 7 8),(8340,.late 3 9)],0x100000009f6cf6fc100000009769d0c4100000009083373c10000000996d66b0100000009286cd28100000008c32598d1000000085a0a354100000008199777c1000000072afb7bc1000000074b34da81000000067235d36100000005de9389e100000004ea4537d1000000054dc383c10000000469c3f1a10000000319593ff100000002833b04e100000002ec6fbff1000000024b50f9e10000000299359cb100000001bb8790510000000115c38f0100000000c7d86e0100000002bf31d1e1000000022ecfb6d100000002924e02c100000002123aa7a100000000f8d2acf100000000bba01de1000000009afa6be1000000000000000,0x200204001100000000000004800009000200000000013140000100200200020002000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,39],⟨[0,1,2,3],[5]⟩⟩,[(57529,.vote 2 3),(6217,.vote 4 5),(654,.vote 5 6),(10928,.vote 6 7),(9060,.vote 7 8),(138,.successor 4),(3764,.both 6 7),(7667,.late 5 8),(4041,.late 5 9)],0x10000000992639e81000000084957c78100000008b16e09610000000795601d010000000841724b8100000006fe575bc100000009346ecf8100000007525c0e01000000069e64638100000006172b6481000000079d987e8100000006529812c100000006a69cc501000000056b6c1b8100000004108b4d41000000032955c181000000039cee224100000002b5b89681000000031570e3c100000002420b8121000000015ad7810100000000e73a56010000000400af268100000003294be5c1000000037d50980100000002b5bd1981000000015adc4b4100000000e743ea8100000000e7354481000000000000000,0x800002900041000000195000000200400,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,39],⟨[0,1,2,3,5],[]⟩⟩,[(1236,.height 6),(1236,.height 7),(1349,.height 8),(33526,.vote 2 3),(21431,.vote 3 4),(20688,.vote 4 5),(10970,.vote 5 6),(6203,.vote 6 7),(3360,.vote 7 8)],0x1000000044ba9ac01000000044ba9ac0100000003de57d50100000003de57d501000000037105fe01000000037105fe010000000303b427010000000303b42701000000029662500100000002730594010000000205b3bd01000000022910790100000001bbbea2010000000151a86e010000000107b35301000000012b100f0100000000e11af401000000012498c90100000000b8e4c3810000000073c91d01000000004d30be01000000013e429c0100000000f7892401000000011ae5e00100000000d42c6801000000006a1634010000000046b978010000000046b97801000000000000000,0x10000000000000100000402200008000008a00080100004400000006,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,47],⟨[0,1],[2]⟩⟩,[(25465,.vote 2 3),(25587,.vote 4 5),(14810,.vote 5 6),(14082,.vote 6 7),(6344,.vote 7 8),(3043,.both 6 7),(256,.both 7 8),(6054,.late 2 8),(4358,.late 2 9)],0x10000000d27492bc10000000bfd6567c10000000b5d5993410000000ad381a3c10000000b6f7d1c110000000aeeb7a1810000000a6268075100000009def63b4100000009a99ddfc1000000087fba1bc1000000089af01981000000077e626c6100000006f170a7e100000005ce7cd751000000062bf293c1000000050feeb6a100000003e00a1a71000000031425e2e1000000036cd5687100000002a06760e10000000333ea5431000000021064bc1100000001609da60100000000ebcb84010000000295348951000000024c8c2aa1000000011f589e7100000000c8d058e100000000baeb78e1000000000000000,0x2004800000008800501020100062a104010040100020002000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,47],⟨[0,1,2],[3]⟩⟩,[(25342,.vote 2 3),(23025,.vote 4 5),(14447,.vote 5 6),(13819,.vote 6 7),(5461,.vote 7 8),(2867,.both 6 7),(5945,.both 7 8),(9093,.late 3 9)],0x10000000ab5bbf8410000000a29f67b6100000009b194d9410000000a67952b1100000009ef3388f100000009820498b1000000090faa5b0100000008ad6dba4100000007a9469b4100000007e6e54af100000006fb4d5421000000063a89cb110000000548ea6fd100000005a0f85d4100000004c1e0c5c100000003439bd11100000002a402fed1000000031b8caa51000000026f7378c100000002d2f7ee8100000001dc8d59e1000000011ab24b5100000000cd2206a1000000027af358a1000000025a7ab1e1000000011ab799c100000000d52f6b8100000000b01bdae1000000000000000,0x20048000000440050100010006328410040100400080004000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,47],⟨[0,1,2,3],[5]⟩⟩,[(65751,.vote 2 3),(10476,.vote 6 7),(6656,.vote 7 8),(1601,.nested 2 3),(5172,.late 5 7),(5172,.late 5 8),(5172,.late 5 9)],0x10000000bb0e6dc810000000a0be352010000000b886d914100000009eb8249010000000a677f780100000008ab94e4010000000b842d6d0100000008e3f19a0100000008c39091010000000783a32c010000000977ea760100000008179c0801000000084ff8be0100000006efaa50010000000533bfbc01000000040bce0401000000049fc6e0010000000377d5280100000003da7b100100000002e3dc4c0100000001bbea94010000000127f1b801000000040bce04010000000377d5280100000001bbea94010000000127f1b8010000000127f1b801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,47],⟨[0,1,2,3,5],[]⟩⟩,[(1106,.height 6),(1106,.height 7),(4138,.height 8),(55214,.vote 2 3),(9214,.vote 4 5),(4614,.vote 5 6),(11999,.vote 6 7),(12608,.vote 7 8)],0x100000006d24faa010000000787fc740100000006d24faa0100000006d24faa01000000061ca2e001000000065ae460010000000569008c0100000005a537960100000004ef8acc0100000004cfe63601000000041a396c010000000439de020100000003843138010000000325437601000000028f3b420100000002aedfd8010000000218d7a401000000020161c801000000016b59940100000001632ada0100000000ecc73c0100000000dd801a0100000000bddb8401000000005eedc201000000003f492c01000000003f492c01000000000000000,0x4000000014100002420240105300000a400010094000006,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,55],⟨[0,1],[2]⟩⟩,[(26088,.vote 1 2),(36864,.vote 2 3),(9247,.vote 3 4),(4957,.vote 4 5),(2789,.vote 5 6),(7438,.vote 6 7),(6712,.vote 7 8),(669,.both 6 7),(1247,.both 7 8),(3989,.late 2 9)],0x100000005ac80b681000000053a606781000000047b9ae8e100000004561fc98100000004c895c5d100000004561fc9810000000418ced6a100000003e5679f1100000004277a3a21000000038a8ca27100000003af85cbb10000000342d51201000000031d89a2e100000002acd1787100000002d1194d210000000261c94741000000020ef4faf100000001b40003b100000001c5c09151000000016d6ae6410000000154b48c0100000000f454caa100000000edf8523100000000a2249c6100000000999929d1000000007b5b7221000000002921ad810000000029181721000000000000000,0x3e000000038000018000001400000000000000014000000000000220000000044400000000000000000001830000000000000000000000000000000000000f8000048000000000000e9000008000000149080000000000000000000c0000000000000000000000000000000000000000000000000000000002,10⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,55],⟨[0,1,2],[3]⟩⟩,[(20619,.vote 1 2),(29595,.vote 2 3),(21556,.vote 3 4),(10254,.vote 4 5),(6283,.vote 5 6),(4359,.vote 6 7),(2980,.vote 7 8),(606,.both 6 7),(1129,.both 7 8),(2620,.late 3 9)],0x100000003e1ed5641000000034525f2e1000000034c026e41000000031c43e3f100000002f9944a7100000002d780e56100000002b617864100000002a72626a1000000025c30b2a10000000263a96271000000021da0298100000001ef19aa0100000001a56a706100000001c645caa1000000017ddccb610000000132dbf00100000000fce2f6b1000000010cf313a100000000d959e0a100000000df688731000000009f1c39310000000082590151000000005a105ea1000000008b0c7f71000000006fabaf81000000002539236100000000253968c1000000000000000,0x2000000000a4200000000000000620000000000001482000000048200000000000000000000000000180000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,55],⟨[0,1,2,3],[5]⟩⟩,[(60953,.vote 2 3),(11625,.vote 6 7),(8001,.vote 7 8),(4245,.both 6 7),(2300,.both 7 8),(6020,.late 5 8),(6857,.late 5 9)],0x10000000a4933f6a100000008d8c9ffa10000000951c846c10000000812da3fc100000008d8c9ffa100000007714d3eb10000000a183e436100000007fd5a154100000007376a556100000006a3a0b321000000086015da2100000006f89919310000000797fe92c100000006396f07e1000000047e9ee49100000003956b9b610000000405eabf1100000003218d9ea1000000036ba0cf310000000297f9dc01000000018bf78dc1000000010e6d3f8100000003e5803481000000030e2749610000000104b31fa10000000104c10a21000000000000000,0x1c400000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,55],⟨[0,1,2,3,5],[]⟩⟩,[(262,.height 6),(262,.height 7),(2064,.height 8),(27477,.vote 2 3),(23195,.vote 3 4),(19771,.vote 4 5),(12103,.vote 5 6),(8379,.vote 6 7),(6488,.vote 7 8)],0x1000000034b8b4401000000034b8b44010000000301803001000000030180300100000002b7751c0100000002b7751c01000000026d6a0801000000026d6a080100000002235ef401000000021be0020100000001d1d4ee0100000001d953e001000000018f48cc010000000178cbf60100000001363fd401000000013dbec60100000000fb32a40100000000d6a24a01000000009416280100000000b127900100000000761a6001000000003bf79001000000002cf9ac01000000000efde401000000000efde401000000000000000,0x20000000000000000000000000043e100000000059040008900000080008800800004294000020000110000000000000000006,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,63],⟨[0,1],[2]⟩⟩,[(33059,.vote 1 2),(44944,.vote 2 3),(51,.vote 4 5),(6831,.vote 6 7),(4222,.vote 7 8),(1843,.both 6 7),(3433,.both 7 8),(5617,.late 2 9)],0x100000005d9ca5d810000000539163a81000000042c750fc100000003f7adf48100000004e2bf012100000003f7adf48100000003a156bb21000000035ad9f5f100000004e34d160100000003a1e4d00100000003a1e4d0010000000310290c3100000003c7a20921000000032ace0a91000000038049114100000002f5c563c10000000211b1671100000001b0d007d100000001e1a57bb10000000187fc32c100000001988c7e11000000013bc5256100000000c2ac5e51000000008b685ca100000001538c4de100000000712b79810000000071355ae1000000000000000,0x40000000000180000044400360000000000060000000000000000000900000098000001242000000018000000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,63],⟨[0,1,2],[3]⟩⟩,[(32536,.vote 1 2),(45809,.vote 2 3),(485,.vote 4 5),(6613,.vote 6 7),(4047,.vote 7 8),(1786,.both 6 7),(3328,.both 7 8),(5396,.late 3 9)],0x10000000500c2344100000003feb2bfe100000003cbff3c4100000004add0a0c100000003cbff3c4100000003790da8c100000003355f356100000004aefbd081000000037a38d881000000037a38d88100000002ee59d6c1000000039ed3e041000000030833d961000000035b0c9c8100000002d62d2ac100000001f9195321000000019c91ea4100000001cbedf7210000000176661e410000000186d56561000000012e8b65d100000000b87f04010000000084541801000000014930e2c1000000006dbdee41000000006db50641000000000000000,0x1200000000020000005a20002800000622001ec80000020000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,63],⟨[0,1,2,3],[5]⟩⟩,[(56345,.vote 2 3),(11067,.vote 6 7),(6382,.vote 7 8),(5840,.nested 2 3),(5000,.both 6 7),(10000,.late 5 8),(5367,.late 5 9)],0x10000000a98648f0100000009344802010000000d1cf996710000000b37f26e610000000a8272e20100000008d54f43810000000af75858610000000820b522010000000a245f8e6100000007cc400a01000000089abaed01000000083bc22e810000000787280d010000000732b2f5010000000550f96c810000000432e2e60100000004b76c5781000000039955d10100000003ffb7888100000002ffca90c100000001cca73f0100000001331a2a0100000003996477010000000133217d010000000133217d01000000000000000,0xa000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,63],⟨[0,1,2,3,5],[7]⟩⟩,[(54695,.vote 2 3),(10904,.vote 6 7),(6640,.vote 7 8),(9927,.nested 2 3),(2742,.both 6 7),(2222,.late 7 7),(7706,.late 7 8),(5165,.late 7 9)],0x10000000803a444c10000000e0706fb110000000c19b444610000000953ab77e100000008919ef9a100000009f3043f2100000006ed6175810000000b037175210000000781204441000000076fdeadc100000007fdd962a100000006599bde8100000006ed5aad41000000052675e7e1000000040a6efec10000000492b050e10000000376a967c100000003d93110a100000002e2e5c83100000001bb50c50100000001278b2e010000000376b923410000000127930bc10000000127930bc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,63],⟨[0,1,2,3,5,7],[]⟩⟩,[(3212,.height 6),(3212,.height 7),(3212,.height 8),(70642,.vote 2 3),(6494,.vote 4 5),(8713,.vote 6 7),(4515,.vote 7 8)],0x10000000789d1340100000006762108010000000676210801000000056270dc0100000007e5b6980100000005be56400100000005be56400100000004aaa61401000000061a3ba40100000005068b7801000000056270dc01000000044ec0b001000000033b108401000000028345bc0100000002df2b200100000002276058010000000264a3f00100000001cb7af4010000000113b02c0100000000b7cac801000000022760580100000000b7cac80100000000b7cac801000000000000000,0x440040000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,79],⟨[0,1],[]⟩⟩,[(29,.height 7),(8875,.height 8),(62009,.vote 2 3),(8547,.vote 4 5),(8533,.vote 5 6),(11981,.vote 7 8),(27,.both 5 6)],0x10000000aed862db100000009eec755b100000009ee591cb100000008efab39c100000009a7768f7100000008840ff40100000008e5cf529100000007e72d8c7100000008ee95c1c100000006f283894100000006f2b20e2100000005f410480100000006f04b0c4100000005f267c2b100000005f24ab0d100000004f46022c100000004fddf6f9100000003fe4c4da100000004f8116a0100000003f952920100000004f45fe8a100000002f850e2e100000001ff2609c100000001fbd4e2010000000006a2a6b1000000000425ba5100000000027d35010000000001a8ce010000000001a893e1000000000000000,0x88800000800000004882024008090000900000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,95],⟨[0,1],[]⟩⟩,[(22,.height 7),(5674,.height 8),(42694,.vote 2 3),(17369,.vote 3 4),(15598,.vote 4 5),(15900,.vote 5 6),(2726,.vote 7 8),(18,.both 5 6)],0x10000000842e212c1000000079feb52c100000006fccdd0410000000659fdd2c10000000659d09a8100000005b6d69fa100000005b6e050410000000513fcf181000000052d554e2100000004715b3b81000000047176fd7100000003ce939eb1000000048e8899c10000000349a2c5c10000000344675d8100000002a1fe242100000002b2ad82c1000000020f293c2100000002af5c5b01000000020c659b01000000032ade8dc100000001e60c8f410000000146e156810000000144ab3c010000000002f4a591000000000142440100000000011b0d41000000000000000,0x8444100000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,111],⟨[0,1],[]⟩⟩,[(2136,.height 7),(5204,.height 8),(52011,.vote 2 3),(6552,.vote 3 4),(17428,.vote 4 5),(16669,.vote 5 6)],0x100000009786e4c0100000008a66e880100000007bde3480100000007026f000100000007026f000100000006306f3c0100000006306f3c01000000055e6f7801000000062140840100000004f249ec0100000004e81a800100000004161abc0100000003ff54a801000000032d54e40100000003ab41380100000002d94174010000000434a9000100000002d9417401000000025b552001000000020cff6a0100000002e8702c0100000001bea9b40100000001bea9b4010000000129c6780100000000b7559801000000007a391001000000000000000,0x103000030000000000000000410c0020200100000000040000000000002000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,127],⟨[0,1],[]⟩⟩,[(1129,.height 7),(3229,.height 8),(10597,.vote 1 2),(44782,.vote 2 3),(14697,.vote 3 4),(14212,.vote 4 5),(11354,.vote 5 6)],0x100000005b36113010000000536b2210100000004ba032f01000000043d543d01000000046dc7cd8100000003c0a54b0100000003c0a54b010000000343f6590100000003a65f380100000002fd1d240100000002f7baf781000000027b0c05810000000329fd6c0100000002309f8801000000023052620100000001b3a37001000000028b328b0100000001b3a3700100000001b4644f010000000137b55d0100000001cde98301000000011525b501000000011525b50100000000b8c3ce0100000000409a1601000000000000000,0x1100000000000060000000020000000000018020001000010100000000000a0200000000000000000003000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,159],⟨[0,1],[]⟩⟩,[(14952,.height 8),(50163,.vote 2 3),(10886,.vote 6 7),(2576,.successor 4),(5969,.both 5 6),(11120,.both 6 7),(4334,.successor 7)],0x10000000df80eec910000000c95fa64910000000bf59f77010000000aa55bf1310000000c12937bf10000000ad5588bf10000000a41f22bf100000009105a749100000009ae7064a10000000858e9277100000008f72742f10000000858f0f0910000000759d1cfd100000006330cb0a1000000057ba581d1000000057ba827a1000000063316a6a10000000566c22a710000000355c45b01000000029e69c80100000007db400be100000004c1b9d20100000004c1c64581000000025f911c010000000394955191000000016e9d25a1000000016ea71ba1000000000000000,0x460048001000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,191],⟨[0,1],[]⟩⟩,[(14711,.height 8),(59361,.vote 2 3),(6340,.vote 6 7),(2438,.nested 2 3),(3068,.successor 4),(8575,.both 6 7),(5506,.successor 7)],0x10000000f1d6376110000000de1b7b1910000000b9f8c53710000000aa13405710000000d27e6d4b10000000bdb1606710000000a7d278171000000094213cea10000000af7e27751000000083aca7c510000000974ac7d51000000083ac701b10000000999dcd461000000083abc9d91000000073371c0c100000007336e46210000000524b0e041000000041d603af1000000041d59af310000000316077f6100000006dbbca8910000000524cdf9710000000316124d01000000020eb6de01000000020ebab661000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,31,223],⟨[0,1],[]⟩⟩,[(11032,.height 8),(53261,.vote 2 3),(8917,.vote 4 5),(13930,.vote 6 7),(2301,.successor 3),(6430,.both 5 6),(4129,.successor 6)],0x10000000c646dafe10000000b6aa1eee10000000bbe4877b10000000a5dd3957100000009e4ac1fa100000008eae05ea1000000099e31ae010000000935928cc10000000926de7cc100000007b6ea48a100000006f748dca1000000068ea9bb61000000056675b78100000004a0f3427100000004a0f7996100000003db759fc1000000071ca4d85100000005249bde210000000315fc540100000002507d3f0100000005be30d90100000002d42183c100000003db742d71000000018afe2a01000000018af860c1000000000000000,0x80000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,31,255],⟨[0,1],[]⟩⟩,[(14108,.height 8),(73469,.vote 2 3),(4810,.vote 5 6),(7613,.vote 6 7)],0x100000010c9b3ea010000000f3611d6010000000e3bad9e910000000ca36d88010000000e5b1411810000000cd5f746810000000cb1aa10010000000b1e07fc010000000de3c78a810000000b575490410000000b8aef9f8100000009f74d8b810000000a7b2b9a0100000008bbf9ab010000000928e14e8100000007953f3a8100000007e22a6401000000064e885001000000064e88500100000004bae63c01000000071cf48d0100000004bae63c0100000004bae63c010000000327442801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,39],⟨[0,1],[]⟩⟩,[(954,.height 6),(4679,.height 7),(33992,.vote 2 3),(27311,.vote 3 4),(31097,.vote 4 5),(1080,.vote 5 6),(888,.both 4 5)],0x10000000663ee728100000005c4a329010000000514898a01000000047e94700100000004563c3c0100000003b6f0f28100000003d236e4010000000334c9a401000000028c2d878100000002064a26010000000270e2398100000001eafed80100000002531e2a81000000020149a7c100000001943490010000000178e942010000000275ba820100000001628652010000000178d3d001000000010bbc0a0100000000da3fa18100000000886b1ec10000000051e1ea010000000036969c0100000000368be301000000000000000,0x38336460000006200001e0e9d000680000031000000000800000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,47],⟨[0,1],[]⟩⟩,[(269,.height 6),(3723,.height 7),(11151,.vote 1 2),(33891,.vote 2 3),(27080,.vote 3 4),(23512,.vote 4 5),(125,.vote 6 7),(250,.both 4 5)],0x10000000487b81f610000000416086c81000000039f9d7b8100000003308eb241000000032532fb4100000002b383486100000002bb30eb81000000024a07cdc100000002a88568d100000001d266f4d100000001ce098e21000000016380e941000000019ed5f7b10000000124f20c910000000170c1db0100000000fe8b930100000002096db7c100000001324b414100000000f3beae8100000000d508220100000000266fa151000000000f646e01000000000f5b4641000000000000000,0xc1348c0000309a40000005c34e900000000000000000200000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,55],⟨[0,1],[2]⟩⟩,[(25317,.vote 2 3),(27129,.vote 3 4),(37584,.vote 4 5),(596,.late 2 7),(8030,.late 2 8),(1345,.slope 6 7)],0x10000000952945b01000000085bc9a501000000065bcf4d81000000066e34390100000005d3831ac1000000057769830100000004f2d1b24100000004809ecd0100000003c15c660100000002ca91b0010000000389d41701000000029309610100000004809ecd01000000029309610100000001d3c6fa01000000019c3eab0100000003bc4c0301000000023dc73501000000023dc73501000000017e84ce0100000000a698ed01000000006f109e01000000000000000,0x210000000000000000c2000300008000000000001000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,55],⟨[0,1,2],[3]⟩⟩,[(26611,.vote 2 3),(28032,.vote 3 4),(36151,.vote 4 5),(617,.late 3 7),(7588,.late 3 8),(1000,.slope 6 7)],0x1000000080e325d01000000062734d6410000000638b3ef0100000005a58f95d1000000054df4b80100000004cfd59021000000046335810100000003a6b98d0100000002bbfa56010000000378764a01000000028db713010000000463358101000000028db7130100000001d13b1f0100000001a2f7dc0100000003ae6bc401000000023573dc01000000023573dc010000000178f7e801000000008ac9c901000000005c868601000000000000000,0x10800000000000000030800100008000000000020000,8⟩,
  ⟨⟨[0,0,1,1,3,7,15,55],⟨[0,1,2,3],[5]⟩⟩,[(36244,.vote 2 3),(28829,.vote 3 4),(25198,.vote 4 5),(888,.late 5 7),(6190,.late 5 8),(2651,.slope 6 7)],0x100000005244555010000000459c4830100000003c8cd2e610000000334b28881000000040e4b39010000000343ca67010000000271bda5c10000000214092c01000000020c7d3cc100000001aec8c3010000000343ca670100000001aec8c3010000000149885a0100000000e447f10100000001fa420d01000000012fc13b01000000012fc13b0100000000ca80d201000000012fc13b0100000000ca80d201000000000000000,0x404000000000000000007000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,55],⟨[0,1,2,3,5],[]⟩⟩,[(386,.height 6),(4049,.height 7),(34905,.vote 2 3),(30880,.vote 3 4),(26660,.vote 4 5),(2171,.vote 5 6),(948,.slope 6 7)],0x1000000033cec9701000000033cec970100000002be09ae0100000002be09ae01000000023f26c50100000001e66e5e0100000001678b750100000001c043dc01000000014160f301000000023f26c501000000014160f30100000000e8a88c0100000000c27e0a0100000001bb9a0301000000010a293501000000010a29350100000000b170ce0100000000727f8601000000004c550401000000000000000,0x30200002000584c41808002,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,63],⟨[0,1],[2]⟩⟩,[(17267,.vote 1 2),(29467,.vote 2 3),(24318,.vote 3 4),(23419,.vote 4 5),(390,.both 6 7),(4576,.late 2 8),(563,.slope 6 7)],0x10000000509c220010000000486d6800100000003766b45210000000380ff4001000000033832936100000002fb9dc76100000002b6ead921000000027b28000100000002facbd48100000001f55d8df100000001f5c687610000000173acda410000000279841a410000000173acda41000000017208f48100000000f0c13a410000000207182be10000000137c8e1e10000000137c8e1e100000000d0f32fc100000000382bdbc1000000000000000,0x82200000000000208000000000000000400000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,63],⟨[0,1,2],[3]⟩⟩,[(22540,.vote 1 2),(30892,.vote 2 3),(24599,.vote 3 4),(17873,.vote 4 5),(174,.both 6 7),(3264,.late 3 8),(658,.slope 6 7)],0x1000000031cdc6d01000000025ac471a1000000026217ed01000000022ed2e2e100000002039caae100000001d22bf9a100000001a7536d0100000002033eff810000000148a955310000000148d82ae100000000ebd3964100000001a698164100000000ebd3964100000000eb183f81000000008e715641000000015c442b6100000000d11b2b6100000000d11b2b61000000008be456c1000000003056d6c1000000000000000,0x20440000000408000000582000000000000000002000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,63],⟨[0,1,2,3],[5]⟩⟩,[(43903,.vote 2 3),(23368,.vote 3 4),(23612,.vote 4 5),(1746,.late 5 7),(5496,.late 5 8),(1875,.slope 6 7)],0x10000000542c4f301000000047392f50100000004570b26a100000003bf820181000000043fc675810000000370947781000000042ed3b34100000002ffc1690100000002906fb74100000002308f6b0100000003a460f70100000002308f6b0100000002308f6b0100000001615d6d010000000205fcfb010000000136cafd010000000136cafd0100000000cf31fe0100000000cf31fe01000000000000000,0x10000000000010000000000000002,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,63],⟨[0,1,2,3,5],[]⟩⟩,[(231,.height 6),(3706,.height 7),(41367,.vote 2 3),(29617,.vote 3 4),(24603,.vote 4 5),(477,.slope 6 7)],0x100000002f8befa0100000002f8befa0100000002881b870100000002881b8701000000021778140100000002881b870100000001a6d4a10100000001a6d4a1010000000136312e0100000002177814010000000136312e010000000136312e0100000000c58dbb0100000001cde98301000000011525b501000000011525b50100000000b8c3ce010000000028831801000000000000000,0xc144180b090002,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,79],⟨[0,1],[]⟩⟩,[(9451,.height 7),(52934,.vote 2 3),(11344,.vote 3 4),(10952,.vote 4 5),(149,.vote 5 6),(1628,.successor 3),(3773,.both 4 5),(7029,.both 5 6),(2740,.successor 6)],0x10000000ba8264bb10000000ad0440d4100000008decf1391000000084673c6210000000619eb73910000000542093521000000068dd302f10000000629d4173100000004a56dfbb100000003eb1e48510000000372883e0100000003728c7ab100000004d2eb1871000000036a0df581000000021ba2b71100000001a7c8412100000005450f0f810000000301aed3110000000301b59261000000018001aa0100000002b73d95a100000000e7bd654100000000e7c2cb21000000000000000,0x180188000021110000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,15,95],⟨[0,1],[]⟩⟩,[(9731,.height 7),(57657,.vote 2 3),(4783,.vote 3 4),(16395,.vote 4 5),(91,.vote 5 6),(2030,.successor 3),(5672,.both 5 6),(3642,.successor 6)],0x10000000bce01ac010000000af1addd010000000995aa818100000008bb14e881000000077fc3c40100000006a36ff501000000073210584100000006d5ca284100000006b62e600100000005719fa58100000004eac85701000000048e82270100000003efd6c20100000002b8c0624100000002b8cc8e81000000020a8f46010000000571a56381000000036707dcc1000000020a9f8101000000015c6a5601000000015c68c101000000000000000,0x600c000008000004000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,111],⟨[0,1],[]⟩⟩,[(11160,.height 7),(64541,.vote 2 3),(2619,.vote 3 4),(2971,.vote 4 5),(12725,.vote 5 6),(323,.nested 2 3),(162,.successor 3),(5499,.both 4 5)],0x10000000b90d33f110000000a640b32410000000a2a44c7b10000000917c07881000000098d6f07210000000852ca64d100000008cd79efc100000007a9f2bba100000006ea0c657100000005e24bc9d100000005af4004710000000506621be10000000863c9a041000000068296f1d100000004ef50340100000003b499cc0100000005472d4fa1000000029a57a3e100000004c47417d1000000027e9490010000000151c84fe1000000000000000,0x1810200000040200000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,127],⟨[0,1],[]⟩⟩,[(11467,.height 7),(64705,.vote 2 3),(13957,.vote 4 5),(9872,.vote 5 6)],0x10000000ca31a09010000000b5b0738010000000b5b0738010000000a12f467010000000b88a959010000000a409688010000000a4096880100000008f883b70100000008f883b7010000000782cec50100000007b070e60100000006685e150100000006685e150100000005204b440100000005204b440100000003d838730100000006685e150100000003d838730100000003d8387301000000029025a201000000000000000,0x200000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,2],⟨[0,1],[]⟩⟩,[(19354,.height 7),(8390,.vote 2 3),(23513,.vote 3 4),(19597,.vote 6 7),(368,.nested 2 3),(6598,.both 3 4),(3287,.successor 4),(6256,.both 5 6),(12638,.nested 6 7)],0x100000013facf6b2100000011f31df5610000000e755c12410000000e4290b4110000000c2f7977910000000bc22947810000000a1b3908810000000981bc91e10000000eb27094d10000000b41f1bf210000000981b39b8100000007815453c10000000a81e0a5c1000000060117474100000007814486710000000480c80d01000000097195941100000006c13607a10000000500f7e40100000003c0b7e58100000003c0a8183100000001804ae8010000000c7958e3210000000b31cce16100000008416514110000000681231b810000000500dbd9e100000009716a68d100000006c11107210000000500d2e38100000003c0990fc10000000540da79c100000002405c034100000003c08942710000000180323d0100000005f0eb14a100000003c0a4b9b100000002406f0301000000018048360100000001803b91c1000000000000000,0x400080000100000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,3,7,19,3],⟨[0,1],[]⟩⟩,[(18406,.height 7),(9783,.vote 2 3),(25761,.vote 3 4),(18330,.vote 6 7),(350,.nested 2 3),(6275,.both 3 4),(3126,.successor 4),(5949,.both 5 6),(12020,.nested 6 7)],0x10000001287fa8d610000001145aeadc10000000dbfffba010000000d8fc771c10000000b969b1b510000000b2ea01e31000000099c6f7f21000000090a7abb210000000e096303c10000000ab4b89bb1000000090a67d461000000072328215100000009fe2b8d3100000005b5cd43710000000723276a8100000004484d1921000000090a5782e1000000066c62580100000004c213684100000003918ae8e100000003918a3211000000016d68ec010000000ad95687c100000007da23c1c1000000062fb8a76100000004c23ff721000000090a730291000000066c7dd7b100000004c22ee7f10000000391a1d35100000004ff3c5331000000022446f5710000000391a11c81000000016d7b412100000005b5b4a2c100000003918ecd010000000224268c91000000016d6c9b21000000016d6c08e1000000000000000,0x8000200002000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,5],⟨[0,1],[]⟩⟩,[(2571,.height 5),(5861,.height 7),(32479,.vote 2 3),(31902,.vote 3 4),(4347,.vote 4 5),(15655,.vote 6 7),(2395,.both 3 4),(1240,.successor 4),(3550,.both 6 7)],0x10000000953ba38b10000000890090a91000000068d19896100000006527426d100000004f7f6a4e10000000473c1aad100000004919d2ac10000000405f11e5100000005955f3dc1000000044f823631000000039274578100000002dfb22a510000000405fc3ba1000000024c96552100000002dfb2c2a100000001b971664100000003ad685c3100000002961822f100000001f40f8891000000016fd9c4f1000000016fda5d4100000000932aaec100000003f6dcda310000000405cccf01000000028e8b2a51000000024c74754100000002960229f1000000016fc775710000000202e6d80100000000dcaba041000000016fc80dc100000000931c08c1000000016fc96d5100000000931d220100000000931d9be1000000000000000,0x108000c010004810400000000000018021208410401084083000000000000400000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,19,7],⟨[0,1],[]⟩⟩,[(2779,.height 5),(3978,.height 6),(2779,.height 7),(33439,.vote 2 3),(33608,.vote 3 4),(5101,.vote 4 5),(14527,.vote 6 7),(2589,.both 3 4),(1199,.successor 4)],0x10000000a34c80f8100000009512585a100000007249e85b100000006d51b99610000000597178e9100000004f815af2100000004f8138c91000000045911ad21000000061bb549a100000004a8a476b100000003ef196201000000031b140a0100000004590b9161000000027c05a721000000031b19606100000001dd0c06010000000409a6dc6100000002cb9870b1000000022c8e0701000000018d8a0501000000018d8f5b61000000009f04020100000004590b9161000000027c05a72100000002cb9870b1000000018d8a0501000000022c7d8a6100000000ee7ba221000000018d8f5b61000000009f040201000000018d8f5b61000000009f040201000000009f084721000000000000000,0xc00800a0410000000000108203108620984609800e000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,19,9],⟨[0,1],[]⟩⟩,[(3656,.height 5),(3656,.height 6),(3656,.height 7),(32992,.vote 2 3),(36792,.vote 3 4),(6197,.vote 4 5),(13052,.vote 6 7)],0x10000000bd95ef8010000000a9f92f0010000000965c6e801000000082bfae00100000007a083c0010000000666b7b80100000006f22ed80100000005b862d0010000000595850801000000047e96c801000000052cebb0010000000415fd700100000004e73020010000000344cac00100000002dc316801000000027398100100000003ad64180100000002b953a00100000002b953a001000000020afeb8010000000139cc080100000000d132b001000000047e96c80100000003ad6418010000000415fd70010000000344cac00100000002b953a001000000020afeb8010000000139cc080100000000d132b0010000000139cc080100000000d132b001000000000000000,0x200000000084000400000800000,6⟩,
  ⟨⟨[0,0,1,1,3,7,19,11],⟨[0,1],[]⟩⟩,[(3589,.height 5),(3589,.height 6),(3589,.height 7),(33686,.vote 2 3),(37536,.vote 3 4),(6387,.vote 4 5),(11626,.vote 6 7)],0x10000000ba1c803010000000a6dbc26010000000939b049010000000805a46c01000000077cbb98010000000648afbb0100000006d1988f01000000059d8cb201000000057b527d01000000046980d5010000000514a3de010000000402d2360100000004d02f7401000000033574f80100000002cec65901000000026817ba01000000039c23970100000002ac8c240100000002ac8c24010000000201691b0100000001340bdd0100000000cd5d3e01000000039c239701000000033574f80100000002ac8c24010000000201691b0100000001340bdd0100000000cd5d3e0100000001340bdd0100000000cd5d3e01000000000000000,0xc000000000200200800001000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,3,7,19,13],⟨[0,1],[]⟩⟩,[(2580,.height 5),(2580,.height 6),(3533,.height 7),(28853,.vote 2 3),(39607,.vote 3 4),(4963,.vote 4 5),(17884,.vote 6 7)],0x1000000097ae7d781000000088232688100000007897cf9810000000690c78a810000000646f70e81000000054e419f810000000598121b81000000049f5cac8100000004afa7d10100000003cf8d3601000000044a935a01000000036a78bf010000000434a1ad0100000002d6d7c701000000028d074b010000000227f2d401000000033bec3e01000000025011d301000000026421528100000001b53c5f81000000012f3d650100000000ca28ee0100000002e224d801000000024e83e0010000000171126c0100000000dd7174010000000093a0f8010000000093a0f801000000000000000,0x60000912041000000010208221808003000000000100000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,19,15],⟨[0,1],[]⟩⟩,[(2667,.height 5),(2667,.height 6),(3549,.height 7),(29417,.vote 2 3),(39489,.vote 3 4),(5447,.vote 4 5),(16763,.vote 6 7)],0x100000009adc2a40100000008af9d9b0100000007b178920100000006b3538901000000066705d8010000000568e0cf0100000005b52e800100000004b709770100000004c3742d0100000003debe5f01000000045dea8601000000037934b801000000044448060100000002e099560100000002944ba501000000022ec1fe01000000034622fd010000000259372201000000026e71b40100000001bc9a5c0100000001309cf50100000000cb134e0100000002626d8801000000017d84750100000000e4e9130100000000989b620100000000989b6201000000000000000,0x181020810400000020420904100180000000020000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,19,19],⟨[0,1],[]⟩⟩,[(3744,.height 5),(13224,.height 7),(24861,.vote 2 3),(34714,.vote 3 4),(7275,.vote 6 7),(5811,.both 3 4),(892,.successor 4),(6986,.nested 6 7),(2494,.slope 5 6)],0x10000000ed8f8b7e10000000d25790cc10000000b2cf8dcc100000009a91b174100000009224b16f10000000808d4386100000007b4bc9741000000069b45b8b10000000c7b93e8d100000009762a67d1000000073cd89d0100000006068e68c100000006df37fe21000000041552e86100000006b8f2e65100000003fbcfc70100000008d4a578a100000006463eac5100000004a5cdd801000000037c5a6201000000037c5c5e910000000164f0f40100000007e6d7c9210000000593e727d1000000037c8da70100000002ca0108c1000000037c6586510000000164f847010000000593c7c931000000037c5c5e910000000217696e010000000164f0f4010000000164f28ae1000000000000000,0xe010400000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,19,23],⟨[0,1],[]⟩⟩,[(2429,.height 5),(7544,.height 6),(4987,.height 7),(32337,.vote 2 3),(38825,.vote 3 4),(6675,.vote 6 7),(4645,.both 3 4),(2558,.slope 5 6)],0x10000000cb7ee9da10000000b1f7563c100000009a84250c1000000082f0ea3f100000007a3f3331100000006869a6d21000000068697711100000005693eab2100000009fed36961000000077cd4252100000005d0d9050100000004b37d430100000005e0d33161000000037f1827210000000592ada121000000035804a001000000073eba636100000005040fe43100000003e6c1270100000002c965650100000002c95a8ba1000000011d5bc2010000000424c0df2100000001ea17de0100000002c9483c21000000011d4d1c0100000002c95a8ba1000000011d5bc201000000011d531421000000000000000,0x7002040000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,19,27],⟨[0,1],[]⟩⟩,[(362,.height 5),(9164,.height 6),(4763,.height 7),(31691,.vote 2 3),(46913,.vote 3 4),(2707,.vote 6 7),(4401,.slope 5 6)],0x10000000cb264d4810000000b1995118100000009b48e2481000000081bbe6181000000070b33df810000000572641c810000000682ee9e8100000004ea1edb8100000005867d6001000000044886730100000003d994598100000003514f1881000000064f25c881000000042e10c48100000003b9e4c701000000031d86428100000004ca6f4901000000038c785c01000000038c785c0100000002a95a45010000000198cfc30100000001108a8201000000014453580100000000bc0e170100000001108a82010000000198cfc30100000001108a8201000000000000000,0x1801100000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,31],⟨[0,1],[]⟩⟩,[(318,.height 5),(8339,.height 6),(4328,.height 7),(33250,.vote 2 3),(46301,.vote 3 4),(3452,.vote 6 7),(4011,.slope 5 6)],0x10000000b9bea8c010000000a2869910100000008e2711481000000076ef0198100000006f31ce181000000057f9be68100000005fb6f1e810000000487ee23810000000503bdb20100000003e2d0da01000000040c1aeb8100000003146d288100000005cde6a00100000003de99c0010000000362c6880100000002e6f35001000000045a82f10100000003399619010000000362e02a81000000026b326781000000017379a80100000000f7a6700100000000a949670100000000f7a6700100000000f7b51601000000000000000,0xc0010000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,39],⟨[0,1],[]⟩⟩,[(5222,.height 6),(3648,.height 7),(35851,.vote 2 3),(31890,.vote 3 4),(17641,.vote 4 5),(776,.vote 6 7),(3398,.both 3 4),(1574,.successor 4)],0x1000000095226ab01000000088fb3a8c1000000061d87d2a1000000061d826541000000047c1070e10000000413afe1c10000000413b1b0e100000003ab5121c1000000062ee78541000000047c0dba310000000342f6000100000002ce00980100000004be9f769100000002e42ff76100000003cc9cb6a1000000022b2724010000000413a8a54100000002b7c792a100000001a17b000100000001391c40010000000209d53a3100000000d0bd800100000002da8c6541000000013918a1c10000000209d53a3100000000d0bd800100000000d0b9e1c1000000000000000,0x402080000004910500c0000040000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,3,7,19,47],⟨[0,1],[]⟩⟩,[(4605,.height 6),(4605,.height 7),(33872,.vote 2 3),(44171,.vote 3 4),(4074,.vote 4 5),(8672,.vote 6 7)],0x100000009c740850100000008bfc0770100000007b840690100000006b0c05b01000000062d005401000000052580460100000005a9404d0100000004a1c03f0100000004e3a04281000000041e003801000000041e003801000000039a403101000000062d005401000000041e003801000000039a4031010000000316802a010000000316802a01000000020f001c01000000020f001c01000000018b401501000000018b4015010000000107800e01000000018b4015010000000107800e01000000000000000,0xc00104018000000042008240600000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,19,55],⟨[0,1],[]⟩⟩,[(6999,.height 6),(6999,.height 7),(43640,.vote 2 3),(35843,.vote 3 4),(6520,.both 3 4)],0x10000000d680b61010000000bf2faca010000000947fb1581000000089b2a50010000000710036b610000000661991721000000060b966e81000000054359d6010000000bdd0e7981000000089ab04e410000000641f1a8010000000536f40c010000000777dbf00100000004200b7601000000070a34b28100000003e937090100000007d277bd010000000536f8e1810000000320f8d4010000000258ba9f0100000003e93b104100000001907c6a0100000003e93b104100000001907c6a0100000001907fa301000000000000000,0x2082000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,63],⟨[0,1],[]⟩⟩,[(6594,.height 6),(6594,.height 7),(34027,.vote 2 3),(51210,.vote 3 4),(1575,.vote 6 7)],0x10000000e007612010000000c872646010000000b0dd67a01000000099486ae0100000008d7dec801000000075e8efc01000000081b36e20100000006a1e7160100000007003b090100000005e53f300100000005e53f30010000000516c44d01000000085ece5981000000056c2ec1810000000516c44d0100000003f2def581000000046bef640100000002f29f980100000002f29f98010000000235f7b2010000000235f7b20100000001794fcc0100000001794fcc01000000000000000,0x20000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,83],⟨[0,1],[]⟩⟩,[(26100,.height 7),(22017,.vote 3 4),(4912,.vote 5 6),(721,.nested 2 3),(12935,.both 3 4),(11313,.successor 4),(12263,.both 5 6),(9740,.successor 6)],0x1000000175b3303c100000015efb294e100000012034a48d100000012034c7f110000000e893dcda10000000f11ff44510000000c20b0fd710000000c20b160d10000001476f79831000000108a9461610000000d994726a10000000aa7fc22210000000c20b71ed1000000063e133e110000000a48e6fd0100000004c563bd610000001113917c210000000e5007e3210000000ae12d8c01000000083fbea331000000083fc5d0b100000003a820700100000009ceecd011000000075b335bf10000000469e6213100000002f144df6100000002f14a9d61000000000000000,0x460009000400,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,87],⟨[0,1],[]⟩⟩,[(25209,.height 7),(1171,.vote 2 3),(22475,.vote 3 4),(5196,.vote 5 6),(12157,.both 3 4),(11264,.successor 4),(12157,.both 5 6),(10370,.successor 6)],0x100000016d9753241000000157d9dec6100000011b41534f100000011b407b7310000000e01d1bb110000000e9624bef10000000bde7bc9d10000000bde750af1000000140809a5d1000000103e7ac3a10000000d2097cb610000000a68ef6a610000000bde750af10000000608d3b8b100000009fd7be60100000004935cbe2100000011d5e0ed810000000db9ea48610000000ab59cd9d100000007cad0b86100000007cad0b8610000000351182a01000000074ae507d100000002eac2032100000002eac20321000000000000000,0x230009000400,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,91],⟨[0,1],[]⟩⟩,[(24021,.height 7),(45972,.vote 3 4),(815,.nested 2 3),(759,.both 3 4),(5430,.successor 4),(13864,.both 5 6),(9138,.successor 6)],0x10000001572bcc5510000001367ddb6f100000011b5a433c10000000fcd489f61000000125ede198100000010a22ffff10000000f2dfeb4110000000d4e913c4100000010a22bb0010000000d4e8ce4d10000000e6a6074810000000b16c63b0100000009faf15aa100000006a74c43e100000006a747dd7100000004fd79c0010000000e6a48ad010000000b16b16c710000000b16b0c041000000085107cfc100000004fd67ea6100000003539cb20100000004fd67690100000003539cc101000000000000000,0x8000000,4⟩,
  ⟨⟨[0,0,1,1,3,7,19,95],⟨[0,1],[]⟩⟩,[(24199,.height 7),(47591,.vote 3 4),(5047,.successor 4),(14105,.both 5 6),(9058,.successor 6)],0x1000000159caf3e110000001378bdce110000001227d15d1100000010135a5b11000000128c61762100000010b0a2b0a10000000f8fd806a10000000d898fbbf100000010b0ba56810000000d89a220810000000e9d0200710000000b4806ab010000000a27253b5100000006c4c53d5100000006c4cd1f4100000005139a7fa10000000e9cf349910000000b47fa67f10000000b9d1012f10000000875fd1e4100000005138ffd0100000003625ffe0100000003626a80a1000000000000000,0x20000000,4⟩,
  ⟨⟨[0,0,1,1,3,7,19,119],⟨[0,1],[]⟩⟩,[(8932,.height 7),(45163,.vote 2 3),(45779,.vote 3 4),(126,.both 3 4)],0x100000009f4f8789100000008f5f4355100000007f13d4d4100000006f5cd0bd100000006ef38194100000005f45f790100000005f19dcc8100000004f5f08ee10000000518d260a1000000041567c64100000004fdbb9c0100000003fe2fb00100000005f7a8ce4100000003f781a4c10000000311fd2be100000002fea3c401000000041567c6410000000311fd2be100000003fe2fb00100000002fea3c401000000020e92918100000001ff17d8010000000007bd5cc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,19,127],⟨[0,1],[]⟩⟩,[(24498,.height 7),(6197,.vote 2 3),(47068,.vote 3 4),(22237,.vote 5 6)],0x10000001955569501000000169871df0100000015e725b001000000132a40fa0100000015e725b001000000132a40fa0100000012e990eb01000000102cac3501000000132a40fa01000000106d5c4401000000106d5c44010000000db0778e01000000106d5c44010000000af392d8010000000af392d8010000000836ae22010000000e61c3bd010000000af392d8010000000af392d8010000000836ae22010000000836ae22010000000579c96c01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,3,7,23,2],⟨[0,1],[]⟩⟩,[(18893,.height 7),(6967,.vote 2 3),(19684,.vote 3 4),(26794,.vote 6 7),(6147,.both 3 4),(3074,.successor 4),(6147,.both 5 6),(12294,.nested 6 7)],0x1000000136344fcc100000011609a6a210000000e4d47d1410000000e032cc4d10000000be64b1ce10000000b82cb592100000009fa5ca86100000009576e07c10000000e2f2eaab10000000b0fe3eb710000000962977411000000075fece1710000000a53303c9100000005e66385d1000000075fece171000000046cc0ede100000006a32815a100000003affb049100000003affb04910000000179990a010000000c0347cac10000000abd69bd21000000081cc89cd1000000065933b62100000004eaa2e9c100000009059707b100000006a318cd7100000004f5cc561100000003afee48710000000529989991000000023664ecd100000003afee487100000001798ed9e100000003aff770310000000179962ce10000000179962ce1000000000000000,0x400000000000000,4⟩,
  ⟨⟨[0,0,1,1,3,7,23,3],⟨[0,1],[]⟩⟩,[(17474,.height 7),(8850,.vote 2 3),(21759,.vote 3 4),(26333,.vote 6 7),(5685,.both 3 4),(2843,.successor 4),(5685,.both 5 6),(11371,.nested 6 7)],0x10000001190b5c9c100000010575ae1210000000d3a4e68c10000000cf5c7ba310000000b018413310000000aa57a2e21000000093a86cca100000008a3d213010000000d520bb6f10000000a3b26085100000008ae21f91100000006d21d37f1000000098cb4d7b10000000574f96ef100000006d21d37f10000000417aefea1000000062372a961000000036907be21000000036907be21000000015d376a010000000a33e184210000000780ea123100000005df383b21000000048c2bd501000000088bc9c3f100000006237fca5100000004967bbb11000000036912aef100000004c672e4b1000000020beee5f1000000036912aef1000000015d402aa1000000036904f351000000015d352e21000000015d352e21000000000000000,0x11001000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,23,5],⟨[0,1],[]⟩⟩,[(8754,.height 7),(29361,.vote 2 3),(31626,.vote 3 4),(17446,.vote 6 7),(2815,.both 3 4),(1364,.successor 4),(1641,.both 5 6),(5733,.nested 6 7),(1260,.slope 5 6)],0x10000000936224401000000086e8b166100000006fb363bc1000000066a5a8001000000051c070701000000049863052100000004a87423e10000000405ed33a10000000603564e7100000004b2e1e8d100000003a62725210000000302a1678100000004ba22853100000002b37c46f1000000036070fc210000000206a37021000000030a037e8100000001b0338ec100000001b038d97100000000acdcee0100000003f151cda100000003b6e6c801000000024b6ca3c100000001ff542a8100000002ac48dfb1000000015276d561000000025d1d4431000000010353f3f100000001b048a92100000000ace9942100000001b044154100000000ace5eaa100000000acea2661000000000000000,0xc00801184082000000000000001000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,23,7],⟨[0,1],[]⟩⟩,[(8869,.height 7),(31441,.vote 2 3),(32596,.vote 3 4),(14116,.vote 6 7),(2835,.both 3 4),(1352,.successor 4),(1058,.both 5 6),(5826,.nested 6 7),(1907,.slope 5 6)],0x1000000094af2a0a1000000087fcece81000000060d865341000000066a8159f100000004c123afd100000004485808f100000004061d006100000003b20473f100000005b749324100000004602f39d10000000355cc82d100000002acdb309100000004c2de03c100000002b87cd7010000000366a79ce1000000020a617041000000030f8f5b3100000001b349a61100000001b354cf1100000000ae1f320100000003b205702100000001a7a7bc210000000255d2820100000000f98e11c1000000026170d4c100000001052eda0100000001b3599fe100000000ae230c4100000001b350782100000000ae1bb94100000000ae24a6e1000000000000000,0x4060040098408200000000001030000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,23,9],⟨[0,1],[]⟩⟩,[(2677,.height 5),(2677,.height 6),(3417,.height 7),(35113,.vote 2 3),(37026,.vote 3 4),(2857,.vote 4 5),(16234,.vote 6 7)],0x1000000090c416d01000000081150b401000000078bb97c01000000068e51a8810000000682bb5981000000057f5c2e010000000595d80a01000000049ae7510100000004c474860100000003c983cd010000000462b1ab010000000367c0f201000000042b46a80100000002ce9314010000000281fc25010000000220394a01000000024c39f00100000001b3e07901000000012548910100000000c385b6010000000374a4818100000002d308310100000002e9840d010000000250562f010000000218208901000000017ef2ab0100000000e5c4cd0100000000992dde0100000000992dde01000000000000000,0x30000000000010200484082000000000100000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,23,11],⟨[0,1],[]⟩⟩,[(2520,.height 5),(2520,.height 6),(3678,.height 7),(31065,.vote 2 3),(39246,.vote 3 4),(4507,.vote 4 5),(16466,.vote 6 7)],0x10000000986b51501000000088d488b010000000793dc0101000000069a6f7701000000069a6f770100000005a102ed0100000005a102ed0100000004a796630100000004d9488e0100000003dfdc040100000004700e14010000000376a18a010000000449167e0100000002e66f7a01000000029e56720100000002351bf801000000025a21820100000001bb50c501000000013baf6e0100000000d274f40100000002c7d407010000000240c8400100000001f8af380100000001687d280100000000d84b180100000000903210010000000090321001000000000000000,0x8020410208000020804208820c100000000020000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,3,7,23,13],⟨[0,1],[]⟩⟩,[(1379,.height 5),(1379,.height 6),(4612,.height 7),(30499,.vote 2 3),(39315,.vote 3 4),(759,.vote 4 5),(22057,.vote 6 7)],0x100000007ed7ec801000000071aa34a010000000689894b0100000005b01a738100000005c400720100000004f124f40100000004f124f401000000041e49760100000004afd3c30100000003dcf84501000000041e497601000000034b6df8010000000460eb9101000000030a1cc70100000002e2a8ae01000000025eb5620100000002511e610100000001a5b6fc01000000018bd9e4010000000107e69801000000016ba54301000000011cbd110100000000c5447d0100000000765c4b01000000004ee83201000000004ee83201000000000000000,0x80c0300c18182000000000080060c118180c08306000000202000080000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,23,15],⟨[0,1],[]⟩⟩,[(1466,.height 5),(1466,.height 6),(4489,.height 7),(30698,.vote 2 3),(39308,.vote 3 4),(1203,.vote 4 5),(21370,.vote 6 7)],0x1000000080d40aa010000000738efa30100000006a288380100000005ce37310100000005ce37310100000004f9e62a0100000004f9e62a01000000042595230100000004a89e0f0100000003d44d080100000004259523010000000351441c010000000454bb730100000002fffc010100000002d60ab30100000002559c4801000000025301c70100000001a8a20e0100000001814b41010000000100dcd601000000013a09110100000000d1b68601000000007dd3ea010000000053e29c010000000053e29c01000000000000000,0x20300c061830400000000080060c130303020c180000010100020000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,23,19],⟨[0,1],[]⟩⟩,[(3114,.height 5),(11293,.height 7),(29985,.vote 2 3),(36959,.vote 3 4),(4760,.vote 6 7),(4939,.both 3 4),(772,.successor 4),(5991,.nested 6 7),(2187,.slope 5 6)],0x10000000c9d4a98a10000000b2bf67f81000000097e39a58100000008358493c100000007d6f5186100000007061e98f100000006880f09410000000599a671310000000aeff9b171000000080493f51100000006ca21da6100000005192e482100000005d6d2ace100000003780e292100000005b5ae0f710000000361f5ca8100000005552375d100000002f662ba8100000002f6755751000000012f6204010000000712a6aa6100000004b3e6d9710000000384839dc100000002552ac18100000002f670c371000000012f5e5a8100000002f66307d1000000012f535e01000000012f6241e1000000000000000,0x1c0182000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,23,23],⟨[0,1],[]⟩⟩,[(1365,.height 5),(10077,.height 7),(34449,.vote 2 3),(36587,.vote 3 4),(3953,.vote 6 7),(4001,.both 3 4),(857,.successor 4),(5781,.nested 6 7),(2931,.slope 5 6)],0x10000000a24a2a8e100000009069f8581000000075a985d3100000006a02330d100000005b8e6c18100000005196cf7c100000004bb0d39910000000407186d6100000007d556e0a100000005cdda3ce1000000047921afc10000000373a4288100000004b482aba100000002c8ebca61000000048fad99e100000002b0605d8100000004521b3c7100000002668c380100000002667b410100000000f5d1b0010000000329b15061000000013e21a68100000002666d856100000000f5c6b38100000002667b410100000000f5d1b00100000000f5c41da1000000000000000,0x7002080000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,23,27],⟨[0,1],[]⟩⟩,[(645,.height 5),(7309,.height 6),(3977,.height 7),(33849,.vote 2 3),(46826,.vote 3 4),(4062,.vote 6 7),(3332,.slope 5 6)],0x10000000aaaca0801000000095570c701000000085c5c2101000000070702e001000000070702e00100000005b1a99f0100000005b1a99f01000000045c505e010000000519f3bb0100000003c49a7a01000000045c505e010000000306f71d010000000555650401000000038e435801000000031c7aed0100000002aab2820100000002f68d74010000000238ea1701000000015559410100000000e390d60100000001b19ddc0100000000ce0d060100000000e390d60100000000e390d601000000000000000,0x3208820000200000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,23,31],⟨[0,1],[]⟩⟩,[(237,.height 5),(6872,.height 6),(3554,.height 7),(36847,.vote 2 3),(45918,.vote 3 4),(3254,.vote 6 7),(3318,.slope 5 6)],0x1000000098873dc01000000085761b701000000074841c18100000006172f9c8100000006172f9c8100000004e61d778100000004e61d778100000003b50b5281000000045e86c601000000032d74a10100000003b50b52810000000283f92d8100000004c42b4801000000032d72300100000002c7c3ea01000000026215a40100000002a5f5210100000001fc79ad8100000001310ad20100000000cb5c8c0100000000878e260100000000cb5c8c0100000000cb6b3201000000000000000,0x38001000220020600000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,23,39],⟨[0,1],[]⟩⟩,[(3085,.height 6),(2511,.height 7),(8932,.vote 1 2),(34187,.vote 2 3),(31734,.vote 3 4),(16614,.vote 4 5),(2007,.both 3 4),(930,.successor 4)],0x100000005f1b212810000000574a41fe100000003f889791100000003ee56b5210000000398bfc6b100000002ed89fab100000002afe3f5b10000000268094a6100000003f55ce8d100000002e3483f310000000245dff60100000001c061280100000002bfb51ca100000001b99faaf1000000024968d211000000014dbd030100000001c0567d1100000000d7855701000000014db41f31000000008fae3a0100000001af9dcd2100000000b8fe9c6100000001343d9131000000007b4f6201000000007b484561000000000000000,0x88954220008948000288329625a5180700000000200000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,3,7,23,47],⟨[0,1],[]⟩⟩,[(2680,.height 6),(2680,.height 7),(5851,.vote 1 2),(32070,.vote 2 3),(38132,.vote 3 4),(18587,.vote 4 5)],0x100000005b0d5380100000005177b6801000000047e21980100000003e4c7c801000000046492a001000000034b6df801000000034b6df80100000002b214280100000002fec110010000000265674001000000029885300100000001ff2b600100000002b214280100000001ff2b600100000001ff2b6001000000017f6088010000000132b3a00100000000e606b80100000000e606b801000000009959d00100000000e606b801000000009959d001000000000000000,0x8a21880000000106244a223000000010000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,23,55],⟨[0,1],[]⟩⟩,[(5496,.height 6),(5496,.height 7),(44005,.vote 2 3),(34918,.vote 3 4),(4965,.vote 6 7),(5120,.both 3 4)],0x10000000adcc2380100000009b7cee801000000079f7958010000000717c6480100000005f163c801000000056e5d98010000000514f938010000000477bda801000000099f82980100000006c1aed40100000005872d2801000000044cb15801000000067a88600100000003da7fc001000000062470ec0100000003af73700100000004184e680100000001d7b9b80100000003123b6401000000013a7bd00100000003123b6401000000013a7bd001000000013a808001000000000000000,0x2080004420300c0380000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,23,63],⟨[0,1],[]⟩⟩,[(5155,.height 6),(5155,.height 7),(40728,.vote 2 3),(48963,.vote 3 4)],0x10000000ad4bb560100000009adc2a4010000000886c9f201000000075fd14001000000075b478421000000063178bcc10000000638d88e010000000511dfdc0100000005c2db7a01000000049be2c80100000004fe35ae0100000003d73cfc01000000065657d3010000000408666f0100000003d73cfc0100000002e16dbd01000000024df1640100000001ba750b0100000001ba750b010000000126f8b2010000000126f8b201000000000000000,0x800002100000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,23,87],⟨[0,1],[]⟩⟩,[(17500,.height 7),(19084,.vote 2 3),(31516,.vote 3 4),(8440,.both 3 4),(7820,.successor 4),(8440,.both 5 6),(7199,.successor 6)],0x100000011e75f8e0100000010f5ec21010000000c4a0c86810000000c4a167c8100000009b924ba410000000a2027a681000000083d31db81000000083d36d6810000000d9a2038010000000b46c147010000000712de850100000006ef622501000000083d36d681000000043057308100000006ef622501000000032d17f401000000098773ce010000000568d4b9410000000568d4b941000000024d6d8e010000000510178f8100000002066fd30100000002066fd301000000000000000,0xc0901020000,5⟩,
  ⟨⟨[0,0,1,1,3,7,23,95],⟨[0,1],[]⟩⟩,[(16734,.height 7),(13457,.vote 2 3),(50301,.vote 3 4),(3490,.successor 4),(9754,.both 5 6),(6263,.successor 6)],0x10000000f5c95fa410000000de1ac06410000000c8e0524a10000000b1dcef9f10000000cd39013410000000b8a92e2410000000ac2dfd641000000095c78c16100000009fb2ef811000000095c7a5751000000086bcfabc100000007cd1b0b01000000070552272100000004ae39032100000004ae3bc8d10000000382abd94100000007cd2d846100000005d9e1fd510000000382bbaf01000000025727ca010000000257269a41000000000000000,0x1804040200000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,23,119],⟨[0,1],[]⟩⟩,[(17806,.height 7),(23382,.vote 2 3),(38054,.vote 3 4),(3714,.successor 1),(10379,.both 3 4),(6665,.successor 4)],0x100000011fa4899d100000011517248b10000000d952da1210000000c566b5af100000009d7fa90610000000898ae7fa1000000089a249941000000075b646d310000000f1c6e0fc10000000b140d64610000000757c37b810000000619045c810000000c5db9d2a1000000068e2e98e1000000094b4cd9d1000000047aed48010000000b083ca8d100000005f84d1e01000000081683155100000003fade1401000000027d8ac9e1000000000000000,0x100104020000,5⟩,
  ⟨⟨[0,0,1,1,3,7,23,127],⟨[0,1],[]⟩⟩,[(18400,.height 7),(24847,.vote 2 3),(56752,.vote 3 4)],0x100000014904840010000001281daa00100000010736d00010000000e64ff60010000000e64ff60010000000c5691c0010000000c5691c0010000000a482420010000000e64ff60010000000a482420010000000a482420010000000839b680010000000c5691c0010000000839b680010000000839b68001000000062b48e0010000000839b68001000000062b48e001000000062b48e001000000041cdb4001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,27,2],⟨[0,1],[]⟩⟩,[(15721,.height 7),(42587,.vote 2 3),(25910,.vote 6 7),(55,.nested 2 3),(51,.both 3 4),(24,.successor 4),(728,.wait 5 6 5),(9661,.nested 6 7),(5264,.slope 5 6)],0x10000000ea86c6f810000000ca2d5f8e100000009f30bdf11000000089285a3310000000927d16f3100000007ab6c71210000000802da9571000000068a6146a10000000a9aa22f81000000068a52a0a100000005a337db41000000048230160100000006c5d814b1000000056b169521000000056b07ef2100000004104841810000000483ea0d410000000362e91281000000015ac1880100000007e2a3bb01000000068a6e086100000003d4df3ab100000003278f7961000000027a1ba221000000052f9b0301000000027a0cfc2100000001ccbba781000000011f4b358100000002b5937cb1000000020832c1210000000208241b21000000015ac5318100000002082f6181000000015ac5ba01000000000000000,0xc00600000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,3,7,27,3],⟨[0,1],[]⟩⟩,[(8746,.height 7),(40625,.vote 2 3),(40072,.vote 3 4),(2076,.vote 6 7),(568,.both 5 6),(7913,.nested 6 7)],0x10000000993bfe2c100000008d21f678100000006b952cb41000000066c79e60100000004dd673681000000041bc6bb4100000004c4df8f41000000040470d981000000066a165b01000000040470d98100000002ea25c00100000002d19e18c100000005ddb8e741000000039893b5c1000000039893b5c1000000027732e28100000000821cb3810000000067318141000000002faa260100000007e6fe3c4100000005b102e0c100000003841d0c410000000378a3fa4100000005ae9f55c10000000378a3fa41000000026a512401000000025da64c810000000536e5624100000003216a56c100000003216a56c10000000217de96810000000031f23d810000000022e3db01000000000000000,0x1f01fc000000000000000000000,12⟩,
  ⟨⟨[0,0,1,1,3,7,27,5],⟨[0,1],[]⟩⟩,[(734,.height 5),(6831,.height 7),(30841,.vote 2 3),(34264,.vote 3 4),(22588,.vote 6 7),(3406,.wait 6 7 7),(1336,.slope 5 6)],0x10000000780ea5d0100000006a87aa601000000062a3aa3a10000000548a6f66100000004d6960ee100000003fe2657e1000000046713492100000003857f9be100000005365f09e100000003857f9be10000000325b6a0e100000002a3ebeea10000000416078ac100000002c952744100000002c95274410000000222f7e9010000000233f4fae1000000019fe25c2100000000d642d2810000000277b6c00100000001f765a10100000001911d8c01000000011aab4801000000011aab480100000000a439040100000001281daa0100000000b1ab660100000000b1ab660100000000767244010000000076724401000000000000000,0x8200181c00000180040000000000e001c01c1c1c1018000000300408000001000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,27,7],⟨[0,1],[]⟩⟩,[(712,.height 5),(3692,.height 6),(4002,.height 7),(32705,.vote 2 3),(35457,.vote 3 4),(21942,.vote 6 7),(1490,.slope 5 6)],0x1000000081e79d801000000072dfa760100000006899580010000000599161e01000000055a163001000000046996ce0100000004a896bc0100000003b8175a010000000599161e0100000003b8175a010000000379176c0100000002c797f801000000045c7c500100000002f97d680100000002f97d68010000000247fdf401000000026d3e160100000001bbbea20100000000e4ff0c0100000002177f67010000000122da02010000000122da020100000000a4da2601000000013affa60100000000bcffca0100000000bcffca01000000007dffdc01000000007dffdc01000000000000000,0x10400307000000600080000006001c07030704030000001800810000020000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,27,9],⟨[0,1],[]⟩⟩,[(14195,.height 7),(56926,.vote 2 3),(1531,.vote 4 5),(13153,.vote 6 7),(8735,.nested 6 7),(5459,.slope 5 6)],0x10000000b596791c100000009c34848c1000000086ba3430100000006b646d8610000000856ca5901000000068230ccc10000000752788081000000057ddef441000000082d28ffc10000000500ea6dc100000004ad97408100000003a9456801000000057de55ce100000004e1ac61c10000000464b7db4100000003a941be8100000004114eb501000000030cfcdc8100000001386c780100000003a92f6f010000000270cc1ec1000000030d00860100000001d49d35c1000000013868ce81000000009c39e58100000001d49d35c1000000013868ce8100000001d48cbb0100000001385dd201000000000000000,0x1800c044300200c01800408300000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,27,11],⟨[0,1],[]⟩⟩,[(9443,.height 7),(36175,.vote 2 3),(30969,.vote 3 4),(14957,.vote 6 7),(56,.nested 2 3),(35,.successor 4),(952,.both 5 6),(5159,.nested 6 7),(2255,.slope 5 6)],0x1000000091d2b75c1000000081067bfc1000000077bd28841000000069126f42100000006115de00100000005271957410000000562b1a641000000047c6e4d0100000006468d5a81000000042b6bc68100000003f107158100000003465c3fc100000004e1b38041000000037e137641000000032d10efc100000002a5c2ab8100000002c777f501000000021ccd884100000000f521e801000000020932b6c100000001ab706dc1000000014db1690100000000efef548100000001193eb24100000000bb7edb81000000011944308100000000bb828501000000000000000,0x400040010020404018002000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,3,7,27,13],⟨[0,1],[]⟩⟩,[(239,.height 5),(1940,.height 6),(3358,.height 7),(12706,.vote 1 2),(37490,.vote 2 3),(27928,.vote 3 4),(1491,.vote 4 5),(13999,.vote 6 7),(850,.slope 5 6)],0x100000005b67f6a0100000005181537010000000479ab040100000003db40d10100000003bc116b01000000031da73801000000033cd69e01000000029e6c6b0100000003db40d101000000029e6c6b01000000027f3d05010000000200023801000000033c701401000000023debd401000000023debd40100000001bea9b40100000001bc008d01000000013cc5c00100000000c025740100000000be161c01000000007fbea3010000000041672a01000000005d8e3201000000003e5ecc01000000003e502601000000000000000,0x2006000182004603000603003c001c1c0700807003030300c006000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,27,15],⟨[0,1],[]⟩⟩,[(704,.height 5),(974,.height 6),(3320,.height 7),(13205,.vote 1 2),(35814,.vote 2 3),(28872,.vote 3 4),(2850,.vote 4 5),(14127,.vote 6 7),(135,.slope 5 6)],0x10000000582a09b0100000004f3a229010000000464a3b70100000003d5a5450100000003bda44001000000032ea5ce010000000346a6d30100000002b7a8610100000003cfec6d0100000002b7a86101000000029fa75c010000000228a9ef010000000310ebf1010000000222f117010000000222f1170100000001abf3aa010000000194fa5101000000011dfce40100000000bdf8d00100000000acb84f01000000006e5d2c810000000048030f010000000030020a010000000030020a01000000000000000,0x1000060801c06000c060000660803060e0c1827004000c01838180300018000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,27,19],⟨[0,1],[]⟩⟩,[(271,.height 5),(13621,.height 7),(27697,.vote 2 3),(34111,.vote 3 4),(3682,.vote 6 7),(3763,.nested 2 3),(3505,.both 3 4),(8299,.nested 6 7),(5051,.slope 5 6)],0x10000000ac4bab7a10000000960ee9f8100000007c4ccd4b100000006b1bcb621000000089e406c310000000747b0ab510000000572791d110000000450ab4ce1000000098a56fbb100000005812e9f6100000006826ac88100000003b864418100000004c22deb210000000391a37de100000004c226d06100000003919ff081000000053119a24100000002f9517601000000013086fc01000000055dd39c0100000001ef99ab6100000002f3eb03c100000000bf12cb8100000001c8d55a61000000013091f88100000002d5f11081000000013086fc01000000000000000,0xc8830084400000400000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27,23],⟨[0,1],[]⟩⟩,[(77,.height 5),(8140,.height 6),(4109,.height 7),(37971,.vote 2 3),(41922,.vote 3 4),(3749,.vote 6 7),(4032,.slope 5 6)],0x10000000b052b3d0100000009a484eb01000000084ee9bf0100000006ee436d010000000678bb89010000000518153701000000058d9d1b01000000042cf6c90100000006cf55f201000000042cf6c90100000003b76ee50100000002cc507701000000058291f50100000003ac63bf0100000003ac63bf0100000002c14ca4010000000336ea8101000000024bcc130100000000eb1e6e01000000016b9b7f010000000080846401000000016097ac0100000000eb0fc80100000000eb1e6e01000000000000000,0x60040208210000800000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27,27],⟨[0,1],[]⟩⟩,[(1127,.height 5),(8938,.height 7),(34927,.vote 2 3),(42999,.vote 3 4),(4198,.vote 6 7),(5154,.nested 6 7),(2658,.slope 5 6)],0x100000008ff98758100000007dfa232810000000774278c81000000064224ed0100000005fa11634100000004da1b20410000000545dbf7010000000425e5b4010000000665d23a010000000425e5b40100000003df021ec1000000032accb281000000047fbf698100000003186739810000000318673981000000028998630100000002d1d87b01000000021d60878100000000d885b0010000000179c4fc01000000010d7ad10100000000d88d03010000000144de810100000000d8945601000000000000000,0x1c000000c8220800002000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27,31],⟨[0,1],[]⟩⟩,[(1885,.height 5),(3130,.height 6),(5105,.height 7),(37280,.vote 2 3),(42707,.vote 3 4),(9270,.vote 6 7),(622,.slope 5 6)],0x100000009eb4d090100000008c9c3f101000000081fc5e00100000006f2487a81000000072765e4010000000605dccc01000000064d9df001000000052c14d8010000000716256301000000052c14d80100000004e453b401000000040a8bc001000000056528a90100000003b18a1b0100000003b18a1b0100000002d7bad40100000002fa3bd601000000022073e20100000001241c4601000000013a363b81000000008f824801000000008f73a201000000000000000,0x18200000090080800002000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27,39],⟨[0,1],[]⟩⟩,[(2447,.height 6),(2447,.height 7),(12213,.vote 1 2),(32177,.vote 2 3),(34596,.vote 3 4),(16122,.vote 4 5)],0x100000005322ce70100000004a6282d01000000041a237301000000038e1eb90100000003481c5c0100000002bc17a201000000030219ff010000000276154501000000030219ff01000000025ebf2601000000023012e80100000001d2ba6c01000000025314168100000001d2ba6c0100000001d2ba6c01000000015e0bd101000000011809740100000000d2071701000000008c04ba01000000015e0bd10100000000d207170100000000d2071701000000008c04ba01000000000000000,0x100204018206000800c44c422000000000000400000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,3,7,27,47],⟨[0,1],[]⟩⟩,[(942,.height 6),(3270,.height 7),(11368,.vote 1 2),(31007,.vote 2 3),(30242,.vote 3 4),(23172,.vote 4 5)],0x100000004dcb77601000000046435da0100000003ebb43e01000000037332a20100000003583f380100000002dfbd9c0100000002fab1060100000002822f6a010000000308f07c010000000217ed44010000000217ed4401000000019f6ba80100000001ba5f12010000000141dd7601000000019f6ba8010000000126ea0c01000000017638c8010000000118aa960100000000bb1c64010000000050da3e010000000035e6d401000000000000000,0x420108002818400200000008000000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,27,55],⟨[0,1],[]⟩⟩,[(5557,.height 6),(5557,.height 7),(40921,.vote 2 3),(44159,.vote 3 4),(3805,.vote 6 7)],0x10000000bccc0fd010000000a8ec79f010000000950ce41010000000812d4e3010000000773d834010000000635ded60100000006d4db85010000000596e227010000000812d4e3010000000596e2270100000004f7e578010000000458e8c9010000000773d8340100000004f7e5780100000004f7e5780100000003b9ec1a01000000027bf2bc0100000001dcf60d01000000013df95e0100000001dcf60d01000000013df95e01000000000000000,0x800020002000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27,63],⟨[0,1],[]⟩⟩,[(3575,.height 6),(3575,.height 7),(11555,.vote 1 2),(35079,.vote 2 3),(42651,.vote 3 4),(3565,.vote 6 7)],0x10000000797598f0100000006cac9650100000005fe393b010000000531a9110100000004cb60fc0100000003fed0d201000000046518e701000000039888bd010000000531a91101000000039888bd01000000033240a80100000002cbf8930100000004cb60fc01000000033240a801000000033240a8010000000265b07e0100000001992054010000000132d83f0100000000cc902a0100000000cc902a01000000000000000,0x84400008400040000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27,91],⟨[0,1],[]⟩⟩,[(13945,.height 7),(43643,.vote 2 3),(35270,.vote 3 4),(112,.nested 2 3),(104,.both 3 4),(48,.successor 4),(1489,.wait 5 6 5),(5389,.slope 5 6)],0x10000000bbc13c2e10000000a2fb824e100000009dfba84810000000839ba2a7100000007f26582610000000663fd27e100000007218fa3e1000000059b27a341000000089e290361000000059b27a34100000004d2684fe10000000409953961000000057afc0b0100000003e965170100000003e96517010000000320999d010000000709dcdde100000005db5deb31000000031df07601000000025a59abe100000001918ddfc1000000000000000,0x4000000000100000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27,95],⟨[0,1],[]⟩⟩,[(13194,.height 7),(41193,.vote 2 3),(39143,.vote 3 4),(2713,.wait 5 6 5),(3757,.slope 5 6)],0x10000000b2892cee100000009af1710e1000000096c8c1a8100000007dcb4eb3100000009076a737100000007941ed2f10000000780027331000000060dce9211000000082e56f8e1000000060dce9211000000062ab9c7f100000004930ecea1000000053b5bfa0100000003ba9be20100000003ba9be20100000002fa3bd60100000007bbfdd3510000000590ae403100000002f2f77c010000000180c71dc1000000000000000,0x2040000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,27,127],⟨[0,1],[]⟩⟩,[(13779,.height 7),(44695,.vote 2 3),(41525,.vote 3 4)],0x10000000f66341a010000000ddbfbb1010000000c51c348010000000ac78adf010000000ac78adf01000000093d527601000000093d52760100000007b31a0d010000000ac78adf0100000007b31a0d0100000007b31a0d010000000628e1a401000000093d5276010000000628e1a4010000000628e1a401000000049ea93b010000000628e1a401000000049ea93b01000000031470d201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,31,2],⟨[0,1],[]⟩⟩,[(14185,.height 7),(10368,.vote 2 3),(39729,.vote 3 4),(21963,.vote 6 7),(4582,.wait 5 6 5),(8597,.nested 6 7),(576,.slope 5 6)],0x10000000ed82056010000000d04ccb7410000000b9c0be9810000000a4df2c9a10000000adcbe75a1000000099f8bc8e10000000919a96e8100000007cd9cda810000000a854a1dc100000007cd9cda8100000007dc92f68100000006158b3b01000000077e85f7c100000004ff035e4100000004ff035e4100000003bf421181000000031f5adb21000000013fbf780100000007f983420100000006c60f5f41000000054ef4e9a100000005406da4e1000000040e5e728100000005864c3dc1000000040e5e7281000000041d548e8100000002f62c8f01000000031f67d3c100000001dfa4b24100000001dfa4b241000000013fc32181000000013fbc6a81000000000000000,0x20000400000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,3,7,31,3],⟨[0,1],[]⟩⟩,[(13249,.height 7),(13644,.vote 2 3),(39204,.vote 3 4),(21019,.vote 6 7),(3892,.wait 5 6 5),(8041,.nested 6 7),(951,.slope 5 6)],0x10000000d65c2b2c10000000c2437a2810000000ad3dca081000000099a9506c10000000a0c4886c100000008e2ca4121000000086924a20100000007320b6b4100000009d031d90100000007320b6b4100000007382611e1000000058e05d5a100000006fc0f87c100000004a809be4100000004a809be41000000037e06d98100000002e903ee41000000012a011001000000065232528100000004f290c6c100000004cfc6892100000003b4083b4100000005282d990100000003b4083b4100000003ba22e1e100000002a5032da100000002e90bcfc100000001bf07164100000001bf071641000000012a04b981000000012a021501000000000000000,0x20001000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,31,5],⟨[0,1],[]⟩⟩,[(7178,.height 7),(32372,.vote 2 3),(34152,.vote 3 4),(19276,.vote 6 7),(249,.wait 5 6 5),(4329,.nested 6 7),(2445,.slope 5 6)],0x100000007145e3b61000000064700fd6100000005bbadd9f100000004d15b2bd100000004723d0b51000000039547f92100000003e306187100000002f75d4891000000049217c49100000002f75d489100000002b819e151000000020a5e56f100000003bf478fc10000000280c6b2410000000280c6b24100000001e1864381000000018e2306b100000000a305660100000002dff7a701000000024727abe100000001aa554b8100000001102f2ea100000001102f2ea10000000074b2f0010000000184b4aac100000000e939334100000000e9393341000000009b7b7781000000009b7d05c1000000000000000,0xc00060e0003000000000003800e00e060608080000060000000010000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,31,7],⟨[0,1],[]⟩⟩,[(7434,.height 7),(32199,.vote 2 3),(36715,.vote 3 4),(16694,.vote 6 7),(432,.both 5 6),(4292,.nested 6 7),(2235,.slope 5 6)],0x1000000076a798d010000000695c94f01000000059e4c1f0100000005286e370100000004bf12bb0100000003e51dea0100000003f4eba301000000033fd6d70100000004e9375301000000033fd6d70100000003009ff301000000024c73b60100000003f81d230100000002a9f2430100000002a9f243010000000203c5620100000001a1c35d0100000000b3c96401000000025f9fe001000000012ad1e401000000012ad1e40100000000915375010000000182dc450100000000e87ac90100000000e87ac901000000009c329a01000000009a6c8001000000000000000,0x182003018204100200000001c001c0c138183820000800000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,31,9],⟨[0,1],[]⟩⟩,[(11968,.height 7),(1580,.vote 1 2),(58277,.vote 2 3),(19064,.vote 6 7),(5606,.nested 6 7),(3504,.slope 5 6)],0x10000000a515e2f8100000008faf5ef8100000007cca69401000000066231e1c1000000087225858100000006c6701d0100000006c6701d010000000547eef88100000007a48daf8100000004f7bd2f810000000547eef88100000003c96dd4010000000570cf72c100000004bacc9981000000046a9ad08100000003a08b850100000002c1abdb01000000016c095c0100000002eae2648100000001f531aa0100000001f531aa01000000012cb53381000000012cb53381000000006438bd01000000012cb5338100000000c878cd0100000000c8802001000000000000000,0x3200302c0b01800c01c01c0100600c018000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,3,7,31,11],⟨[0,1],[]⟩⟩,[(6254,.height 7),(8774,.vote 1 2),(36907,.vote 2 3),(29617,.vote 3 4),(13431,.vote 6 7),(5,.successor 4),(144,.both 5 6),(3086,.nested 6 7),(1782,.slope 5 6)],0x1000000062fa70c81000000057cde018100000004ccd0bf8100000004314c240100000004f85f41810000000393188d010000000366f56b8100000002ca8c8801000000040366dd01000000029dd4c70100000002c95f020100000002011e5e81000000036359a181000000026b69f381000000023eb2328100000001d963c101000000016d1bb98100000000b5464001000000012a40418100000000bc575c8100000000bb29d681000000004d8c530100000000a63a5381000000006ed74101000000006ecfee01000000000000000,0x20060000c0018080c00303018000c00c18080200300000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,31,13],⟨[0,1],[]⟩⟩,[(4009,.height 7),(12642,.vote 1 2),(35417,.vote 2 3),(29925,.vote 3 4),(752,.vote 4 5),(15710,.vote 6 7),(950,.nested 6 7),(594,.slope 5 6)],0x1000000044803d58100000003d5510a81000000036603ffc100000002efeb74810000000355073e8100000002730768c10000000284042a01000000020a85de8100000002e254738100000001fceedd8100000001fceedd81000000019107930100000002abf11c8100000001e888b28100000001daf1b181000000018008fd0100000000f303ea0100000000af0992010000000054ea48010000000032f0c5810000000010f743010000000032f0c5810000000021f5d9010000000021fd2c01000000000000000,0x200808404070401e283800439070008007c200f09c1f190f00470081e005e29e24700038040800180000000000000000000000000000,11⟩,
  ⟨⟨[0,0,1,1,3,7,31,15],⟨[0,1],[]⟩⟩,[(4160,.height 7),(13631,.vote 1 2),(34850,.vote 2 3),(30277,.vote 3 4),(266,.vote 4 5),(16170,.vote 6 7),(397,.nested 6 7),(248,.slope 5 6)],0x10000000490e473410000000419dfb34100000003a0040581000000032bd63341000000039d2d17c100000002b08f0ea100000002b1fa8581000000023dccb34100000003262857c100000002381ed7c100000002381ed7c100000001c3f10581000000030f749341000000022f9be3410000000229ee07c100000001bcd89d8100000000f3b3b20100000000d752120100000000154eb64100000000071c118100000000154eb641000000000e347981000000000e30d001000000000000000,0x20805ffff0260600380bfff801c51bde7008ffffffff9ffffffe7fffff9fffff3ffff9ffff6f98071027000470982e1303040e0008c00801c011c07010108000000002f8008000e7ffc00100003fffffffffff7ff7ffffffffffbff7fffffffffdff7fffffffff7fbffffffffdfeffffffffdfdfffffffefefffffffdfdffffffefdffffffbeffffff7dfffffbdffffef7fffeeffff6fffebffebffffffdc01fffe7ff3fbf60000000,56⟩,
  ⟨⟨[0,0,1,1,3,7,31,19],⟨[0,1],[]⟩⟩,[(438,.height 5),(12016,.height 7),(31303,.vote 2 3),(36884,.vote 3 4),(2345,.vote 6 7),(2815,.nested 2 3),(2622,.both 3 4),(7260,.nested 6 7),(4319,.slope 5 6)],0x100000009c2926c81000000087d6c068100000007376192a1000000062ea05bc1000000079bb0afc1000000066b7c93010000000504ce47e100000003f1061041000000082076958100000004d80da8e100000005c2f96241000000034ba4e6810000000457ac64c1000000032a44b74100000004114c4fe1000000030cfcdc8100000002a86c3b81000000011023f80100000004c0847a0100000001d6d9d8c100000002a0362e8100000000c6b2b301000000019831cec1000000011023f8010000000110329e01000000000000000,0x118100041040800000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,3,7,31,23],⟨[0,1],[]⟩⟩,[(341,.height 5),(9633,.height 7),(36918,.vote 2 3),(40807,.vote 3 4),(3010,.vote 6 7),(5823,.nested 6 7),(3469,.slope 5 6)],0x100000008eadc3b4100000007cd807941000000070a94924100000005ed38d04100000005ed38d04100000004cfdd0e4100000004cfdd0e4100000003b2814c4100000005fbd952010000000405cdc2c100000003b2814c4100000002becbc58100000004756d33410000000314b83b41000000036804b1c1000000028e03fa810000000221065e0100000000da028c010000000177c61ec1000000009dc567810000000146fe53c100000000d9fee28100000000da028c01000000000000000,0x4604100410444400000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,31,27],⟨[0,1],[]⟩⟩,[(1880,.height 5),(7242,.height 7),(35280,.vote 2 3),(41517,.vote 3 4),(11139,.vote 6 7),(2389,.nested 6 7),(553,.slope 5 6)],0x100000008f793d8c100000007f29852c10000000761a081c100000006510b034100000006e115055100000005e10508c100000005d3e6450100000004ceeabf010000000673d8ecc100000004ceeabf0100000004fc3ceb4100000003e62b018100000004e3a5c0c10000000364e65ac10000000364e65ac100000002b69d0b81000000020922a5010000000115b0de0100000001bfbb7221000000013481f761000000008b3b4f81000000008b37a601000000000000000,0x30000004220808200800020000000,7⟩,
  ⟨⟨[0,0,1,1,3,7,31,31],⟨[0,1],[]⟩⟩,[(428,.height 5),(5407,.height 7),(9420,.vote 1 2),(34552,.vote 2 3),(38244,.vote 3 4),(9056,.vote 6 7),(1913,.nested 6 7),(982,.slope 5 6)],0x100000005ea600dc100000005436f3cc100000004c99cb6c10000000422abe5c100000004c99cb6c1000000037bbb14c1000000037bbb14c100000002d4ca43c10000000422abe5c100000002d4ca43c100000002d4ca43c1000000023b884181000000034e9cc9c100000002516973c100000002516973c100000001e07e9781000000015ec2ec0100000000c7eda401000000006585fd810000000050a34f810000000050ae4c01000000000000000,0x1841040804210830820c0020010020000000000,8⟩,
  ⟨⟨[0,0,1,1,3,7,31,39],⟨[0,1],[]⟩⟩,[(929,.height 6),(2768,.height 7),(12142,.vote 1 2),(31745,.vote 2 3),(32118,.vote 3 4),(20298,.vote 4 5)],0x1000000043bc1680100000003d1fbc501000000036836220100000002fe707f0100000003193315010000000294aadc010000000294aadc01000000022ae5390100000001f6d32501000000018d0d820100000001dbe22c0100000001721c89010000000158704501000000012347df01000000012347df0100000001086e178100000000ed945001000000009e62e0010000000084e4ff01000000004fbc9901000000004fbc99010000000035286601000000000000000,0x7fc80040b4800800d2830000021801a516cb0c40000000000004000000000400000000000000,13⟩,
  ⟨⟨[0,0,1,1,3,7,31,47],⟨[0,1],[2]⟩⟩,[(22123,.vote 1 2),(26188,.vote 2 3),(28909,.vote 3 4),(18097,.vote 4 5),(45,.late 2 7),(3151,.late 2 8),(1488,.slope 6 7)],0x100000003153de60100000002b9cdb20100000001fc1c99010000000202ed4a0100000001d1ccd78100000001a77d160100000001765ca381000000014c0ce20100000001a77d160100000000f09cae0100000000f09cae0100000000952c7a0100000000c10881010000000065984d0100000000952c7a010000000039bc4601000000008ebc8701000000005f285a0100000000839415010000000057b80e01000000000000000,0x1006016800000000001000c02e9618200000000400000000000000208040420000000000000000002,9⟩,
  ⟨⟨[0,0,1,1,3,7,31,47],⟨[0,1,2],[3]⟩⟩,[(21330,.vote 1 2),(26754,.vote 2 3),(28957,.vote 3 4),(18355,.vote 4 5),(42,.late 3 7),(3153,.late 3 8),(1408,.slope 6 7)],0x100000002c03da50100000002029bbdc100000002096be30100000001d84f5fe100000001ae030201000000017ce67ee100000001529a210100000001ae03020100000000f731400100000000f7314001000000009bc85f0100000000c5447d010000000069db9c01000000009bc85f0100000000405f7e010000000095c649010000000063d98601000000007c745a010000000052f83c01000000000000000,0x200693000000000003000300b4a1820000000040000000000,9⟩,
  ⟨⟨[0,0,1,1,3,7,31,47],⟨[0,1,2,3],[5]⟩⟩,[(40817,.vote 2 3),(35877,.vote 3 4),(10950,.vote 4 5),(3571,.vote 6 7),(4393,.late 5 7),(4393,.late 5 8)],0x1000000075d4565010000000661e6cf01000000059752abe100000004bdb771110000000566883901000000046b29a30100000005dad96241000000046b29a30100000003e41c3641000000036fcb0d01000000059da9fe0100000003ed7a580100000003ed7a580100000002f21bc20100000001790de10100000000fb5e960100000001790de10100000000fb5e9601000000000000000,0x100000020208000,6⟩,
  ⟨⟨[0,0,1,1,3,7,31,47],⟨[0,1,2,3,5],[]⟩⟩,[(2887,.height 6),(2887,.height 7),(38015,.vote 2 3),(35407,.vote 3 4),(20804,.vote 4 5)],0x10000000431c541010000000431c54101000000038c933701000000038c93370100000002e7612d01000000042140400100000002d6dc2c0100000002cbd8d6010000000226a6cc0100000002e7612d010000000226a6cc0100000002422f2301000000019cfd190100000000f7cb0f0100000000a5320a0100000000f7cb0f0100000000a5320a01000000000000000,0x10d0210002,7⟩,
  ⟨⟨[0,0,1,1,3,7,31,55],⟨[0,1],[]⟩⟩,[(3925,.height 6),(3925,.height 7),(8092,.vote 1 2),(38620,.vote 2 3),(42314,.vote 3 4),(3124,.vote 6 7)],0x100000008559b9d010000000775047f0100000006946d610100000005b3d6430100000006946d610100000004d33f250100000004d33f250100000003f2a8070100000005b3d6430100000003f2a8070100000003f2a80701000000031210e90100000005438ab40100000003825c780100000003825c780100000002a1c55a010000000150e2ad0100000000e0971e010000000150e2ad0100000000e0971e01000000000000000,0x10000c20004000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,3,7,31,63],⟨[0,1],[2]⟩⟩,[(23321,.vote 1 2),(29344,.vote 2 3),(37003,.vote 3 4),(2807,.vote 6 7),(3762,.late 2 7),(3762,.late 2 8)],0x100000007fd0082010000000725bd160100000005672ae7010000000577363e0100000005dad24881000000049ff2d201000000042c4b708100000003c8af66010000000577363e0100000003c8af660100000003c8af660100000002f16bfa01000000050b948801000000035d0db001000000035d0db0010000000285ca44010000000142e5220100000000d7436c0100000000d7436c01000000000000000,0x4000004000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,31,63],⟨[0,1,2],[3]⟩⟩,[(22277,.vote 1 2),(30220,.vote 2 3),(37409,.vote 3 4),(2812,.vote 6 7),(3641,.late 3 7),(3641,.late 3 8)],0x100000006eae32b01000000053aae0381000000054a353f0100000005aa9d1c410000000479de49010000000409ef304100000003a9875301000000054a353f0100000003a987530100000003a987530100000002d9305d0100000004e209c40100000003415bd80100000003415bd801000000027104e201000000013882710100000000d056f60100000000d056f601000000000000000,0x200000800,6⟩,
  ⟨⟨[0,0,1,1,3,7,31,63],⟨[0,1,2,3],[5]⟩⟩,[(36541,.vote 2 3),(38945,.vote 3 4),(6481,.vote 6 7),(5592,.nested 2 3),(6220,.late 5 7),(6220,.late 5 8)],0x100000008dd5d080100000007c97244010000000a428d008100000008aa739bc100000007a5830c01000000064199c401000000075a38a70100000005019fb40100000007125a370100000004ddb07c0100000007177da001000000058fa52001000000044fab1001000000042bbbd8010000000215ddec010000000163e948010000000163e94801000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,1,3,7,31,63],⟨[0,1,2,3,5],[]⟩⟩,[(4458,.height 6),(4458,.height 7),(39476,.vote 2 3),(43444,.vote 3 4),(5193,.vote 6 7),(2971,.nested 2 3)],0x100000005d013440100000007b8d4b9c100000006849dd521000000057afd0a01000000047be64e0100000005fa93648100000003d1e5cc01000000055066f081000000037ccf9201000000055087e60100000003fc5af00100000003525a6e0100000002fd443401000000017ea21a0100000000ff16bc0100000000ff16bc01000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,1,3,7,31,95],⟨[0,1],[]⟩⟩,[(9685,.height 7),(39845,.vote 2 3),(45706,.vote 3 4),(1681,.wait 5 6 5),(3082,.slope 5 6)],0x1000000082e0f2ee10000000718f81fe100000006e8801c8100000005c1f6303100000006738547c1000000055dadbe71000000055fef2d61000000044f5afc4100000005ff5483e1000000044f5afc4100000004465540810000000335c10f6100000003d530150100000002bb8c790100000002bb8c7901000000022ebaab010000000414adf2b1000000022a2e1e010000000119903dc1000000000000000,0x4000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,31,127],⟨[0,1],[]⟩⟩,[(10320,.height 7),(37537,.vote 2 3),(52143,.vote 3 4)],0x10000000b889360010000000a61517001000000093a0f80010000000812cd90010000000812cd900100000006eb8ba00100000006eb8ba00100000005c449b0010000000812cd900100000005c449b00100000005c449b001000000049d07c00100000006eb8ba001000000049d07c001000000049d07c0010000000375c5d0010000000375c5d001000000024e83e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,39],⟨[0,1],[]⟩⟩,[(8324,.height 6),(31835,.vote 2 3),(26736,.vote 3 4),(19745,.vote 4 5),(1434,.successor 2),(3323,.both 3 4),(6190,.both 4 5),(2413,.successor 5)],0x100000008804f4ba100000007d62d6ee100000004a5b73f510000000571d5f8610000000417aed0b10000000373949a01000000030d7dc571000000030d7f0521000000043fb723010000000301da52b100000001db5ba36100000001754691c100000004a4161ce100000002a5dcd0c100000002a5efc45100000001523aea0100000002643d2d2100000000cc0f56a100000000cc1e7fe1000000000000000,0x8300d98200000,7⟩,
  ⟨⟨[0,0,1,1,3,7,47],⟨[0,1],[]⟩⟩,[(7458,.height 6),(32387,.vote 2 3),(27922,.vote 3 4),(23539,.vote 4 5),(1556,.successor 2),(4347,.both 4 5),(2792,.successor 5)],0x10000000872607a5100000007d2a90f41000000053ef6f5c100000005bc97cd610000000524df34e1000000042c1ed1d100000003ed3fe1c100000003a68dcda100000003210b2bf100000002160474d100000002160d8ff1000000019083cde1000000042c08e9b1000000029b8342d100000001907c6a01000000010afd9c01000000010b04ffe1000000000000000,0x9001c600000,7⟩,
  ⟨⟨[0,0,1,1,3,7,55],⟨[0,1],[]⟩⟩,[(7749,.height 6),(35548,.vote 2 3),(25227,.vote 3 4),(24616,.vote 4 5),(986,.successor 1),(4213,.both 3 4),(1662,.successor 4)],0x1000000079871aa81000000071838cba100000005941b75310000000512b3c561000000041edd76c100000003a4f0cda1000000038e916311000000030d2ebf2100000005c0f796610000000402bbfe3100000002b89a1401000000020a738f0100000004273d736100000001e94d112100000002f6dc9821000000015c4d0a010000000102c9d621000000000000000,0x100414a0180004000,7⟩,
  ⟨⟨[0,0,1,1,3,7,63],⟨[0,1],[]⟩⟩,[(7522,.height 6),(27858,.vote 2 3),(34956,.vote 3 4),(29665,.vote 4 5)],0x100000008680fbc010000000790daf60100000006b9a6300100000005e2716a0100000005e2716a01000000050b3ca401000000050b3ca401000000043407de01000000050b3ca401000000035cd31801000000035cd3180100000002859e5201000000043407de0100000002859e520100000002859e520100000001ae698c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,9,2],⟨[0,1],[]⟩⟩,[(6338,.height 4),(8874,.height 5),(6338,.height 6),(336,.vote 1 2),(46594,.vote 2 3),(981,.vote 4 5),(22932,.vote 5 6),(5071,.nested 2 3),(2535,.successor 3)],0x10000000f7122de610000000d756220a10000000b430289810000000914f8df010000000d312234210000000aca3984410000000931162301000000073f7ce20100000009eab6e38100000005aaae8301000000071571072100000004400c0a010000000859ee7c6100000006600c90c100000004f5524a01000000038aa87e01000000038ab639a1000000016aa9cc01000000091126c86100000007cabaf0a100000004d4fb7b01000000068a3c204100000003b4d4640100000004f56499810000000220060501000000038ac88921000000016ab87201000000038ab639a1000000016aa9cc01000000016ab4c881000000000000000,0x180082006009801800000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,3,9,3],⟨[0,1],[]⟩⟩,[(6232,.height 4),(8724,.height 5),(6232,.height 6),(308,.vote 1 2),(47576,.vote 2 3),(673,.vote 4 5),(22777,.vote 5 6),(4985,.nested 2 3),(2493,.successor 3)],0x10000000f2ecf7fa10000000d3b9909610000000b062f3f8100000008e5ab7f010000000cdd74b1e10000000a8f3750c100000008f8e07d010000000713cccd0100000009c01d208100000005925ced0100000006f6dd44e1000000042dbc8a0100000008358be9210000000644a04d4100000004e017b801000000037b7ea801000000037b70ec61000000016499100100000007a934c96100000004b7e04f0100000006616c20c100000003984e250100000004e00568810000000216de4501000000037b5e9ce100000001648a6a01000000037b70ec61000000016499100100000001648e1381000000000000000,0x30010440c01300300000,6⟩,
  ⟨⟨[0,0,1,1,3,9,5],⟨[0,1],[]⟩⟩,[(4577,.height 4),(5245,.height 5),(4911,.height 6),(7491,.vote 1 2),(53129,.vote 2 3),(24312,.vote 5 6),(334,.slope 4 5)],0x10000000ab3d82581000000090e546e810000000869769f0100000006e3cd34010000000760614b0100000005f1a9e60100000006c3f2e801000000056528a90100000006960edc01000000046409e80100000003d788ab01000000034b076e0100000004f08b250100000003a8b2ec0100000003a8b2ec0100000002be86310100000001a583b7010000000119027a0100000004a9d1ad010000000398c5c6010000000388d8a00100000002a6a2780100000001a583b7010000000119027a0100000001a583b7010000000119027a01000000000000000,0x1c0030402000100000000,6⟩,
  ⟨⟨[0,0,1,1,3,9,7],⟨[0,1],[]⟩⟩,[(1561,.height 4),(7300,.height 5),(4430,.height 6),(9903,.vote 1 2),(54769,.vote 2 3),(19167,.vote 5 6),(2870,.slope 4 5)],0x100000009a7984581000000082b561481000000065185b181000000055401ca8100000005b28f1d0100000004a4f8388100000004d543808100000003d7bf998100000005f0eb780100000003f5f25001000000037734060100000002f875bc010000000474c69301000000034d0a910100000003774da8810000000279c9c181000000017c3ade0100000000fd7c9401000000025b886501000000015e047e01000000017c3ade0100000000fd7c940100000000fd8b3a01000000000000000,0x38003100c4108090030000000000,6⟩,
  ⟨⟨[0,0,1,1,3,9,9],⟨[0,1],[]⟩⟩,[(11560,.height 4),(11560,.height 5),(11560,.height 6),(48162,.vote 2 3),(5598,.vote 5 6),(11560,.nested 2 3)],0x10000001618037401000000128a7e8a010000000f26511f010000000c90d92f01000000169409f1010000001427e980010000000f26511f010000000c90d92f010000000d36372b010000000765e94f010000000d88e629010000000765e94f010000000f04c923010000000c98a8b201000000089ce520010000000675abd8010000000744615301000000029577f0010000000f04c923010000000c98a8b201000000089ce520010000000675abd8010000000744615301000000029577f0010000000994f21a01000000074461530100000003e033e801000000029577f001000000033ad5ec01000000000000000,0x60861000,6⟩,
  ⟨⟨[0,0,1,1,3,9,11],⟨[0,1],[]⟩⟩,[(10919,.height 4),(10919,.height 5),(10919,.height 6),(49156,.vote 2 3),(7168,.vote 5 6),(10919,.nested 2 3)],0x1000000152f163de100000011d40018210000000e9ff697010000000c2f2c4d0100000016ba5bd12100000013383906c10000000f3d5af2c10000000c2f2c4d010000000ccb5edf81000000074d97b9010000000cf732a921000000074d97b9010000000f67fcf3210000000be5da28c1000000088ac403010000000619f9b90100000006dd38f0210000000270ca4a010000000be5da28c10000000619f9b90100000006dd38f0210000000270ca4a0100000006dd38f0210000000270ca4a01000000030cfcdc81000000000000000,0x12861000,6⟩,
  ⟨⟨[0,0,1,1,3,9,13],⟨[0,1],[]⟩⟩,[(8396,.height 4),(8396,.height 5),(8396,.height 6),(57584,.vote 2 3),(8832,.vote 5 6),(8396,.nested 2 3)],0x1000000104dacb1810000000db917ce810000000b4289b00100000009621d6801000000108c3155010000000ebfc990010000000bcd5acc0100000009621d680100000009da387a0100000005a144d80100000009f83f3e8100000005a144d8010000000aca6e9e0100000008fe06d901000000064168f00100000004b10eb401000000052929c60100000001e06c4801000000064168f00100000004b10eb40100000001e06c480100000002d0a26c0100000001e06c4801000000000000000,0x4083010000,6⟩,
  ⟨⟨[0,0,1,1,3,9,15],⟨[0,1],[]⟩⟩,[(8279,.height 4),(8279,.height 5),(8279,.height 6),(58001,.vote 2 3),(8883,.vote 5 6),(8279,.nested 2 3)],0x100000010138378e10000000d882327210000000b1a5e7c010000000940a41201000000113b97fb210000000e9026bd010000000bb8474a010000000940a4120100000009b712ac81000000058d2f3e0100000009d4ae5321000000058d2f3e010000000b616da58100000008ddf29141000000067a0c730100000004a05209010000000516c0a38100000001d9ba6a0100000004a052090100000001d9ba6a0100000001d9ba6a01000000000000000,0x4083010000,6⟩,
  ⟨⟨[0,0,1,1,3,9,19],⟨[0,1],[]⟩⟩,[(10999,.height 5),(7856,.height 6),(8320,.vote 1 2),(53199,.vote 2 3),(10198,.vote 5 6),(6285,.nested 2 3),(3143,.successor 3)],0x10000000ec020d7c10000000d2b8ee58100000008c7ad460100000007e6ea36010000000ccefb8e4100000009a86643e1000000070618800100000006255570010000000c4acbd581000000070627260100000008c7a333e1000000054492600100000007f0d6cca100000005da6f3e4100000003830c400100000002a24930010000000463d3e3e100000001c1862001000000062576658100000002a257d6010000000463d3e3e100000001c186200100000001c189c981000000000000000,0x200803480400c00000,6⟩,
  ⟨⟨[0,0,1,1,3,9,23],⟨[0,1],[]⟩⟩,[(8123,.height 5),(8123,.height 6),(10520,.vote 1 2),(57660,.vote 2 3),(15575,.vote 5 6)],0x10000000d9e036f010000000bcd362d010000000914024a01000000082b9ba901000000089fcef98100000007433508010000000743350801000000065ace67010000000ae4cf8c010000000743350801000000065ace6701000000057267c601000000057267c60100000003a19a840100000003a19a840100000002b933e30100000002b933e30100000001d0cd420100000002b933e30100000001d0cd4201000000000000000,0x44084400000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,3,9,27],⟨[0,1],[]⟩⟩,[(15889,.height 5),(15889,.height 6),(52334,.vote 2 3),(15889,.nested 2 3)],0x100000016768992c1000000135b022d810000000dcfaf17510000000b5d5ce001000000166b2c35e100000014a495b2e10000000e34b418010000000bd696140100000010de95dc8100000008e0f08f0100000011503b7d4100000008e0f08f010000000f17ff59810000000d2b86f641000000071a5a0c010000000553c3890100000009fd0ea0e1000000038d2d060100000009fd0ea0e1000000038d2d06010000000470784781000000000000000,0x8180,6⟩,
  ⟨⟨[0,0,1,1,3,9,31],⟨[0,1],[]⟩⟩,[(13260,.height 5),(13260,.height 6),(60219,.vote 2 3),(13260,.nested 2 3)],0x100000012bf0d2101000000102726a2010000000b86ab1801000000097bfa800100000012b5912681000000113a3202810000000bdaf9200100000009e124f0010000000e1407d6010000000768dbb4010000000e33a519010000000768dbb4010000000c98a8b2010000000a8f05e08100000005ed7c900100000004721d6c0100000008268b460100000002f6be480100000002f6be4801000000000000000,0x806000,6⟩,
  ⟨⟨[0,0,1,1,3,9,41],⟨[0,1],[]⟩⟩,[(14483,.height 4),(26854,.height 6),(34970,.vote 2 3),(100,.successor 1),(13846,.nested 2 3),(7023,.successor 3),(2724,.both 4 5)],0x10000001bb131a16100000018471601210000001468b9fd81000000108a6b0cc10000001b8060ef010000001657f405210000001279934dc10000000e51452401000000108a6f3d4100000008cdc6e6410000000e514b6cc100000006dea0368100000017f1a04e81000000149be6ec410000000fac63fa410000000c56a7faa10000000c56ad374100000006009924010000000ce5196f8100000009abd657e100000005cd7a544100000003de53a48100000003de57d501000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,1,1,3,9,43],⟨[0,1],[]⟩⟩,[(14614,.height 4),(26775,.height 6),(35119,.vote 2 3),(13891,.nested 2 3),(7039,.successor 3),(2561,.both 4 5)],0x10000001bc458a2e100000018565390f10000001469fc8aa1000000109342a9710000001b85e348610000001665bc9e3100000012796597e10000000e56cdeb0100000010934a3a5100000008d0443fd10000000e56d9445100000006df9232a10000001b17afbd01000000149ec1f13100000011390bf1b10000000c550331810000000c550ca6a100000005fc13ea0100000009b3de0f2100000003e1883da100000003e18fce81000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,1,1,3,9,45],⟨[0,1],[]⟩⟩,[(11950,.height 4),(23334,.height 6),(58606,.vote 2 3),(209,.successor 1),(209,.successor 3),(5692,.both 4 5)],0x1000000176a4ffb610000001390c1f22100000014901a48810000001092abad4100000014de958f6100000010e1244d61000000124fbec2410000000e1e05ec010000000c95351dc10000000897c3dbc100000008e6372e6100000006990de18100000013cb1c62c10000000f8c0759410000000f236e78010000000b81ce806100000007d2c5f60100000005372ea40100000005fc2c89c100000003fd768f81000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,1,3,9,47],⟨[0,1],[]⟩⟩,[(1335,.height 4),(33528,.height 6),(48750,.vote 2 3),(581,.successor 3),(15806,.both 4 5)],0x100000018d5d8c871000000152244c2d100000015e59db5c10000001210caf22100000016bf60c9f100000012ea8febf100000013d9eef2410000000fe7c4b2010000000df980636100000009e23209610000000abbface7100000007d688f6c100000019841002e100000013e029fe210000001403a335110000000e7b3936710000000b3dbb3801000000077e7cd00100000004174a8ec1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,9,59],⟨[0,1],[]⟩⟩,[(44937,.height 6),(16546,.vote 2 3),(25678,.nested 2 3),(12839,.successor 3)],0x100000025116372810000002232b87f0100000017ea32b70100000013d96cba0100000023279aed010000001ed99c548100000014ce4f28010000001080508f810000001e21f282010000000fc8a6bd0100000019d3ef07810000000c3251f7010000002468fbe0010000001d2d0788810000001416a1ac010000000f10f941010000001585efd2c10000000a0b50d601000000072ca23901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,9,63],⟨[0,1],[]⟩⟩,[(36523,.height 6),(63477,.vote 2 3)],0x100000020a77388010000001c92851701000000187d96a6010000001468a83501000000187d96a6010000001468a835010000001468a835010000001053b9c401000000187d96a6010000001053b9c4010000001053b9c4010000000c3ecb53010000001468a835010000001053b9c4010000001053b9c4010000000c3ecb53010000000c3ecb53010000000829dce201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,11,2],⟨[0,1],[]⟩⟩,[(7070,.height 4),(16061,.height 6),(36411,.vote 2 3),(22543,.vote 5 6),(5950,.nested 2 3),(2975,.successor 3),(8623,.nested 5 6),(367,.slope 4 5)],0x1000000121eb835010000000fcaeed8410000000c78fa38c10000000a75c94e410000000ef0b76d110000000c5d8eb0c10000000a389bfd6100000008359e38a10000000ba308724100000006a650d8c1000000084fe758e100000004fcbeec81000000077b18e4810000000427f162810000000427fa8a4100000001a99b14010000000aa37e5b0100000009248288410000000578f812410000000760bd74c1000000040d9a86a100000005d169ac41000000027e4d26c10000000427e3a6e100000001a988c4810000000427e83ac100000001a98c6e0100000001a993c101000000000000000,0x10009002000,5⟩,
  ⟨⟨[0,0,1,1,3,11,3],⟨[0,1],[]⟩⟩,[(5348,.height 4),(16713,.height 6),(39424,.vote 2 3),(18523,.vote 5 6),(5751,.nested 2 3),(2876,.successor 3),(9524,.nested 5 6),(1841,.slope 4 5)],0x100000010fb7c3ce10000000f43da76210000000ba4d7b40100000009d57155010000000df362e7010000000b8965f2410000000965ce3b0100000007850a0f010000000b3f765581000000066d6725010000000808b332a100000004d2043401000000073b16c8c10000000404650b010000000404607721000000019b5b9e0100000008d66bfe2100000005035e7b0100000006b75318410000000380a50401000000059fb5ac810000000269021a0100000004044e27a1000000019b4cf8010000000404607721000000019b5b9e01000000019b57f481000000000000000,0x109080818000,5⟩,
  ⟨⟨[0,0,1,1,3,11,5],⟨[0,1],[]⟩⟩,[(1924,.height 4),(5930,.height 5),(4180,.height 6),(8453,.vote 1 2),(54342,.vote 2 3),(23168,.vote 5 6),(2003,.slope 4 5)],0x100000008d00448810000000777b8a2810000000686822581000000052e367f8100000005c856108100000004700a6a81000000052e367f8100000003d5ead9810000000576e5ad0100000003a702cb010000000336a8960100000002bf115a0100000003078e7b010000000243db9a810000000166c5b40100000000ef2e78010000000344fe05010000000264499b010000000264499b01000000018395310100000001510e9f0100000000e0b46a0100000000e0b46a01000000000000000,0xc0406108308204008800030000000000,7⟩,
  ⟨⟨[0,0,1,1,3,11,7],⟨[0,1],[]⟩⟩,[(3445,.height 4),(3445,.height 5),(5286,.height 6),(6975,.vote 1 2),(54572,.vote 2 3),(26278,.vote 5 6)],0x1000000095c01af8100000007ffa5ff810000000785fbc201000000061c7bd00100000006d49247010000000578369701000000063d56750100000004e0fac501000000060f726901000000041bdae70100000003b94af80100000003220f2601000000035235cf0100000002707d628100000001c5b37601000000012e77a401000000029114e40100000001eccfab010000000127afcd0100000000c51fde0100000000c51fde01000000000000000,0x180012088184008800030000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,3,11,9],⟨[0,1],[]⟩⟩,[(11150,.height 4),(11150,.height 5),(11150,.height 6),(49670,.vote 2 3),(5728,.vote 5 6),(11150,.nested 2 3)],0x1000000155d82b3c100000011f03fd8410000000eaadd1e010000000c2cdb0a010000001840d95501000000137f0124c10000000fd79251810000000c2cdb0a010000000ccc5b8f010000000730d6e2010000000d1c1bd1810000000730d6e2010000000c264a2181000000063b053201000000070265d841000000027e0214010000000fbb6d1e410000000c264a218100000008b9074601000000063b053201000000070265d841000000027e021401000000070265d841000000027e021401000000031d829901000000000000000,0x64861000,6⟩,
  ⟨⟨[0,0,1,1,3,11,11],⟨[0,1],[]⟩⟩,[(10451,.height 4),(10451,.height 5),(10451,.height 6),(53067,.vote 2 3),(5130,.vote 5 6),(10451,.nested 2 3)],0x100000013fc5ef46100000010c61b13a10000000db53760010000000b5f348e0100000016d1759301000000123bdcd6e10000000ee038c9010000000b5f348e010000000bf4b5428100000006b32eea010000000c3f759cc100000006b32eea010000000b634dbfc100000005d7070d010000000691e7eea1000000025602d2010000000b634dbfc100000005d7070d010000000691e7eea1000000025602d2010000000691e7eea1000000025602d20100000002eb838681000000000000000,0x112184000,6⟩,
  ⟨⟨[0,0,1,1,3,11,13],⟨[0,1],[]⟩⟩,[(7687,.height 4),(7687,.height 5),(7687,.height 6),(58860,.vote 2 3),(12792,.vote 5 6),(5285,.nested 2 3)],0x10000000f7f4333a10000000d114884610000000ba6bb1a010000000980ed97010000000faf6807e10000000c862418410000000b2b0c8101000000089744b201000000096c507d8100000005b1012a010000000849f7926100000005278f9e0100000007733193c1000000044ba25901000000040dcb0c8100000001b7da8a0100000006037ce301000000044ba2590100000001b7da8a0100000001b7da8a01000000000000000,0x1020408000,5⟩,
  ⟨⟨[0,0,1,1,3,11,15],⟨[0,1],[]⟩⟩,[(7207,.height 4),(7930,.height 5),(7568,.height 6),(70447,.vote 2 3),(6486,.vote 5 6),(361,.slope 4 5)],0x1000000107e622d010000000df4c9ca010000000d4886ab010000000aa5817e010000000bbd9727010000000933fec4010000000ae5117701000000085b7914010000000a2668df0100000006c443790100000005ebb67601000000051330c60100000005a37b4001000000043a9c7001000000028991100100000001b10b60010000000420dca40100000001b11a060100000001b10b6001000000000000000,0x8481826000,6⟩,
  ⟨⟨[0,0,1,1,3,11,19],⟨[0,1],[]⟩⟩,[(9281,.height 5),(6630,.height 6),(13337,.vote 1 2),(53372,.vote 2 3),(9425,.vote 5 6),(5304,.nested 2 3),(2652,.successor 3)],0x10000000c728cd6010000000b1d24ef0100000008266dfa0100000006ab1629010000000b9ba8a101000000082678f68100000006ab162901000000052fbe58010000000a5f755d0100000005ed6697010000000768c9648100000004720ec60100000004f092780100000002390eb60100000003b46dda01000000017b5f2401000000052fa85f010000000238f8bd0100000003b45b8a81000000017b507e01000000017b5f2401000000000000000,0xc600e4910770480d026000000,7⟩,
  ⟨⟨[0,0,1,1,3,11,23],⟨[0,1],[]⟩⟩,[(6517,.height 5),(6517,.height 6),(13946,.vote 1 2),(60759,.vote 2 3),(12261,.vote 5 6)],0x10000000aeccb01010000000977e323010000000802fb4501000000068e136701000000074887560100000005d39f7801000000068e13670100000005192b890100000008bd6f340100000005d39f780100000005192b8901000000045eb79a0100000002e9cfbc01000000022f5bcd01000000022f5bcd010000000174e7de01000000022f5bcd010000000174e7de01000000000000000,0x3e01800d004030000000,8⟩,
  ⟨⟨[0,0,1,1,3,11,27],⟨[0,1],[]⟩⟩,[(15409,.height 5),(15409,.height 6),(53773,.vote 2 3),(15409,.nested 2 3)],0x100000015c8d0eac100000012c551dd810000000d8fbbbba10000000b0578e00100000018d3a8f3410000001404f08ee10000000eecbe5a010000000b7b089401000000105c1f6c81000000089c466f0100000010ca562541000000089c466f010000000cc5acbe41000000052a90a90100000009afcf3ce10000000371b5c60100000009afcf3ce10000000371b5c601000000044e233781000000000000000,0x10600,6⟩,
  ⟨⟨[0,0,1,1,3,11,31],⟨[0,1],[]⟩⟩,[(12077,.height 5),(12077,.height 6),(75845,.vote 2 3)],0x100000013f9c7ee010000001146bac0010000000e8266d7410000000be0a064010000000d7f41e6010000000acc34b8010000000bb28e720100000008ff8144010000000ed8c87d010000000972ae210100000008ff81440100000006bfa0f30100000005661a5c01000000040c93c501000000040c93c50100000002b30d2e0100000002b30d2e01000000000000000,0x1800,5⟩,
  ⟨⟨[0,0,1,1,3,11,43],⟨[0,1],[]⟩⟩,[(10830,.height 4),(27329,.height 6),(37374,.vote 2 3),(12901,.nested 2 3),(6632,.successor 3),(4934,.both 4 5)],0x10000001a00576b5100000016e0ff54f10000001331802fc10000000fab7ef8a100000019b1804ba1000000151396b27100000011206d4e410000000daf2ee7010000000fab7920610000000875fc0ee10000000daf2622a100000006a89b22c100000013f9f495e10000000c2430b2b10000000c24296461000000061bc726010000000902e83811000000039ac635c1000000039ac05d81000000000000000,0x200040,5⟩,
  ⟨⟨[0,0,1,1,3,11,47],⟨[0,1],[]⟩⟩,[(9308,.height 4),(22994,.height 6),(60732,.vote 2 3),(247,.successor 3),(6719,.both 4 5)],0x100000015caaef0f10000001243b626210000001313c937610000000f7eae42910000001354173fd10000000fdb3f7f3100000010bef130a10000000d461970010000000bcd59ac31000000081bf43031000000087887ac7100000006434052610000000ef62987910000000b0a5272f100000007b59742010000000523ba2c0100000003b1549661000000000000000,0x200000,5⟩,
  ⟨⟨[0,0,1,1,3,11,59],⟨[0,1],[]⟩⟩,[(42055,.height 6),(21897,.vote 2 3),(24032,.nested 2 3),(12016,.successor 3)],0x100000022b0c4900100000020013c43010000001605d42e0100000012937cc901000000203a883b010000001cdf1c060100000012ccc8c1010000000f715c8c010000001c33381e010000000ec578a401000000182bf1c5010000000b6a0c6f010000001b4e1955010000000e199c0f010000001424a2e0810000000966680a0100000006b6e71001000000000000000,0x4,4⟩,
  ⟨⟨[0,0,1,1,3,11,63],⟨[0,1],[]⟩⟩,[(35245,.height 6),(64755,.vote 2 3)],0x10000001f82f0b8010000001b9292a10100000017a2348a0100000013b1d6730100000017a2348a0100000013b1d6730100000013b1d673010000000fc1785c0100000017a2348a010000000fc1785c010000000fc1785c010000000bd11a45010000000fc1785c010000000bd11a45010000000bd11a450100000007e0bc2e01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,3,13,2],⟨[0,1],[]⟩⟩,[(3858,.height 4),(3858,.height 5),(5578,.height 6),(5734,.vote 1 2),(50379,.vote 2 3),(30593,.vote 5 6)],0x10000000a2343350100000008a6eb0b010000000819ba0601000000069d61dc0100000008de1b7601000000069d61dc01000000069d61dc010000000545d4a401000000068501a001000000046912f801000000046912f801000000035b1ba40100000003b0e1a60100000002a2ea5201000000013f2cfc010000000486f8c70100000003aa371b0100000002dfdae80100000002dfdae8010000000227e42e010000000227e42e01000000014b228201000000014b22820100000000dcc1ac0100000000dcc1ac01000000000000000,0x244006103e020f80800000000000,6⟩,
  ⟨⟨[0,0,1,1,3,13,3],⟨[0,1],[]⟩⟩,[(3691,.height 4),(3691,.height 5),(6179,.height 6),(5995,.vote 1 2),(51682,.vote 2 3),(28763,.vote 5 6)],0x10000000a8bd8e3810000000907dd288100000008684a540100000006e4b2b201000000093caa010100000006e4b2b20100000006e44e99010000000583ea320100000006e57ae40100000004b0b6d00100000004b0b6d001000000039654c60100000003dc57230100000002c1f51901000000016190b20100000003819a608100000002c0009c0100000002c0009c0100000002100075010000000210007501000000013ccd1301000000013ccd130100000000d333620100000000d3336201000000000000000,0xa2006107c08140400000000000,6⟩,
  ⟨⟨[0,0,1,1,3,13,5],⟨[0,1],[]⟩⟩,[(8247,.height 6),(17495,.vote 1 2),(46098,.vote 2 3),(21386,.vote 5 6),(4168,.nested 5 6),(2605,.slope 4 5)],0x1000000064a8e3f01000000055e9b6a010000000406aefb010000000386b5c0010000000522fbbe01000000034b16140100000002fcec5001000000027cf315010000000469eeb201000000032718360100000002eb788a010000000267dd2201000000025e0ced0100000001de13b20100000000e966fa01000000012a1e5c0100000000df96c50100000000950f2e01000000004a87970100000000df96c50100000000950f2e0100000000df96c50100000000950f2e01000000000000000,0x80c00c03820010000018004000,7⟩,
  ⟨⟨[0,0,1,1,3,13,7],⟨[0,1],[]⟩⟩,[(1081,.height 4),(1081,.height 5),(6206,.height 6),(9937,.vote 1 2),(51115,.vote 2 3),(1028,.vote 4 5),(29552,.vote 5 6)],0x10000000782bc7581000000069353658100000005d5c4c901000000050549340100000006a2ca2301000000050549340100000004e65bb9010000000415e024010000000575861d0100000003d48ef30100000003d48ef3010000000304135e0100000002af4db50100000001ded2200100000001631c340100000000d87e5d0100000000b990e201000000005cc87101000000003ddaf601000000003ddaf601000000000000000,0x100018206060c782060780200000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,13,9],⟨[0,1],[]⟩⟩,[(8540,.height 4),(15371,.height 6),(56471,.vote 2 3),(5955,.vote 5 6),(4437,.gap 1 3),(2394,.nested 2 3),(6832,.nested 5 6)],0x10000000debcc27410000000bcfc3dcc10000000c71c71501000000098b3a4f01000000112a7bcb010000000cde7691810000000d2310d301000000098b2ba901000000084dcc1a0100000005b9e6ff01000000084dbd740100000005b9dfac010000000784fdda0100000004c595d48100000001e89b02010000000a7c5d44010000000724a58b81000000078513d30100000004c5a82401000000038839ef0100000001e8a9a80100000003dae19a0100000001e8a9a801000000000000000,0x192980000,6⟩,
  ⟨⟨[0,0,1,1,3,13,11],⟨[0,1],[]⟩⟩,[(7298,.height 4),(7298,.height 5),(7298,.height 6),(21,.vote 1 2),(73600,.vote 2 3),(4485,.vote 5 6)],0x10000000fd73a6d810000000d64d5fb810000000cb02da9310000000a54c48c010000000ca801c5c10000000a3f0142010000000a25ba01610000000817a7048100000009b93f508100000006760eb88100000006709de60100000004d4766c8100000005b5950a010000000413fcbe0100000001a1984c01000000056ffba8010000000413fcbe01000000027264720100000001a1984c0100000001a1984c01000000000000000,0x184806046000,6⟩,
  ⟨⟨[0,0,1,1,3,13,13],⟨[0,1],[]⟩⟩,[(5147,.height 4),(10389,.height 6),(8473,.vote 1 2),(62805,.vote 2 3),(7944,.vote 5 6),(4810,.nested 5 6),(432,.slope 4 5)],0x10000000b5a661601000000099de9060100000009422e5b81000000078117510100000009edb7ee81000000078117510100000007a818ab01000000061d5f794100000006f1ff3c8100000004b840be8100000004b840be8100000003bdc8df0100000004281c1c01000000031e151501000000013f3ba20100000003ff0a318100000002ff4a6441000000013f519b0100000001ded97301000000013f3ba201000000000000000,0xc0c44080000,6⟩,
  ⟨⟨[0,0,1,1,3,13,15],⟨[0,1],[]⟩⟩,[(2862,.height 4),(7045,.height 5),(4954,.height 6),(11674,.vote 1 2),(64977,.vote 2 3),(6396,.vote 5 6),(2091,.slope 4 5)],0x10000000acbbbde8100000009228ea78100000007b0748f81000000069503868100000009696915010000000695038681000000060747588100000004ebd64f8100000006a4d22801000000046de17001000000046de17001000000035269140100000003e00b9f8100000002c49a9681000000011b785c0100000002272d1301000000011b785c01000000011b69b601000000000000000,0x140c44080000,6⟩,
  ⟨⟨[0,0,1,1,3,13,19],⟨[0,1],[]⟩⟩,[(2924,.height 5),(4621,.height 6),(16368,.vote 1 2),(47563,.vote 2 3),(28524,.vote 3 4)],0x1000000069bcf070100000005c3f1cc0100000004986c8d010000000414375601000000045a6cf80100000003828fbd010000000398c8d34100000002dfbb2b01000000034075218100000002aab2820100000002aab28201000000021ba913810000000210d4dc01000000018c9fa50100000001086a6e0100000001a248140100000000faf80c0100000000faf80c0100000000a7500801000000000000000,0x210644140180000000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,2],⟨[0,1],[]⟩⟩,[(16878,.height 7),(35067,.vote 2 3),(12897,.vote 5 6),(18045,.vote 6 7),(235,.successor 3),(235,.successor 4),(6401,.both 5 6),(10241,.nested 6 7)],0x1000000132d8cb461000000110edd17a10000000c879016210000000c9bb456210000000c6cab52210000000c80cf92210000000a9df832f10000000a62236d310000000f784d56210000000b200958a10000000aea38e10100000008e674f7e100000006caba8d5100000005eef3bc1100000004733e572100000004f1d208c100000003b5648f01000000017bc5ae010000000b04cd776100000009a400b1a100000006ac9d9e210000000691b8da210000000530ef8c3100000008cb53c72100000005eed577a100000005b9050001000000047323ede10000000239858911000000017bb2fb2100000002399603d1000000017bbdf7a1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,3,13,23,3],⟨[0,1],[]⟩⟩,[(16400,.height 7),(36201,.vote 2 3),(13075,.vote 5 6),(17696,.vote 6 7),(229,.successor 3),(229,.successor 4),(6220,.both 5 6),(9952,.nested 6 7)],0x10000001214420881000000109355fe810000000c2caa42810000000c405952810000000c127546810000000c262456810000000a50e1bf410000000a16d4e8410000000f080c3e810000000acf448e810000000a9ae6bf0100000008a5c6388100000006996909c100000005c3e464c10000000452e1dd8100000004cdee8001000000039a67ece10000000170f52001000000095e8c5e81000000067c84d28100000006624fd681000000050b7af841000000088bbd2e8100000005c3ea9e81000000058f8ccf010000000452e6d88100000002297f94c10000000170f79d8100000002297f94c10000000170f79d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,13,23,5],⟨[0,1],[]⟩⟩,[(1687,.height 5),(9651,.height 7),(46595,.vote 2 3),(15461,.vote 5 6),(18464,.vote 6 7),(86,.both 1 2),(92,.successor 3),(92,.successor 4),(2508,.both 5 6),(5363,.nested 6 7)],0x10000000bf0ac85e10000000ab4325dc1000000091adcaaa10000000825763e0100000008bf0e49e100000007c9a7dd4100000007aadb324100000006b5771f8100000009b45a498100000007302579c100000006c9cad58100000005c023e18100000004cace5a8100000003d56efb8100000002e016ca010000000331c7720100000002655b20e100000000f55c800100000004cabc6aa10000000450043e0100000003d5693241000000035ab35f8100000003d561b9c100000002e00e618100000001eab8da81000000017007bb8100000000f55dca01000000016ff740c100000000f552cd81000000000000000,0xe000000000000110000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,13,23,7],⟨[0,1],[]⟩⟩,[(10677,.height 7),(45860,.vote 2 3),(14200,.vote 5 6),(18438,.vote 6 7),(149,.successor 3),(149,.successor 4),(4049,.both 5 6),(6479,.nested 6 7)],0x10000000b96d7fc210000000a6de5eb2100000007ed1d642100000007f9e7512100000007dc102821000000078c2b46a100000006b75e7af100000006918db1b1000000096c9160210000000709a00221000000068adc920100000005a1494de1000000044bec555100000003c0e61f9100000002d0a792210000000320b093c10000000258800e0100000000f036240100000004390ec1210000000348d033b100000003c0e2842100000002d0a6e1e100000001685ec59100000000f03b4a2100000001684e4ad100000000f0304da1000000000000000,0x60000000000010000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,9],⟨[0,1],[]⟩⟩,[(7647,.height 5),(7647,.height 6),(7647,.height 7),(55140,.vote 2 3),(6656,.vote 5 6),(7614,.vote 6 7),(7647,.nested 2 3)],0x1000000125ccead61000000100327d9a10000000d5775e9010000000ba1e54f010000001194706d4100000010aa41dd810000000ccee76a010000000b91ac7a010000000dc4da0f8100000009ec54b5010000000e5cc5a98100000009a9780201000000088bd3020100000006d64268010000000520b1ce010000000445e981010000000445e9810100000001b5909a010000000aaec7c28100000009d3ff758100000006d642680100000005fb7a1b0100000008f93728810000000520b1ce01000000036b213401000000029058e70100000001b5909a0100000001b5909a01000000000000000,0xc00000800000200000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,11],⟨[0,1],[]⟩⟩,[(7180,.height 5),(7180,.height 6),(7180,.height 7),(60301,.vote 2 3),(6551,.vote 5 6),(4428,.vote 6 7),(7180,.nested 2 3)],0x100000011579b4e810000000f22b29b810000000ca0c173010000000b05e9ab01000000112c09be010000000ecaa171010000000c737c18010000000a4fb1b8010000000d07776501000000096b11e3010000000d892bbd81000000090ff5e98100000007f1b100010000000656d9380100000004c122ea0100000004031b740100000004031b7401000000019ad7c801000000093a58be01000000059df33c01000000086cecda0100000004d0875801000000026843ac01000000019ad7c801000000019ad7c801000000000000000,0x4000020000400000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,13],⟨[0,1],[]⟩⟩,[(5413,.height 5),(5413,.height 6),(5413,.height 7),(54980,.vote 2 3),(13225,.vote 5 6),(10144,.vote 6 7),(5413,.nested 2 3)],0x10000000eab8767c10000000d01a4ea810000000a48bdef01000000091301f1010000000d01a4ea810000000bcbe8ec8100000009addff001000000087823f2010000000bcbe8ec8100000007dd45f3010000000a962cee81000000074267f401000000060cabf60100000004d6eff80100000003a133fa01000000030655fb01000000030655fb010000000135bbfe0100000004d6eff801000000043c11f90100000003a133fa01000000026b77fc0100000001d099fd010000000135bbfe010000000135bbfe01000000000000000,0x20000000800000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,15],⟨[0,1],[]⟩⟩,[(5375,.height 5),(5375,.height 6),(5375,.height 7),(57432,.vote 2 3),(13017,.vote 5 6),(8049,.vote 6 7),(5375,.nested 2 3)],0x10000000e912a23410000000cea4507810000000a36427d010000000902b323010000000cea4507810000000bb6b5ad81000000099c7ad0010000000868eb76010000000bb6b5ad8100000007cf23c9010000000a8326538100000007355c1c010000000601ccc20100000004ce3d6801000000039aae0e010000000300e661010000000300e6610100000001338f5a01000000043475bb01000000039aae0e0100000001cd57070100000001338f5a0100000001338f5a01000000000000000,0x48000520001800000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,19],⟨[0,1],[]⟩⟩,[(5011,.height 5),(9020,.height 7),(48225,.vote 2 3),(28532,.vote 3 4),(5202,.vote 6 7),(4009,.nested 6 7)],0x10000000daa2e0ec10000000c18bff1c100000009f7f42bc100000008f5e3b7c100000009ee63a4d10000000888ecb2c1000000082600923100000006d5161d0100000008c6162b41000000070849b7e10000000747c7fda10000000599ad2de10000000543a9d4c100000004419960c1000000035c359f8100000003bbc5bc0100000002ccd44d01000000011ebb5201000000050a506f4100000003bbcb3a4100000003eb9607a100000002ccd8e0e1000000011ebefb8100000001ae18fb01000000011ebb5201000000000000000,0x10000400,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,3,13,23,23],⟨[0,1],[]⟩⟩,[(3849,.height 5),(6928,.height 7),(1153,.vote 1 2),(51247,.vote 2 3),(28344,.vote 3 4),(5401,.vote 6 7),(3079,.nested 6 7)],0x10000000a7ee4d941000000094a8fbe4100000007a81bb84100000006e1e5884100000007c7dcfe0100000006856710c100000006423a70d1000000053f73570100000006912896410000000572d777c1000000056b7fe3e1000000044d309a21000000040b1c67410000000344e637410000000294b5d88100000002de23740100000002269a970100000000dc3dd60100000002de1df5c1000000022696032100000000dc3a2c81000000014a5cc10100000000dc3dd601000000000000000,0x8000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,27],⟨[0,1],[]⟩⟩,[(6125,.height 5),(6125,.height 6),(6125,.height 7),(66660,.vote 2 3),(11063,.vote 5 6),(3129,.vote 6 7),(771,.nested 2 3)],0x1000000117c9f03c10000000f746c3d010000000cac7164810000000b4df7b6810000000d0fb4c5010000000bb13b17010000000acad8d181000000096c5f23810000000decfdf08100000009c6896a0100000009f894154100000007e4f0d70100000006af6bc7810000000550f2198100000003f2786b81000000049e8bef01000000036c303301000000015e79ae0100000005b10c2681000000041b6d0a01000000015e79ae01000000015e79ae01000000000000000,0x3800200000,5⟩,
  ⟨⟨[0,0,1,1,3,13,23,31],⟨[0,1],[]⟩⟩,[(5060,.height 5),(5060,.height 6),(5060,.height 7),(2469,.vote 1 2),(66142,.vote 2 3),(12033,.vote 5 6),(4175,.vote 6 7)],0x10000000eb3f638010000000d01a894010000000abe966401000000099d0d4c010000000b9280e101000000099d0d4c01000000090c48c00100000007eabfa8010000000be01f7c01000000087b843401000000087b84340100000006c936900100000005a7ad7801000000048624600100000003649b480100000003f55fd40100000002d3d6bc01000000012189180100000003649b480100000001218918010000000121891801000000000000000,0x38060400000,5⟩,
  ⟨⟨[0,0,1,1,3,13,23,45],⟨[0,1],[]⟩⟩,[(5985,.height 6),(5985,.height 7),(8081,.vote 1 2),(70681,.vote 2 3),(9268,.vote 5 6)],0x10000000b5ef2a3010000000a087bbd010000000806c96401000000075b8df1010000000a087bbd01000000075b8df10100000006b0527e010000000605170b01000000095d404a0100000006b0527e0100000006b0527e010000000559db98010000000559db980100000004758c54010000000358293f0100000002acedcc010000000201b25901000000015676e60100000002acedcc010000000201b25901000000015676e601000000000000000,0xc0001000400000800000000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,47],⟨[0,1],[]⟩⟩,[(5908,.height 6),(5908,.height 7),(8658,.vote 1 2),(70442,.vote 2 3),(9084,.vote 5 6)],0x10000000b397f3c0100000009e77044010000000895614c01000000074352540100000009e77044010000000743525401000000074352540100000005f1435c01000000093e68c801000000069a4ad801000000069a4ad80100000005483be00100000005b8eb88010000000466dc9001000000034d256c0100000002a41df00100000001fb16740100000001520ef80100000001fb16740100000001520ef801000000000000000,0x1c0001000400000800000000,7⟩,
  ⟨⟨[0,0,1,1,3,13,23,63],⟨[0,1],[]⟩⟩,[(26,.height 6),(10442,.height 7),(10778,.vote 1 2),(72709,.vote 2 3),(6045,.vote 6 7)],0x10000000a847394010000000958f5a8010000000882486181000000074d7dae5100000009a48eaf010000000756d65c610000000762bf75910000000630e75a01000000082d77bc01000000060f5e44c1000000062214eb0100000004f696ff010000000647230081000000051ba5148100000003f027288100000004aafdf80100000003803e7a0100000002557efc0100000000017cdc01000000000000000,0x2000800400000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,13,23,87],⟨[0,1],[]⟩⟩,[(15900,.height 7),(51113,.vote 2 3),(12158,.vote 5 6),(341,.successor 3),(2976,.successor 4),(9268,.both 5 6),(5270,.successor 6),(2976,.slope 1 2)],0x10000000f8e538e810000000e7b77c9810000000bed099b810000000ada2683810000000972013f810000000a08d6878100000009c73638c100000008b45320c10000000c13e9b28100000009c72bec8100000007a154300100000007a15e6981000000057ba6f2410000000468c3da410000000355dae28100000007805fb40100000005a78c7921000000026040e4010000000338b961410000000225c91681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,13,23,95],⟨[0,1],[]⟩⟩,[(17781,.height 7),(37657,.vote 2 3),(9762,.vote 5 6),(10364,.nested 2 3),(3709,.successor 4),(10364,.both 5 6),(6655,.successor 6),(3709,.slope 1 2)],0x10000000f5e8cee810000000e80311a810000000b30d0648100000009f27f22810000000d80549d810000000e5496fe810000000b30ce974100000009f27d55410000000b99453b8100000008b4095f810000000b6dbd600100000008b410b28100000006378d29c100000004f93be7c100000003bae185810000000637939621000000063791c8e1000000027ca28401000000027c9ee981000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,13,23,127],⟨[0,1],[]⟩⟩,[(16880,.height 7),(71917,.vote 2 3),(11203,.vote 5 6)],0x100000012db3f258100000010f84e55810000000eb5358e010000000d326cb5810000000e751ae9010000000cd244be010000000c4208cac10000000aaf3949010000000f178680010000000b51a4e0010000000b4f7be581000000096c8b1581000000096eb41001000000078bc3400100000005a8d27001000000078bc3400100000005a8d2700100000003c5e1a001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,13,27],⟨[0,1],[]⟩⟩,[(9211,.height 5),(9211,.height 6),(14672,.vote 1 2),(64741,.vote 2 3),(2166,.nested 2 3)],0x10000000eb6fdda810000000cb76d290100000009cf594601000000087a5384010000000d23971a0100000009ba7b7a01000000083c3b080100000006dcdbdc010000000af5dcc80100000006b8c3230100000007919a9c810000000525a4e501000000041e1d84010000000316962301000000020f0ec20100000003b182c801000000020f0ec201000000000000000,0x41000,5⟩,
  ⟨⟨[0,0,1,1,3,13,31],⟨[0,1],[]⟩⟩,[(7590,.height 5),(7590,.height 6),(13617,.vote 1 2),(67474,.vote 2 3),(3730,.vote 5 6)],0x10000000cb9464e010000000b06f8aa01000000087b84340100000007a25d62010000000b06f8aa0100000007a25d620100000006c936900100000005f00fbe0100000009f4be0701000000069022bf01000000069022bf0100000004ddd51b0100000003649b4801000000028b74760100000001b24da40100000001b24da401000000000000000,0x41000,5⟩,
  ⟨⟨[0,0,1,1,3,13,45],⟨[0,1],[]⟩⟩,[(2819,.height 4),(17865,.height 6),(70933,.vote 2 3),(618,.both 1 2),(458,.nested 2 3),(229,.successor 3),(7077,.wait 4 5 4)],0x10000000e26f5ac810000000c06fc70810000000c9e0738a10000000a41d632c10000000c9e0466c10000000a41d3f1410000000b6feecba100000008f4bde72100000007e5982b4100000005896872010000000589675141000000045b50050100000009e4cae1e100000007f11a0bf100000003fe3e5601000000038a557fa1000000025c3ce6c1000000000000000,0x100000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,3,13,47],⟨[0,1],[]⟩⟩,[(20700,.height 6),(69414,.vote 2 3),(9886,.wait 4 5 4)],0x10000000ecbb507610000000c96017fa10000000cfba16a410000000ac5ede2810000000cfba16a410000000ac5ede2810000000bc63d50410000000987ab14c1000000085b2fd60100000005f067a20100000005f067a20100000004bb0388010000000c1e8ca36100000008ce01e1a100000004a076a801000000026abe0c81000000000000000,0x40000000,5⟩,
  ⟨⟨[0,0,1,1,3,13,63],⟨[0,1],[]⟩⟩,[(21730,.height 6),(78270,.vote 2 3)],0x1000000136d9a300100000010ffe6ea010000000e9233a4010000000c24805e010000000e9233a4010000000c24805e010000000c24805e0100000009b6cd18010000000e9233a40100000009b6cd180100000009b6cd1801000000074919d20100000009b6cd1801000000074919d20100000004db668c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,15,2],⟨[0,1],[]⟩⟩,[(15175,.height 6),(47205,.vote 2 3),(22960,.vote 5 6),(5481,.wait 4 5 4),(9180,.nested 5 6)],0x10000000cf30035d10000000b0de39eb100000009d4fc3b91000000087c787da100000009d4fc3b91000000087c787da10000000814e92fd100000006b31ec2b1000000080a13ad01000000055c0f8f01000000055c0f8f0100000004050d80010000000359999d31000000015709620100000006eb55fcd100000005b1be16b100000004775c57a100000004775c57a10000000359874db1000000035972d6010000000202781a010000000202781a010000000156fabc0100000001570b1bc1000000000000000,0x40000080004000000,5⟩,
  ⟨⟨[0,0,1,1,3,15,3],⟨[0,1],[]⟩⟩,[(14256,.height 6),(49982,.vote 2 3),(21964,.vote 5 6),(4878,.wait 4 5 4),(8632,.nested 5 6),(288,.slope 4 5)],0x10000000babeb3c610000000a5ee214a1000000092a273ed100000007e85870c1000000092a273ed100000007e85870c1000000078171a86100000006346880a1000000078ad8e00100000005073b400100000005073b400100000003c56c700100000003247ce8a10000000141ced0010000000557a6d4a10000000422ec00c10000000422ec00c1000000030fe378a1000000032485080100000001e2b6380100000001e2b638010000000141ced0010000000141c85081000000000000000,0x80400101000000,5⟩,
  ⟨⟨[0,0,1,1,3,15,5],⟨[0,1],[]⟩⟩,[(8461,.height 6),(8308,.vote 1 2),(50714,.vote 2 3),(26879,.vote 5 6),(49,.successor 3),(1322,.both 4 5),(3455,.nested 5 6),(814,.slope 4 5)],0x10000000748b397b1000000065acfefd100000005c4d3a3a100000004be36a391000000062966178100000004872e811100000004b30bbf5100000003af39785100000004f85db5e1000000038ba491e100000003549c6f6100000002bc8b9ac10000000205c91b51000000011e72140100000001fba75bc10000000182f2a5210000000179ac45c100000001051308c100000000bf875fe1000000007fa772c1000000007fc86841000000000000000,0x620030182300c0c040000000000,7⟩,
  ⟨⟨[0,0,1,1,3,15,7],⟨[0,1],[]⟩⟩,[(6918,.height 6),(10574,.vote 1 2),(48866,.vote 2 3),(937,.vote 4 5),(30422,.vote 5 6),(31,.successor 3),(857,.both 4 5),(1396,.nested 5 6)],0x10000000679bf5a4100000005b682ce910000000521c04d01000000046d819b81000000059e3c52a10000000455fd198100000004526266e1000000039aef5b8100000004c16c14510000000364d5cc51000000034d514a5100000002ac95c0a100000001a5417d41000000013bf8ac0100000000b82270f1000000009ded39e1000000004ee81e510000000034a468a10000000034a468a1000000000000000,0x62003820e0e0c7041c0700c0c060000008000000,9⟩,
  ⟨⟨[0,0,1,1,3,15,9],⟨[0,1],[]⟩⟩,[(8566,.height 4),(15418,.height 6),(57475,.vote 2 3),(4835,.vote 5 6),(6853,.nested 2 3),(6853,.nested 5 6)],0x10000000fbe7ccf410000000d4150f7010000000b5725df21000000096d06ae2100000011bf7163010000000e5bffe8810000000c42eed171000000096d1bbcc1000000096d0a57a10000000598c84c210000000992a51cc10000000598d173e100000004c94dfa8100000001ea17de010000000b1aecf0c1000000089db84e8100000006b38d36a100000004c964dde100000004c96971c100000001ea2a2d8100000001ea268401000000000000000,0x2041810000,6⟩,
  ⟨⟨[0,0,1,1,3,15,11],⟨[0,1],[]⟩⟩,[(6490,.height 4),(13993,.height 6),(66244,.vote 2 3),(4249,.vote 5 6),(1521,.nested 2 3),(6614,.nested 5 6),(889,.slope 4 5)],0x10000000e7f8d2a610000000c40683a210000000bb58ab151000000096ad8aa910000000ce91442a10000000ab25dba8100000009fd77ea0100000007e2c0898100000008ca07b0c100000005c6747f4100000006f16e954100000004d5e2cdc1000000041f930d0100000001a63ad20100000005d3e9524100000003dff3d1c100000002e617960100000001a6337f0100000001a63ad201000000000000000,0x2240c10c000,6⟩,
  ⟨⟨[0,0,1,1,3,15,13],⟨[0,1],[]⟩⟩,[(2213,.height 4),(11870,.height 6),(10109,.vote 1 2),(60824,.vote 2 3),(5327,.vote 5 6),(6624,.nested 5 6),(3033,.slope 4 5)],0x10000000a52ab700100000008bfc0770100000007cf4fbb010000000624b44e01000000090acbe4010000000624b44e010000000683761e0100000004c12a3d01000000064bb3370100000004520af90100000004520af901000000038497c20100000002ee724201000000012c2db40100000002feed020100000001d2b7fb01000000012c3c5a01000000012c2db401000000000000000,0x910c0100000,6⟩,
  ⟨⟨[0,0,1,1,3,15,15],⟨[0,1],[]⟩⟩,[(1700,.height 4),(7573,.height 5),(4636,.height 6),(12869,.vote 1 2),(65205,.vote 2 3),(5080,.vote 5 6),(2937,.slope 4 5)],0x10000000a1a85a881000000088c951981000000072adfc881000000059cef398100000008b8d05781000000059cef3981000000059cef3981000000040efeaa810000000637a4f001000000042518a001000000042518a001000000031bd27801000000029741b38100000001094628010000000177cb9d010000000109462801000000010954ce01000000000000000,0xa061c410300000,6⟩,
  ⟨⟨[0,0,1,1,3,15,19],⟨[0,1],[]⟩⟩,[(1150,.height 5),(5374,.height 6),(16895,.vote 1 2),(41771,.vote 2 3),(34810,.vote 3 4)],0x10000000617075401000000055c60200100000004a1b8ec0100000003e711b801000000034d515e010000000292aa2a01000000032c6a84010000000271c350010000000219d0aa0100000001d802f60100000001d802f60100000001b71c1c0100000001cd410e01000000013380b40100000000a48242010000000062b48e010000000062b48e010000000041cdb401000000000000000,0x834b48da6a82aa80c000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,3,15,23,2],⟨[0,1],[]⟩⟩,[(17364,.height 7),(32357,.vote 2 3),(13910,.vote 5 6),(18762,.vote 6 7),(242,.successor 3),(242,.successor 4),(6586,.both 5 6),(10537,.nested 6 7)],0x100000013baeb1901000000118c9c76410000000e6df5cfa10000000cf89b80c10000000e4b5781a10000000cdce9a8c10000000c385517410000000aae9b8b210000000fea45fc010000000b71f6de810000000b3a9224410000000927f663c1000000061a998b610000000493f359c1000000051641288100000003d0afd1510000000186a4e2010000000b56603e0100000009eb640c4100000006de07f8c100000006c25620c100000005575a7421000000090c600301000000061ab5c78100000005e3510d41000000049407bdc10000000249fd56610000000186a995c1000000024a0dd1210000000186b49241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,15,23,3],⟨[0,1],[]⟩⟩,[(16859,.height 7),(33619,.vote 2 3),(14057,.vote 5 6),(18371,.vote 6 7),(235,.successor 3),(235,.successor 4),(6394,.both 5 6),(10230,.nested 6 7)],0x10000001295b8b1c10000001109ffc3410000000e02954b010000000c98159c410000000de0f756010000000c7d30d8410000000bdd6715410000000a5f203be10000000f73ccf7410000000b1cc794410000000ae6fea60100000008e3d280c100000005ed36aea10000000471e98d4100000004f0613d8100000003b4487ad1000000017b507e0100000009a16d4d4100000006aad3a441000000068feee041000000052f8682e100000008c8e2c04100000005ed2ddb4100000005b764ed010000000471e106c10000000238ed73a1000000017b4891410000000238f87021000000017b4fe441000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,15,23,5],⟨[0,1],[]⟩⟩,[(2238,.height 5),(9575,.height 7),(46796,.vote 2 3),(15813,.vote 5 6),(18163,.vote 6 7),(77,.successor 3),(77,.successor 4),(2103,.both 5 6),(5156,.nested 6 7)],0x10000000c5f8e96610000000b11fd856100000009d8c7a2e100000008653bab6100000009719184610000000812a9f961000000085803e16100000006e9fe01110000000a0c62ee21000000076870f021000000070d0706c100000005ed2f182100000003f371f5b100000002f69ab161000000034ac6334100000002781cbfb100000000fcdb72010000000566ec21e10000000471cde36100000004649619610000000374fdf21100000003f370e12100000002f69cc221000000017b4d58b100000000fce3cd61000000017b375fb100000000fcd52761000000000000000,0x38000000000024000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,15,23,7],⟨[0,1],[]⟩⟩,[(2296,.height 5),(9512,.height 7),(48241,.vote 2 3),(14936,.vote 5 6),(17724,.vote 6 7),(75,.successor 3),(75,.successor 4),(2040,.both 5 6),(5101,.nested 6 7)],0x10000000c5b370e810000000b0dad5081000000097951626100000008616f4c81000000095c58b281000000080fe19d01000000080b96fb0100000006e6d3a4410000000a08ae33c100000007650573c1000000070ae3614100000005ea6a3c0100000003f19e15c100000002f5358e8100000003495446010000000276fe8bc100000000fc664201000000046fd6448100000003736dbd4100000003f19f8cc100000002f5377601000000017a9e70c100000000fc690a81000000017a98f28100000000fc656101000000000000000,0xd00000000004000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,15,23,9],⟨[0,1],[]⟩⟩,[(7859,.height 5),(7859,.height 6),(7859,.height 7),(53907,.vote 2 3),(6839,.vote 5 6),(7818,.vote 6 7),(7859,.nested 2 3)],0x100000012deff88e10000001074aab0210000000db60474010000000bf4526201000000140cd904910000001120882f810000000e8647e2010000000be3bcc7010000000e2670f8810000000a32a050010000000ec2a38b0100000009edf9d9810000000706c84801000000054516360100000004643d2d0100000004643d2d0100000001c1b212010000000c67f99f210000000a19bfe78100000007e7a151010000000625ef3f010000000938e6de81000000054516360100000002a28b1b0100000001c1b2120100000001c1b21201000000000000000,0x600010000200000,6⟩,
  ⟨⟨[0,0,1,1,3,15,23,11],⟨[0,1],[]⟩⟩,[(7373,.height 5),(7373,.height 6),(7373,.height 7),(57884,.vote 2 3),(10254,.vote 5 6),(2370,.vote 6 7),(7373,.nested 2 3)],0x1000000124df652c10000001009de4b810000000cbe186f810000000aaebcc601000000118590ee810000000e758f7cc10000000c549fb40100000009dbcb4f010000000e8fd7648100000009dbcb4f010000000da29e05c10000000908d9d8010000000605e6900100000004846cec01000000041eb75301000000041eb7530100000001a5e2ee010000000979d8d88100000005c49a410100000008a6e7618100000004f1a8ca010000000278d4650100000001a5e2ee0100000001a5e2ee01000000000000000,0x50000200000,6⟩,
  ⟨⟨[0,0,1,1,3,15,23,13],⟨[0,1],[]⟩⟩,[(5651,.height 5),(5651,.height 6),(5651,.height 7),(52747,.vote 2 3),(13918,.vote 5 6),(10730,.vote 6 7),(5651,.nested 2 3)],0x10000000f50a722410000000d940af1810000000b0d564d8100000009792567010000000e9ac454210000000c50b09f810000000abc7fb90100000008d7783e010000000c50b09f810000000835cb15010000000b0d564d8100000007941dec01000000050d69480100000003ca0ef601000000032861cd01000000032861cd0100000001435a520100000005af167101000000046bbc1f0100000003ca0ef60100000001e5077b0100000001435a520100000001435a5201000000000000000,0x8000000800000,6⟩,
  ⟨⟨[0,0,1,1,3,15,23,15],⟨[0,1],[]⟩⟩,[(5556,.height 5),(5556,.height 6),(5556,.height 7),(52928,.vote 2 3),(14040,.vote 5 6),(10808,.vote 6 7),(5556,.nested 2 3)],0x10000000f0ebdf7010000000d599b3a010000000addc5ca0100000009506064010000000e5be9ef810000000c1bb082010000000a8e4b1c0100000008b16b08010000000c1bb08201000000081275ac010000000addc5ca01000000077380500100000004f7aae00100000003b9c02801000000031acacc01000000031acacc01000000013deab8010000000458b5840100000003b9c0280100000001dce01401000000013deab801000000013deab801000000000000000,0x8000000800000,6⟩,
  ⟨⟨[0,0,1,1,3,15,23,19],⟨[0,1],[]⟩⟩,[(5707,.height 5),(10272,.height 7),(39744,.vote 2 3),(30237,.vote 3 4),(5411,.vote 6 7),(2104,.nested 2 3),(1960,.both 3 4),(4565,.nested 6 7)],0x10000000ea35ca2410000000cf17dbc410000000abb7c84c1000000093094c4410000000b71782e2100000009c711474100000008dbab0c01000000074eb3f3810000000a9477364100000007ec3bf76100000008e10947210000000660bb6e610000000470f3d6c100000003d3a0e9810000000440872281000000033064950100000001468ea2010000000653f0f4c1000000044076a7c1000000050d5d6121000000033056d961000000014683a58100000001e9d6d40100000001468ea201000000000000000,0x80040000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,3,15,23,23],⟨[0,1],[]⟩⟩,[(4664,.height 5),(8394,.height 7),(43666,.vote 2 3),(34448,.vote 3 4),(5097,.vote 6 7),(3731,.nested 6 7)],0x10000000cb785b2410000000b41ee0c4100000009cc5666410000000856bec04100000009544775b100000007e6b172c100000007d157c001000000065bc01a0100000007f16020e1000000069678252100000006912058e10000000536385d2100000003f5f7ce4100000003207ffa810000000379806701000000029b1e7881000000010ad1aa01000000037990e1c1000000029b2c3421000000010adca6810000000190507801000000010ae05001000000000000000,0x200000,5⟩,
  ⟨⟨[0,0,1,1,3,15,23,27],⟨[0,1],[]⟩⟩,[(6334,.height 5),(6334,.height 6),(6334,.height 7),(63585,.vote 2 3),(11609,.vote 5 6),(3288,.vote 6 7),(2515,.nested 2 3)],0x100000011c19d5e410000000fb3f3aa810000000d4c5873810000000b50abda010000000ee11742210000000c9477b2810000000be094ac0100000009c0edde010000000e2167e88100000009be2018010000000ae37f3e41000000082e621c010000000581a042010000000417310e0100000004649c6401000000038a160201000000016a6f3401000000065d9fd681000000043f4d9c01000000016a6f3401000000016a6f3401000000000000000,0x300200000,5⟩,
  ⟨⟨[0,0,1,1,3,15,23,31],⟨[0,1],[]⟩⟩,[(5261,.height 5),(5261,.height 6),(5261,.height 7),(66022,.vote 2 3),(12102,.vote 5 6),(6092,.vote 6 7)],0x10000000f497a96010000000d85ec71010000000bc25e4c0100000009fed027010000000bc25e4c0100000009fed0270100000009fed02701000000083b4202010000000c58e3030100000008d1c6b90100000008d1c6b901000000070e38940100000004b425b80100000003871c4a01000000041da1010100000002f0979301000000012d096e0100000003871c4a01000000012d096e01000000012d096e01000000000000000,0xc0020400000,5⟩,
  ⟨⟨[0,0,1,1,3,15,23,47],⟨[0,1],[]⟩⟩,[(3820,.height 6),(3820,.height 7),(15979,.vote 1 2),(60220,.vote 2 3),(12926,.vote 3 4),(3235,.vote 5 6)],0x10000000741f2c40100000006675dbc01000000058cc8b40100000004b233ac0100000006675dbc0100000004b233ac0100000004b233ac0100000003d79ea401000000055a92b30100000004107b8681000000040fbe5101000000033529490100000002d89b7001000000022274940100000001b52a10010000000147df8c0100000000da9508010000000147df8c0100000000da950801000000000000000,0x100000080001c0000100003000000000,7⟩,
  ⟨⟨[0,0,1,1,3,15,23,63],⟨[0,1],[]⟩⟩,[(4327,.height 6),(4327,.height 7),(14396,.vote 1 2),(56772,.vote 2 3),(20178,.vote 3 4)],0x100000009175f9e01000000081fc7d4010000000728300a0100000006309840010000000717ae74010000000532cfddc10000000539007601000000044168ac0100000004d5f6f20100000003de5f28010000000430e7160100000003394f4c010000000362934301000000026afb790100000001ef2f9401000000017363af0100000000f797ca0100000000f797ca01000000000000000,0x100008000060000000,6⟩,
  ⟨⟨[0,0,1,1,3,15,23,87],⟨[0,1],[]⟩⟩,[(17938,.height 7),(39934,.vote 2 3),(20368,.vote 5 6),(393,.successor 3),(3823,.successor 4),(10684,.both 5 6),(6861,.successor 6)],0x100000012dd64d0810000001154cde2810000000dbe4981010000000c612466810000000d86116a010000000c342aba810000000b5969c08100000009e74a57410000000e626996810000000b24420e810000000941c26b0100000008aa65fd8100000004f3ab7dc100000003b6c320810000000840be0d010000000630868fe10000000279d4be0100000003b6b9cbc10000000279ca1b81000000000000000,0x24000000,4⟩,
  ⟨⟨[0,0,1,1,3,15,23,95],⟨[0,1],[]⟩⟩,[(19608,.height 7),(38851,.vote 2 3),(11345,.vote 5 6),(7339,.nested 2 3),(4090,.successor 4),(11429,.both 5 6),(7339,.successor 6)],0x1000000131ea1f961000000119726dba10000000cfaa2f1a10000000be227f7210000001197b86d410000000f9305f3a10000000c9c10bd210000000af82016310000000e63f56ce10000000a8306c0610000000c5fe2b4c1000000099905f761000000057c0c4411000000041d00552100000007c520a79100000006db18c6a100000002be09ae0100000002be0a2421000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,15,23,127],⟨[0,1],[]⟩⟩,[(17689,.height 7),(46581,.vote 2 3),(35729,.vote 5 6)],0x100000013c4dd0e0100000011cac6f3010000000fd0b0d8010000000dd69abd010000000fd0b0d8010000000dd69abd010000000dd69abd010000000bdc84a2010000000fd0b0d8010000000bdc84a2010000000bdc84a20100000009e26e870100000007e8586c0100000005ee42510100000007e8586c0100000005ee42510100000003f42c3601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,15,27],⟨[0,1],[]⟩⟩,[(8984,.height 5),(8984,.height 6),(9176,.vote 1 2),(67686,.vote 2 3),(5169,.vote 5 6)],0x10000000f0f83b8010000000d0d7228010000000b0b60980100000009094f08010000000c81688c0100000009094f080100000009094f080100000007073d78010000000be934ec8100000007e511cc8100000007d955a60100000005e3003c8100000003031a5801000000020211900100000003031a58010000000202119001000000000000000,0x4103000,5⟩,
  ⟨⟨[0,0,1,1,3,15,31],⟨[0,1],[]⟩⟩,[(7023,.height 5),(7023,.height 6),(14621,.vote 1 2),(65276,.vote 2 3),(6057,.vote 5 6)],0x10000000bc5f1d3010000000a3415d90100000008a239df0100000007105de5010000000a3415d90100000007105de50100000007105de501000000057e81eb01000000096b27dc0100000006476fe80100000006476fe80100000004b593ee01000000025ac9f7010000000191dbfa010000000191dbfa01000000000000000,0x1c1000,5⟩,
  ⟨⟨[0,0,1,1,3,15,47],⟨[0,1],[]⟩⟩,[(13736,.height 6),(70456,.vote 2 3),(15731,.vote 4 5),(77,.both 4 5)],0x10000000c409d80610000000ab7c97bf10000000ab8a54a21000000092fd145b10000000ab8a54a21000000092fd145b100000009322eb04100000007a9841f61000000092b167091000000061d836e91000000061d836e910000000496e36121000000031b709a410000000311faf0010000000004bad521000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,15,63],⟨[0,1],[]⟩⟩,[(21075,.height 6),(78925,.vote 2 3)],0x100000012d7af4801000000107cb95f010000000e21c376010000000bc6cd8d010000000e21c376010000000bc6cd8d010000000bc6cd8d01000000096bd7a4010000000e21c37601000000096bd7a401000000096bd7a4010000000710e1bb010000000710e1bb0100000004b5ebd201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,19],⟨[0,1],[]⟩⟩,[(12644,.height 5),(17059,.vote 1 2),(27191,.vote 2 3),(24518,.vote 3 4),(1926,.successor 1),(4354,.nested 2 3),(9127,.both 3 4),(3181,.successor 4)],0x100000008ed972701000000085b7b9ae10000000550dc271100000004b51ecb2100000006882d66b100000004a7777b7100000002e1e909b100000002462e1a610000000734df07b1000000042a384ab1000000042a1fdb41000000021d7a2a0100000003a66b75c100000001377fab6100000001376c1f01000000000000000,0xdb290400,6⟩,
  ⟨⟨[0,0,1,1,3,23],⟨[0,1],[]⟩⟩,[(10302,.height 5),(14563,.vote 1 2),(36521,.vote 2 3),(26605,.vote 3 4),(2149,.successor 1),(6005,.both 3 4),(3856,.successor 4)],0x1000000084e40d98100000007ec9206a100000005c3601031000000050ae6406100000004527be72100000002e1a4132100000002e1ab061100000002293a7a2100000005c36cc551000000039a224ca1000000022943be010000000170d7d4010000000170dd3621000000000000000,0x5950400,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,23],⟨[0],[1]⟩⟩,[(36037,.vote 2 3),(25372,.vote 3 4),(15362,.vote 4 5),(7909,.vote 5 6),(3019,.vote 6 7),(109,.successor 3),(2966,.both 5 6),(6041,.late 1 7),(3184,.late 1 8)],0x10000000b7e1375c10000000b09394ae10000000a9236a1410000000967faf1c1000000087c1e1d41000000084be8bb8100000007471927810000000751e26dc100000006598c398100000005f1fa7bb100000004ed2ae991000000053d79ff81000000044523cb410000000333dad1e1000000027daa33c100000002d8c281e1000000022291e3c100000002d8c2896100000001c77994b1000000011148f00100000000b630a001000000027daa35a1000000022291eb41000000011148f1e100000000b630a3c100000000b630a3c1000000000000000,0x2000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,27],⟨[0],[1]⟩⟩,[(59439,.vote 2 3),(4014,.vote 5 6),(24133,.vote 6 7),(70,.both 5 6),(141,.late 1 7),(12202,.late 1 8)],0x10000000db98b74c10000000cfbd107210000000c58689fc10000000aff7e0591000000099e93b6e10000000aff6b2e21000000099e485921000000099e485921000000083d70e1e10000000afb4e81c1000000083f533801000000083f07da4100000006de3063010000000834da71e100000006d5ddfdc100000006d7c053e10000000578c3dfc100000004220e3e6100000002c2cdbf8100000004174e5a0100000002ba343c010000000010c0ea81000000000d03914100000000045b67c100000000044cc1c1000000000000000,0x11000004000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,31],⟨[0],[1]⟩⟩,[(61465,.vote 2 3),(9992,.vote 4 5),(5344,.vote 6 7),(4657,.both 5 6),(5,.late 1 6),(11426,.late 1 7),(6058,.late 1 8),(1054,.slope 5 6)],0x100000010223943110000000f045493310000000e1ccb8d910000000c777069410000000a9b0859010000000c6f9acf010000000a842eac710000000a6dd3db51000000088d0c99f10000000b3dce1ba1000000084a3ce131000000085a9166f10000000679ca259100000006043d6fd100000004bd3469a10000000556eb51d1000000040fe24ba1000000056a9b8a1100000003629fe3010000000207f65a01000000015aa43c0100000003172f8f91000000015a99d3a1000000015aa879a1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,39],⟨[0],[1]⟩⟩,[(26316,.vote 2 3),(18254,.vote 3 4),(26004,.vote 4 5),(6836,.both 4 5),(3167,.successor 5),(5760,.late 1 7),(12084,.late 1 8),(1579,.slope 6 7)],0x100000011df3ab3010000001216f5f6c1000000113919d0810000000de22ffb010000000d1f4f0c010000000c0854c0410000000a182f6a810000000a8cb09be100000009058719610000000751c10041000000067fcbd38100000005fe64a601000000052c6f794100000009ccdc228100000006f0a9794100000004dbdbbc0100000003a8d78b0100000005bdab6b810000000275d9e2810000000419bdc0a100000001a3e23c01000000068faf3e410000000419d010210000000275e9530100000001a3f0e20100000001a3e8c481000000000000000,0x611100000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,15,47],⟨[0],[1]⟩⟩,[(52399,.vote 2 3),(15671,.vote 4 5),(7838,.both 4 5),(3631,.successor 5),(8414,.late 1 7),(12046,.late 1 8)],0x1000000118776de0100000010164753010000000f17e489e10000000e840730010000000cda2714610000000e2248e2e10000000bc14c84810000000c18b336110000000a582ecbd10000000b18c4c54100000008468831410000000735b4e8810000000644f449e10000000b0ca9d2310000000876a1ce2100000006952f788100000004b3b4318100000006953e8b4100000002d24543c100000004b3b5e57100000001e1829a0100000004b3a395f100000001e173f40100000001e17550c1000000000000000,0x208000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,55],⟨[0],[1]⟩⟩,[(40758,.vote 2 3),(16727,.vote 3 4),(29843,.vote 4 5),(6336,.late 1 7),(6336,.late 1 8)],0x10000000c09aa40010000000b46e130010000000a9f1dc001000000093491400100000007ca04c00100000008ec0ec001000000078d980001000000076f61a0010000000604d5200100000007ca04c00100000006230b800100000006230b800100000004b87f0001000000065f78400100000004b87f000100000004b87f0001000000038a5f4001000000038a5f4001000000021fd2c001000000021fd2c001000000016a8c8001000000021fd2c001000000016a8c8001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,63],⟨[0],[1]⟩⟩,[(56172,.vote 2 3),(16022,.vote 4 5),(9269,.nested 2 3),(9269,.late 1 7),(9269,.late 1 8)],0x10000000e661dc0810000000dac9bb4610000000cf97b7fe100000009bcc4ed0100000008a1e6dd0100000010ad87c1810000000dfc0a7a810000000ae079ed8100000008ce198f810000000ae079ed8100000006a13460010000000b9144b78100000006e7ebe40100000006a134600100000006e7ebe401000000052df0eb01000000052df0eb01000000052df0eb01000000031b908d01000000031b908d010000000212605e010000000212605e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,79],⟨[0],[1]⟩⟩,[(18593,.vote 5 6),(608,.successor 3),(12818,.gap 4 6),(16540,.both 5 6),(4937,.late 1 5),(46505,.late 1 8)],0x10000002619464d010000002297630a010000001fffbefcc100000020b4a94e610000001b0647b32100000023adf270810000001db2922dc10000001e73147da1000000190a451d2100000016c8c7428100000013165f2841000000148734b701000000111a5ed7810000001316550cc1000000111a54bc010000000b266f08c1000000092a7342810000001b7f76904100000011f448606100000011f43bbe010000000a6509960100000009ebec276100000003f7fd1d8100000003f7f30201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,95],⟨[0],[1]⟩⟩,[(18953,.vote 5 6),(969,.successor 3),(26369,.both 5 6),(53708,.late 1 8)],0x10000002c432a719100000028d227fb110000002626d822910000002626d822910000002041f90d6100000028ec0d3d2100000023072d442100000023072d44210000001d9133bec1000000220ab622a10000001c25d70d710000001e71ed424100000018fbf3bce1000000139a6dfbc100000010e9a6e5810000000f7e4bfbd10000000c5466e3a10000001f7fd02a7100000016ea2dba010000001201cb6c010000000c013248010000000653bf19a1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,3,7,15,111],⟨[0],[1]⟩⟩,[(7065,.vote 2 3),(11552,.vote 4 5),(27128,.gap 4 6),(54255,.late 1 8)],0x100000029928da7010000002650950c6100000023824e2a01000000256424c0010000001f53e5430100000025e57ffc010000001fd5407f0100000022dd63e7010000001ccd246a010000001761cf3001000000133366490100000013b4c1850100000010aca570010000001b4912b6010000001840f6a1010000000f2893bc010000000c2077a70100000021e9006d010000001230be770100000016bcf73c810000000c207efa01000000061046d001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,7,15,127],⟨[0],[1]⟩⟩,[(54738,.vote 2 3),(6107,.successor 0),(4886,.nested 2 3),(2443,.successor 3),(31827,.late 1 8)],0x10000001deb602bc10000001deb5db5610000001aa2af7f01000000177909cd51000000142896d701000000195ddd330100000015c04f0f81000000143fe3320100000010f7345a0100000018a0264e0100000010c89ba4010000001231bb26810000000d8b92f98100000010c89ba4010000000d8b92f9810000000d68a071010000000a1ff199010000000e3a4fa4010000000aabbbbb010000000aabbbbb01000000071d27d201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,19],⟨[0],[1]⟩⟩,[(30629,.vote 2 3),(34907,.vote 3 4),(6912,.both 3 4),(3202,.successor 4),(1114,.late 1 6),(16929,.late 1 7),(6306,.slope 5 6)],0x10000000c3b9f82010000000d8613a6e10000000d0fe30f0100000008161fe001000000081619410100000004c4e9f20100000003f099270100000003f0a03e01000000031c4f730100000007abe1f98100000004c4df4f810000000247fdf4010000000173b4400100000005ce29f301000000027cf38d01000000042583698100000001a8a20e0100000006a24ecc010000000425711a01000000027cdd1c0100000001a893680100000001a893e001000000000000000,0x385200000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,23],⟨[0],[1]⟩⟩,[(39241,.vote 2 3),(32078,.vote 3 4),(5642,.both 3 4),(2613,.successor 4),(356,.late 1 6),(14370,.late 1 7),(5700,.slope 5 6)],0x100000009acb6d4a10000000aba66e8c10000000a59eed641000000064a5b6c61000000064a548bc10000000425a80d81000000039543b55100000002e8000421000000023aba4141000000064a7df9b100000003955d57d1000000023acd7d0100000000e03f3a0100000004bce07fc10000000207cd25410000000362703bd1000000015a95960100000003625dec51000000015a86f001000000015a910041000000000000000,0x18080010000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,27],⟨[0],[1]⟩⟩,[(39736,.vote 2 3),(36767,.vote 3 4),(1051,.late 1 6),(15314,.late 1 7),(7131,.slope 5 6)],0x10000000be369c5010000000ae7dc89210000000a0f34ee0100000008d151890100000006fd1cb2010000000612fe9d01000000043ec9c6010000000528e7db010000000354b3040100000006fd1cb2010000000354b30401000000026a94ef0100000001807e2d01000000049296690100000002be5a3f0100000002be5a3f0100000001d43c2a0100000002be44460100000001d42d8401000000000000000,0xa40000040000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,31],⟨[0],[1]⟩⟩,[(43577,.vote 2 3),(42443,.vote 3 4),(2503,.vote 5 6),(26,.late 1 6),(11450,.late 1 7)],0x10000000b1af84b010000000a6a918f8100000009d2a38f01000000088a4ed3010000000741fa17010000000741fa170100000005f9a55b0100000005f9a55b0100000004b1509f010000000741fa170100000004b1509f0100000004b1509f010000000368fbe3010000000665ef860100000003d6c2ea0100000003d6c2ea01000000028f2c9c0100000000017cdc01000000000000000,0x400000000000,6⟩,
  ⟨⟨[0,0,1,1,3,7,39],⟨[0],[1]⟩⟩,[(22536,.vote 3 4),(19249,.vote 4 5),(2596,.successor 2),(9363,.both 3 4),(17445,.both 4 5),(3911,.successor 5),(24900,.late 1 7)],0x10000001250abf97100000011a6510d8100000010f30092f10000000edf0090910000000fd39d12410000000c03f5c4910000000a358b431100000009bb610bb100000009161612410000000a357992f1000000091604622100000005b7380a110000000497b129210000000e4a2c1f9100000008ac40ca4100000008ac2aae1100000004b1000e0100000006bd89a4e1000000023f33c701000000023f2216e1000000000000000,0x4801000000000,5⟩,
  ⟨⟨[0,0,1,1,3,7,47],⟨[0],[1]⟩⟩,[(17196,.vote 2 3),(20157,.vote 3 4),(20960,.vote 4 5),(3032,.successor 2),(11875,.both 4 5),(5191,.successor 5),(21590,.late 1 7)],0x10000001554a431c10000001595912eb100000014e774ea610000000fd3c25dc10000000fe576e9c10000000e758d59e10000000bce151b510000000baddca9c10000000a615f2ba10000000928e18911000000064f7de711000000061b41f07100000004ae8ebfe10000000c9f206d310000000824be1391000000057f89970100000003aa5bba0100000002d96f88e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,55],⟨[0],[1]⟩⟩,[(18526,.vote 2 3),(19346,.vote 3 4),(18270,.vote 4 5),(3196,.successor 1),(12489,.both 3 4),(5473,.successor 4),(22701,.late 1 7)],0x1000000159e491091000000141e8c3151000000141e8eedd10000001043d789f10000000ec42527e10000000be98141c10000000a7c142c410000000a457a8b5100000008c5d7aaa10000000ff14cf4110000000b8e0421f100000007b396900100000005c6b0ec010000000c581aafe100000005a2eccaa1000000088f2e884100000003d9cb480100000002ff26bea1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,7,63],⟨[0],[1]⟩⟩,[(4439,.height 0),(4020,.vote 2 3),(35640,.vote 3 4),(39378,.vote 4 5),(16523,.late 1 7)],0x1000000114b0fa301000000114b1513e10000000f725592010000000ec5d088010000000ced1677010000000ced1677010000000b145c66010000000b145c6601000000093ba2550100000009aea5b1010000000762e844010000000762e84401000000058a2e3301000000093ba25501000000058a2e3301000000058a2e330100000003b1742201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,9],⟨[0],[1]⟩⟩,[(6838,.vote 1 2),(60168,.vote 2 3),(12910,.vote 4 5),(76,.nested 2 3),(95,.late 1 5),(19914,.late 1 6)],0x1000000105ceb48010000000e65894ca10000000d5d2ec1010000000b0d43fe01000000099d800b0100000008e82d960100000007cec83b8100000008d526fb0100000007c1313a810000000b1d75800100000006a8e23201000000047e5c300100000004737cfc010000000015be6801000000000d970101000000000827670100000000056f9a0100000000056f9a01000000000000000,0x41000000,5⟩,
  ⟨⟨[0,0,1,1,3,11],⟨[0],[1]⟩⟩,[(7521,.vote 1 2),(60522,.vote 2 3),(13060,.vote 4 5),(63,.nested 2 3),(79,.late 1 5),(18756,.late 1 6)],0x10000000f87b426c10000000d8edb1dc10000000c95f3a4210000000b693f5b010000000927cea601000000099c0cf301000000077eec81c1000000098e8841810000000773a898810000000a785d188100000006463c4a01000000043a3d390100000004313a1801000000000b487d210000000004853a010000000004819081000000000000000,0x112000000,5⟩,
  ⟨⟨[0,0,1,1,3,13],⟨[0],[1]⟩⟩,[(10459,.vote 1 2),(67801,.vote 2 3),(135,.both 1 2),(1971,.both 4 5),(16360,.late 1 6),(3274,.slope 4 5)],0x10000000bb0e49fb10000000966630dc1000000089616e2e100000005870b185100000004ecd48aa1000000088eef7cc100000004e5ac5a0100000003b2fa7b110000000318c452a100000006330050d100000003be271f7100000003b6feeed100000002844b7ae100000001ce9e84d100000001346926e1000000000000000,0x1c66c8c00c00000,6⟩,
  ⟨⟨[0,0,1,1,3,15],⟨[0],[1]⟩⟩,[(11436,.vote 1 2),(68125,.vote 2 3),(2550,.both 4 5),(16144,.late 1 6),(1746,.slope 4 5)],0x10000000c133ec3c100000009fcbbfd21000000092c5e2101000000074bb758710000000585e045410000000921a4a5410000000585e04541000000057b26c98100000003b7fe154100000006a43b75e100000003fe48c5e100000003fe48c5e100000002b0ac2bc100000001008b2bc1000000000000000,0xc669180300000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,1,3,19],⟨[0],[1]⟩⟩,[(15107,.vote 2 3),(1757,.vote 2 4),(2515,.vote 3 4),(7267,.successor 1),(10510,.nested 2 3),(22029,.both 3 4),(12915,.successor 4),(27900,.late 1 6)],0x1000000145bb789b1000000116bfbdbd100000012e3d9cdf10000000bf3e768b10000000a7c08b6610000000bf3de28910000000a74d594d100000006145f2391000000049c7e84210000000f32e7199100000007db85eae100000007db7a5ac1000000035972d60100000008cf460b4100000002efc5192100000002efbbd901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,23],⟨[0],[1]⟩⟩,[(30442,.vote 2 3),(23583,.vote 3 4),(3350,.successor 1),(13092,.both 3 4),(5737,.successor 4),(23796,.late 1 6)],0x1000000134ba69c4100000011b972a88100000011b97503810000000d03487dc10000000b7121b481000000087330f90100000006f42d032100000006baea5f410000000528ce65810000000de87ea54100000008f8eb63a1000000060e0433010000000409582201000000032430fa81000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,3,7,15,23,39,0,0,0,0] [0,0,1,1,3,23,0,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5))) (Vetted.join (Vetted.all validated6) (Vetted.join (Vetted.all validated7) (Vetted.all validated8)))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))) (Vetted.join (Vetted.join (Vetted.all validated12) (Vetted.all validated13)) (Vetted.join (Vetted.all validated14) (Vetted.all validated15))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated16) (Vetted.join (Vetted.all validated17) (Vetted.all validated18))) (Vetted.join (Vetted.all validated19) (Vetted.join (Vetted.all validated20) (Vetted.all validated21)))) (Vetted.join (Vetted.join (Vetted.all validated22) (Vetted.join (Vetted.all validated23) (Vetted.all validated24))) (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.all validated26)) (Vetted.join (Vetted.all validated27) (Vetted.all validated28)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated29) (Vetted.join (Vetted.all validated30) (Vetted.all validated31))) (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34)))) (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.all validated39)) (Vetted.join (Vetted.all validated40) (Vetted.all validated41))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44))) (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47)))) (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.join (Vetted.all validated49) (Vetted.all validated50))) (Vetted.join (Vetted.join (Vetted.all validated51) (Vetted.all validated52)) (Vetted.join (Vetted.all validated53) (Vetted.all validated54)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H2_R1.H3 := by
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
