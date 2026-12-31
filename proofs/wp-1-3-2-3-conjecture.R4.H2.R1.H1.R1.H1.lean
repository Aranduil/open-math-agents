import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H2_R1_H1_R1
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
def tree0 : Cover.Plan := .split [.split [.split [.leaf ⟨[0,0,0,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,0],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,0,1,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,4],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,6],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,1,15],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,0,2],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,0,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,4],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,6],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,3,15],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,0,4],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,6],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,0,7],true⟩ [⟨[],[0]⟩]],.split [.split [.split [.leaf ⟨[0,0,0,1,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,25],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,29],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,1,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,0,1,2],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,0,1,3,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,3,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,0,1,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,1,15],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,0,2,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,14],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,2,15],false⟩ [⟨[0],[]⟩]],.split [.split [.leaf ⟨[0,0,0,3,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,1,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,0,3,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,3,15],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,0,4],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,6],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,0,7],false⟩ [⟨[0],[]⟩]],.split [.split [.leaf ⟨[0,0,1,0,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,8],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,10],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,0,15],true⟩ [⟨[],[0]⟩]],.split [.split [.leaf ⟨[0,0,1,0,1,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,25],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,29],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,1,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,0,2],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,0,3,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,5],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,0,3,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,7,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,0,3,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,3,31],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,0,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,5],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,0,5,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,29],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,7,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,0,5,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,29],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,5,31],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,0,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,3],false⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,0,7,5,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,37],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,45],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,5,63],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,0,7,7,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,31],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,39],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,47],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,55],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,7,63],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,0,7,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,7,31],false⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,0,8],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,10],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,0,15],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,1,0],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,0,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,2],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,3],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,5],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,7],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,9],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,11],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,13],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,15],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,16],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,17],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,18],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,19],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,21],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,23],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,25],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,27],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,29],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,0,31],false⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,1,1,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,17],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,21],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,25],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,29],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,1,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,2,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,3],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [] [0,0,1,1,2,3,39,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,0,0],⟨[],[0]⟩⟩,[(14540,.height 4),(20002,.vote 1 2),(26302,.vote 2 3),(19253,.vote 3 4),(3798,.nested 1 2),(6837,.nested 2 3),(9268,.nested 3 4)],0x10000000b14c2f00100000006b80fb1810000000599563441000000036b03e8010000000573e4a20100000002ccb441e100000002cca68641000000012daa9001000000065e18b001000000032f10018100000002a72bcc41000000010faec801000000032f0c5801000000010fb27181000000010fa77501000000000000000,0x3190,6⟩,
  ⟨⟨[0,0,0,0],⟨[0],[]⟩⟩,[(8424,.height 3),(18882,.vote 0 1),(30952,.vote 1 2),(40261,.vote 2 3),(283,.nested 0 1),(509,.nested 1 2),(690,.nested 2 3)],0x1000000056c4c0d8100000003c609e8810000000389504101000000021faa778100000001e2f8230100000001e306c90100000001ba8b0401000000007959ac81000000003cab0181000000003296226100000000143a3901000000003cab01810000000014368f8100000000143de281000000000000000,0x8d832,6⟩,
  ⟨⟨[0,0,0,1,0],⟨[],[0]⟩⟩,[(19657,.height 5),(795,.vote 1 2),(18234,.vote 2 3),(11605,.vote 3 4),(19024,.vote 4 5),(654,.nested 1 2),(5596,.nested 2 3),(11120,.both 3 4),(13315,.nested 4 5)],0x10000000fdbc237c10000000e2ca0778100000009ec17fd4100000008813523010000000910e405c10000000716529d2100000005ab7fc3c100000004409f8c8100000007164abd81000000038b2e8681000000038b28aa81000000016ae46401000000097abe75c100000008810ee78100000004f5f89f41000000044087f70100000004d036d9c1000000038b17a321000000022044c9c1000000016ad6c48100000004408a9a01000000016ada6e01000000016ad5be01000000000000000,0xc00,4⟩,
  ⟨⟨[0,0,0,1,0],⟨[0],[]⟩⟩,[(9544,.height 4),(24658,.vote 0 1),(24279,.vote 1 2),(16998,.vote 2 3),(9622,.vote 3 4),(317,.nested 0 1),(2717,.nested 1 2),(5399,.both 2 3),(6465,.nested 3 4)],0x100000006e1d354e100000004d13524d1000000042116ef2100000004d14914910000000370eeac7100000002c0b3647100000002108cbce10000000370e6eb5100000001b8712bb100000001b878ece100000000b02e8a0100000006319e96c10000000421192ce100000002689241d100000002108b512100000002c0bc8c3100000001b87a537100000001083f0b7100000000b02fa8e100000002108a324100000000b02bff6100000000b0323381000000000000000,0x1a008928,6⟩,
  ⟨⟨[0,0,0,1,1],⟨[],[0]⟩⟩,[(8355,.height 5),(26877,.vote 1 2),(24946,.vote 2 3),(18833,.vote 3 4),(8578,.vote 4 5),(2197,.nested 2 3),(4604,.both 3 4),(5610,.nested 4 5)],0x1000000083402fd01000000062324b20100000003848e1ac100000003aea9068100000003e83c51e10000000311935f810000000210d4154100000001d751a08100000003117f1f210000000188b41de10000000188c3ca61000000009d11f60100000003aedcda0100000001d77324810000000188e67881000000009d2db48100000001d753bc81000000009d17bb81000000009d244581000000000000000,0x100120a000,6⟩,
  ⟨⟨[0,0,0,1,2],⟨[],[0]⟩⟩,[(6824,.height 4),(3763,.height 5),(32865,.vote 1 2),(30445,.vote 2 3),(18791,.vote 3 4),(3599,.vote 4 5),(201,.nested 1 2),(100,.successor 2),(3412,.both 3 4)],0x100000009cd807b010000000758c2fb0100000005b5b5e72100000004e98dc78100000003af0ef6c100000002dd77cd81000000034666f8c10000000274c87c8100000003464e4641000000020bfb1321000000013a57310100000000d1993a0100000002dd9ad3c10000000274c21981000000013a67e7c100000000d196088100000000d1960881000000000000000,0x5020,5⟩,
  ⟨⟨[0,0,0,1,3],⟨[],[0]⟩⟩,[(7235,.height 5),(24547,.vote 1 2),(33278,.vote 2 3),(19762,.vote 3 4),(8107,.vote 4 5),(8,.successor 2),(2467,.both 3 4),(4596,.both 4 5)],0x1000000073392d441000000058ac013610000000402dafb5100000003c438df2100000002952e3af1000000021b63fca1000000025af29a7100000001eb47b66100000002673f23710000000191c4bb3100000000ec66994100000000a9e05e8100000001c697c3a1000000009786f961000000009789d0e1000000000000000,0x2010090200,6⟩,
  ⟨⟨[0,0,0,1,4],⟨[],[0]⟩⟩,[(12612,.height 4),(20429,.height 5),(6169,.vote 1 2),(43115,.vote 2 3),(11014,.nested 2 3),(5507,.successor 3),(1155,.slope 4 5)],0x100000015b786868100000010ecaedec10000000d02fd27810000000a0ac5ad0100000011b2563c410000000d8652fb0100000009d3b28e01000000075ec5ea810000000ac52af601000000049da18f0100000007b16bc0c10000000313c10a010000000af262e38100000007b16bc0c1000000049da18f010000000313c10a010000000313c85d01000000000000000,0x71240,6⟩,
  ⟨⟨[0,0,0,1,5],⟨[],[0]⟩⟩,[(9282,.height 4),(22120,.height 5),(9901,.vote 1 2),(39193,.vote 2 3),(10468,.nested 2 3),(5234,.successor 3),(3802,.slope 4 5)],0x1000000151748cc010000001015c52b810000000c049b5401000000090a480e0100000010f3102bc10000000c192bfa01000000092c69d901000000063fbdb1010000000a3c6932010000000463023c01000000074fc0b38100000002ecac2801000000074fc0b38100000002ecac280100000002ecbace01000000000000000,0xc220,5⟩,
  ⟨⟨[0,0,0,1,6],⟨[],[0]⟩⟩,[(5470,.height 4),(17990,.height 5),(12328,.vote 1 2),(57952,.vote 2 3),(6260,.slope 4 5)],0x10000000e6b93f2010000000b24953b01000000084ce1ba0100000006fd48a4010000000badd3820100000006fd48a40100000005adaf8e01000000045e167801000000068dfd6e0100000003eecb420100000003eecb4201000000029f322c0100000003eecb4201000000029f322c01000000000000000,0x600000,5⟩,
  ⟨⟨[0,0,0,1,7],⟨[],[0]⟩⟩,[(5530,.height 4),(18064,.height 5),(12468,.vote 1 2),(57671,.vote 2 3),(6267,.slope 4 5)],0x10000000e80a9e5010000000b34e05f8100000009aea5b101000000070b9e13010000000bc5b73b01000000070b9e1301000000070b9e130100000004689675010000000697930b0100000003f48b6d0100000003f48b6d0100000002a3079e0100000002a3079e01000000000000000,0x180000,5⟩,
  ⟨⟨[0,0,0,1,9],⟨[],[0]⟩⟩,[(24605,.height 5),(19678,.vote 2 3),(6506,.vote 3 4),(7109,.successor 1),(9478,.nested 2 3),(19866,.both 3 4),(12757,.successor 4)],0x1000000128999b1a100000011368142410000000a97c6be610000000944babec10000000a97bd352100000008d3ba2121000000054bdf282100000003f8df98410000000d3db9cfe1000000069ee17bd1000000069ed5904100000002a5f2b00100000007f1d5298100000002a5f4e64100000002a5eb5d01000000000000000,0x42,4⟩,
  ⟨⟨[0,0,0,1,11],⟨[],[0]⟩⟩,[(19414,.height 5),(37179,.vote 2 3),(20775,.vote 3 4),(4049,.successor 1),(11316,.both 3 4),(7267,.successor 4)],0x1000000104a7202410000000eef054f810000000adc4a3bc10000000980d2e68100000006c9ab8401000000056e2a6f21000000056e2275410000000412a07d810000000adc54de4100000006c9b1b821000000041295db0100000002b70e920100000002b7193481000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,1,13],⟨[],[0]⟩⟩,[(47649,.height 5),(11508,.vote 2 3),(27228,.nested 2 3),(13614,.successor 3)],0x1000000223bbe11010000001e6dfe48010000001304beed010000000f36ff24010000001e6dfe4801000000195ba93c010000000f36ff24010000000b693f5b010000001aa03e7f010000000b693f5b010000001304beed01000000079b7f9201000000079b7f9201000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,0,1,15],⟨[],[0]⟩⟩,[(34823,.height 5),(65177,.vote 2 3)],0x10000001b3e0ee3010000001759c39e0100000013757859010000000f912d140100000013757859010000000f912d14010000000f912d14010000000bace1cf0100000013757859010000000bace1cf010000000bace1cf0100000007c8968a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,2],⟨[],[0]⟩⟩,[(21578,.height 4),(69714,.vote 1 2),(8682,.vote 3 4),(12,.nested 1 2),(14,.both 3 4)],0x10000000e762aa65100000009cf1364a1000000077e4347e1000000077c1df6e10000000c0c44f761000000073a321d6100000004d3ad6ec100000004d1f5fac1000000000225d8f10000000000dc26c10000000000dbba01000000000000000,0x44c0,5⟩,
  ⟨⟨[0,0,0,3,0],⟨[],[0]⟩⟩,[(29591,.height 5),(19070,.vote 1 2),(22377,.vote 4 5),(6692,.wait 3 4 3),(18016,.nested 4 5),(4255,.slope 3 4)],0x10000001557d505410000000f979b87810000000f979b87810000000bbf2101410000000f85acbe010000000a5922b6010000000a5922b60100000007c2ddb2010000000677cbd7c1000000029653aa010000000afe865d4100000007d4a0898100000007d4a0898100000005474fd841000000067787eb0100000003e1518d0100000003e1518d010000000296365e0100000002964f6901000000000000000,0x20,3⟩,
  ⟨⟨[0,0,0,3,0],⟨[0],[]⟩⟩,[(19927,.height 4),(42334,.vote 0 1),(18246,.vote 3 4),(4638,.wait 2 3 2),(12129,.nested 3 4),(2726,.slope 2 3)],0x10000000a87fdb4810000000a87fdb48100000007f4116b010000000a751fa0c100000006f8c1954100000006f8c19541000000053a928f81000000045b9669a100000001be3484010000000768515b21000000054d602881000000054d60288100000003988e2101000000045b67d2c1000000029d3e4b41000000029d3e4b4100000001be29878100000001be43d081000000000000000,0x20040,4⟩,
  ⟨⟨[0,0,0,3,1],⟨[],[0]⟩⟩,[(16093,.height 5),(51219,.vote 1 2),(16907,.vote 4 5),(3320,.wait 3 4 3),(9807,.nested 4 5),(2653,.slope 3 4)],0x10000000ae7e7c561000000085a077bc100000007c3af0801000000063e8ccc8100000007e1cd01c1000000059ebad1c1000000051270834100000004370c928100000003831b31010000000167b014010000000422fd0cc100000002bb5a6781000000021b829fc10000000167ac6a81000000016798e001000000000000000,0x802100,4⟩,
  ⟨⟨[0,0,0,3,2],⟨[],[0]⟩⟩,[(10312,.height 3),(14505,.height 4),(12408,.height 5),(48270,.vote 1 2),(12408,.nested 1 2),(2097,.slope 3 4)],0x100000012e4e368810000000c7b04ce0100000013f2b61d810000000be50ee9810000000d2c759c0100000006eefa88010000000d4a0ada0100000006eefa880100000006ef0cd78100000002c5fdd0010000000ce622ae0100000006590fa00100000007a079fc0100000002c5fdd00100000002c60c7601000000000000000,0x800,4⟩,
  ⟨⟨[0,0,0,3,3],⟨[],[0]⟩⟩,[(7822,.height 3),(4993,.height 4),(13151,.height 5),(56760,.vote 1 2),(3982,.vote 4 5),(7963,.nested 1 2),(4150,.nested 4 5),(1179,.slope 3 4)],0x10000000e02f7dae100000009b8b5fc410000000e7b89074100000009644a0c0100000009ef3a48c100000005b2922a4100000009b3c68ec100000005b2872dc100000005079a770100000002030a960100000004b34f7c41000000020311e90100000002030a9601000000000000000,0x2240,5⟩,
  ⟨⟨[0,0,0,3,4],⟨[],[0]⟩⟩,[(14835,.height 4),(14835,.height 5),(48570,.vote 1 2),(21759,.vote 2 3)],0x1000000158da035010000000eebe511010000000e5e6ace010000000b0d8d3c010000000e17adac810000000b0d8d3c010000000b0d8d3c01000000084a29ed0100000004f94c5b010000000350dd9201000000084a29ed0100000004f94c5b0100000004f94c5b010000000350dd9201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,3,5],⟨[],[0]⟩⟩,[(12522,.height 4),(12522,.height 5),(43594,.vote 1 2),(31362,.vote 2 3)],0x100000012315846010000000c9850ce010000000c50aa0801000000095461c8010000000c9850ce01000000095461c80100000009cbcd120100000006ff4956010000000432c59a0100000002cc83bc010000000432c59a0100000002cc83bc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,3,6],⟨[],[0]⟩⟩,[(21417,.height 4),(21417,.height 5),(35749,.vote 1 2),(21417,.nested 1 2)],0x10000001a16ec71810000000f5191e0010000001b86921e810000000ff4f7f40100000016bd1488810000000bf7b9f70100000016f0246ec10000000bf7b9f701000000072e3c610100000004c97d96010000000d2a195c8100000004c97d9601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,3,7],⟨[],[0]⟩⟩,[(17137,.height 4),(17137,.height 5),(48589,.vote 1 2),(17137,.nested 1 2)],0x100000014e032fd810000000c41e0e00100000016066012810000000cc49f94010000001231c9cc81000000099377af010000001231c9cc81000000099377af0100000005bee1690100000003d496460100000003d4964601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,3,11],⟨[],[0]⟩⟩,[(27987,.height 5),(58647,.vote 1 2),(13366,.wait 3 4 3)],0x100000011044297210000000e90d022810000000e90d022810000000ce27f78c10000000b4c43ec010000000807a51e010000000807a51e01000000066555b7010000000be7788aa100000006416dd20100000003448c3681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,3,15],⟨[],[0]⟩⟩,[(34823,.height 5),(65177,.vote 1 2)],0x10000001b3e0ee301000000137578590100000013757859010000000f912d14010000001759c39e010000000f912d14010000000f912d14010000000bace1cf010000000bace1cf0100000007c8968a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,4],⟨[],[0]⟩⟩,[(41539,.height 4),(18457,.gap 1 3),(2875,.nested 1 3),(17641,.nested 2 3),(19487,.successor 3)],0x10000001b1c0a6401000000106e166c41000000106e0b6fc10000000764cbaa01000000162e0b1a010000000c5282a0610000000c527978a100000004edd358010000000c526bbd0100000004edc85b8100000004edc10881000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,0,5],⟨[],[0]⟩⟩,[(37413,.height 4),(8897,.vote 1 2),(21622,.vote 2 3),(21379,.nested 2 3),(10689,.successor 3)],0x10000001ae0217a0100000014e7edfe810000000bf23f608100000008f5ae9e0100000014e7b8e4c10000000eeee1882100000008f5bd440100000005f928d80100000005f9252e81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,0,6],⟨[],[0]⟩⟩,[(40973,.height 4),(4395,.vote 1 2),(24832,.nested 1 2),(19866,.nested 2 3),(9933,.successor 3)],0x10000001bc08e7ac10000000de04827c100000017206900010000000a682f4001000000181bed6d810000000a6836930100000011584ec00100000006f01f800100000006f01f8001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,0,7],⟨[],[0]⟩⟩,[(29335,.height 4),(58669,.vote 1 2),(11996,.vote 2 3)],0x100000015ae7fbc010000000f1fefd2010000000d1d1fd40100000009d5d7df01000000106467c90100000009d5d7df0100000009d5d7df01000000068e8fea01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,0,1,1,1],⟨[0],[]⟩⟩,[(6979,.height 5),(13579,.vote 0 1),(24425,.vote 1 2),(18093,.vote 2 3),(13227,.vote 3 4),(9566,.vote 4 5),(1626,.nested 1 2),(3407,.both 2 3),(4151,.nested 3 4),(4947,.nested 4 5)],0x100000006d03db8610000000418507b91000000048ad573a1000000046eb9ca9100000003dc77721100000002d7af373100000002b9ba21e100000003a22c4d6100000002455f23110000000245730361000000015cdbdc8100000003dc4bf5c10000000245576da1000000020b47e9d10000000122b1131100000002454fd6b10000000122a357710000000122b737c1000000007445a001000000048ae1986100000002b9bef3a1000000024583c211000000015ce941e100000002455d92510000000122b113110000000122c4f3610000000074509c8100000002b99f2661000000015ccd1e210000000122ba3ad100000000744808e1000000015cc70bc100000000743d0c6100000000744cf301000000000000000,0x2064090006321032400200000,7⟩,
  ⟨⟨[0,0,0,1,1,2],⟨[0],[]⟩⟩,[(4504,.height 4),(1809,.height 5),(24073,.vote 0 1),(30574,.vote 1 2),(19367,.vote 2 3),(10879,.vote 3 4),(4413,.vote 4 5),(1685,.both 2 3),(2696,.nested 3 4)],0x100000005a8e490a1000000044ad93e31000000040aeb9661000000030e48ff1100000002a0b41f2100000002da877c11000000026cf29c2100000002ba9bf45100000002057a03a1000000016a3bef0100000001367a6c0100000003084945c1000000020586bd71000000015906ba310000000102c4c421000000019e0682510000000102c4c421000000009b448901000000006783060100000002790ba331000000026cdf7e6100000001703ce7110000000136698a210000000102b274a100000000677460010000000136825e61000000006780ca21000000006780ca21000000000000000,0x1434894510810003402000804a0004045010000002,8⟩,
  ⟨⟨[0,0,0,1,1,3],⟨[0],[]⟩⟩,[(3839,.height 4),(1542,.height 5),(24114,.vote 0 1),(28802,.vote 1 2),(20040,.vote 2 3),(12529,.vote 3 4),(5401,.vote 4 5),(1436,.both 2 3),(2298,.nested 3 4)],0x100000004d300988100000003a8a548c1000000037225a881000000029ad1e741000000023d68aa81000000026eb3f54100000002114ab88100000002536fa9a100000001b910d4610000000134c2f8010000000108a506010000000295b2e98100000001b924d32100000001261dfac100000000dc9691a10000000160deefc100000000dc8d69e1000000008459d60100000000583be40100000002113618810000000108970c8100000000dc7b1a6100000000582d3e010000000108ae5e8100000000583c90810000000058353d81000000000000000,0x56092905144008010190080028388008404642240000002,9⟩,
  ⟨⟨[0,0,0,1,1,4],⟨[0],[]⟩⟩,[(5753,.height 4),(4474,.height 5),(18137,.vote 0 1),(38362,.vote 1 2),(18640,.vote 2 3),(8242,.vote 3 4),(2557,.nested 1 2),(1278,.successor 2),(2557,.nested 3 4)],0x1000000083707dac100000005b6fdc1c1000000055b8d8dc100000006dbaf42e1000000055b9e0881000000045b91f0010000000392669be100000003edb230e100000002618599010000000336f7524100000001c931040100000005001606c100000002db7c21c10000000336fcd08100000001c93597e1000000027ff7c981000000011241f60100000001c93597e100000000b6e0680100000004db9e64e100000003926b2fc100000002b6f31ac10000000224a4e18100000001c93597e100000000b6e0680100000001c93a2bc100000000b6e4118100000000b6e41181000000000000000,0x4703b603175929b2a08000,7⟩,
  ⟨⟨[0,0,0,1,1,5],⟨[0],[]⟩⟩,[(4794,.height 4),(3729,.height 5),(22871,.vote 0 1),(37306,.vote 1 2),(17512,.vote 2 3),(8461,.vote 3 4),(2131,.nested 1 2),(1065,.successor 2),(2131,.nested 3 4)],0x100000006d891d6410000000535781a610000000476f8b54100000005d59c808100000004770cd98100000003c02608e100000002fa03fd2100000003462965a100000001fbf7100100000002adda00c1000000017d044881000000042ade49410000000261a5f24100000002adea7b81000000017d120421000000021565128100000000e4988201000000017d12042100000000986f700100000002f9ff694100000001c92d5a81000000017cffb4a1000000009860ca01000000017d0d704100000000986bc68100000000986bc681000000000000000,0x238076b800cb3149a0000000,7⟩,
  ⟨⟨[0,0,0,1,1,6],⟨[0],[]⟩⟩,[(4823,.height 4),(2679,.height 5),(25276,.vote 0 1),(38918,.vote 1 2),(18584,.vote 2 3),(7576,.vote 3 4),(2143,.nested 3 4)],0x10000000649ca52c100000004ca8ac041000000047dddd84100000004924b564100000003cafcff8100000003a73d630100000002fe97dd21000000028b91c20100000001ff10850100000001ff108501000000017f4e38810000000397b62ac1000000026523804100000001fef50dc1000000017f375521000000017f3be90100000000e5f0bf0100000000e5f0bf0100000000994b2a010000000246a3e24100000001cbfb2081000000009959d0010000000099478081000000000000000,0x220e01ac01041000004000,6⟩,
  ⟨⟨[0,0,0,1,1,7],⟨[0],[]⟩⟩,[(4353,.height 4),(2418,.height 5),(25131,.vote 0 1),(39947,.vote 1 2),(17945,.vote 2 3),(8272,.vote 3 4),(1935,.nested 3 4)],0x100000005aceba1c100000004bac28761000000040dcce1410000000420325a41000000036c5128810000000367ba896100000002b3d957a1000000024c06ab0100000001cd32680100000001cd3268010000000159e5ce01000000033e4dfbc100000002298b274100000001cd42e2c10000000159f389a10000000159e5ce0100000000cf89e20100000000cf89e201000000008a5bec01000000019f1ec081000000008a5bec01000000008a66e881000000000000000,0x68076600410200040094000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,0,1,1,9],⟨[0],[]⟩⟩,[(3050,.height 4),(5418,.height 5),(18768,.vote 0 1),(27895,.vote 1 2),(26546,.vote 2 3),(8401,.vote 3 4),(2440,.nested 1 2),(5114,.both 2 3),(2369,.successor 3)],0x1000000077f82f2410000000439db596100000004c57e33c1000000052e4099210000000451320fa100000002cb6c872100000002b9ff3141000000051ccfb7c10000000311412c61000000031143d50100000001b43c0681000000046e2924410000000262aa21c10000000245a0dba10000000105b0db41000000036885ee2100000001b439cf5100000001b43c068100000000ae7716010000000368983da100000001b44c1ed100000001b44e560100000000ae85bc01000000020b8da88100000000ae83f64100000000ae85bc01000000000000000,0xc74cc2182846c8c002000,6⟩,
  ⟨⟨[0,0,0,1,1,11],⟨[0],[]⟩⟩,[(3185,.height 4),(4559,.height 5),(18288,.vote 0 1),(34461,.vote 1 2),(27958,.vote 2 3),(7209,.vote 3 4),(2967,.both 2 3),(1374,.successor 3)],0x1000000071e523ee100000004fba6941100000004fba0e42100000004270da8b1000000038f2b6bb100000003340ea0b100000002d8ef896100000004823eac2100000003341e5e11000000025f7d940100000001c79e2f0100000003ea3583e1000000027dc36f21000000016c6d99b10000000111515a6100000002d8ffd27100000001c79f8c3100000001115ee90100000000b63f460100000001c79f8c3100000000b63f460100000000b6405d61000000000000000,0x1f00b13058a9180000,9⟩,
  ⟨⟨[0,0,0,1,1,13],⟨[0],[]⟩⟩,[(3381,.height 4),(4915,.height 5),(18102,.vote 0 1),(32429,.vote 1 2),(26199,.vote 2 3),(9460,.vote 3 4),(2705,.nested 1 2),(1920,.both 2 3),(889,.successor 3)],0x10000000704837881000000051e19f00100000004c0193101000000067b4585e1000000050ce3394100000003d61b5601000000033d28f101000000043aacbbe1000000029d8ddc01000000039df682410000000211ca3881000000039deed181000000021afae80100000002c8801f41000000015981060100000002b7b6e1810000000134b614010000000211cecc6100000000e65e9c0100000001e3ac7ee100000000c1765e0100000000c17a0781000000000000000,0x4001006050008000,6⟩,
  ⟨⟨[0,0,0,1,1,15],⟨[0],[]⟩⟩,[(3582,.height 4),(3582,.height 5),(16094,.vote 0 1),(38480,.vote 1 2),(27612,.vote 2 3),(10650,.vote 3 4)],0x10000000667b5a001000000059abeec0100000004cdc8380100000005121a74010000000400d184010000000400d184010000000333dad0010000000367187d0100000002ab36580100000002ab365801000000020068c20100000002cd5f7601000000020068c2010000000199ed68010000000133720e01000000020068c2010000000133720e010000000133720e0100000000ccf6b40100000000ccf6b401000000000000000,0xe000200c140020000,7⟩,
  ⟨⟨[0,0,0,1,1,17],⟨[0],[]⟩⟩,[(27209,.height 5),(7915,.vote 3 4),(8317,.successor 0),(12118,.gap 1 4),(11289,.both 2 3),(18062,.nested 3 4),(15090,.successor 4)],0x100000012e19c69610000000df80368710000000c930cd6510000000df7f88bd10000000c92ff4281000000088d1e5dd1000000079f2548a10000000ee5e93bc100000009077e5df100000009076e130100000004102e9f0100000012f5fb31710000000c307584610000000c3065397100000006c59525810000000c307035f100000006c59e4d4100000006c590b98100000002b5746a010000000c305f8b6100000006c59069d100000006c582d60100000002b5694da100000006c58bfdc100000002b570a0a100000002b565c401000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,0,1,1,19],⟨[0],[]⟩⟩,[(23821,.height 5),(8356,.vote 1 2),(22051,.vote 3 4),(2543,.successor 0),(12715,.both 2 3),(20343,.nested 3 4),(10172,.successor 4)],0x10000001461017461000000107eda59110000001011c11fd10000000beb5521b10000000ba295dbe10000000a64d135310000000a1c11ef610000000da2b8b2a10000000a2b744ed1000000061a135b8100000004938f6f010000001238bb16710000000dba7f2b610000000a2b47c09100000007a07489710000000b1a7463d100000007a08b6cd1000000049380c901000000030d00860100000007a07ea751000000030cf64e61000000030d089de1000000000000000,0x240000,4⟩,
  ⟨⟨[0,0,0,1,1,21],⟨[0],[]⟩⟩,[(29061,.height 5),(12609,.vote 3 4),(13721,.nested 1 2),(1010,.successor 2),(10900,.both 2 3),(21800,.nested 3 4),(10900,.successor 4)],0x100000017006179e10000000f55948c210000000f55948c210000001515a731c10000001515a9c2010000000d6adcd4410000000d6added810000000f5596032100000007aac973210000000cc750aa4100000005c01507010000001515af40410000000cc7510801000000114047df0100000009957b20210000000cc7533a8100000005c017398100000009957cf4e100000003d5635a0100000009957fb40100000003d5658c8100000003d5670381000000000000000,0x40,4⟩,
  ⟨⟨[0,0,0,1,1,23],⟨[0],[]⟩⟩,[(24036,.height 5),(20336,.vote 1 2),(7675,.vote 2 3),(27352,.vote 3 4),(13735,.nested 3 4),(6867,.successor 4)],0x100000014cd0fa32100000012a34ca30100000011987db82100000010e27f72c10000000f598779010000000ef74d99410000000d6e559f810000000b83201c8100000007acc3bc8100000007acc3bc8100000005c191e30100000012e20268a10000000da649f6c10000000ccab495c1000000099806fb2100000009980b8f0100000005c1a0890100000005c1a0890100000003d66b060100000003d6675c81000000000000000,0x41000,4⟩,
  ⟨⟨[0,0,0,1,1,25],⟨[0],[]⟩⟩,[(22566,.height 5),(7032,.vote 1 2),(8846,.successor 0),(9388,.nested 1 2),(19677,.both 2 3),(21661,.nested 3 4),(10831,.successor 4)],0x1000000116950a3910000000c4c3fc8110000000afc8d45010000000c4c3bfaf10000000afc8977e1000000070d4526f100000005bd8b2d410000000f9b18026100000008be5cd6b100000008be57230100000003ef47c50100000012adbb0c710000000b0ccc1fc10000000b0cc66c1100000005e95e03a10000000cfb78ecb1000000068eb94961000000068eb48901000000029f7b6a0100000007bc812561000000029f7f3721000000029f7b6a01000000000000000,0x4,4⟩,
  ⟨⟨[0,0,0,1,1,27],⟨[0],[]⟩⟩,[(19909,.height 5),(13669,.vote 1 2),(28407,.vote 3 4),(5512,.successor 0),(12259,.both 2 3),(13496,.nested 3 4),(6748,.successor 4)],0x100000010ffec2e210000000eb560b4910000000c808464310000000a4bd5377100000008d33ccae100000008d34b2c71000000075ab2bfe10000000dda4f3ea100000009ce2dc85100000005e2282c0100000004699e21010000000f9fb2e8610000000b3e25a001000000076c68931100000005a504d9e10000000b55408751000000075aa0929100000004699e210100000002f114160100000002f105f8e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,1,1,29],⟨[0],[]⟩⟩,[(25647,.height 5),(2434,.vote 1 2),(15343,.vote 3 4),(6093,.successor 0),(14549,.nested 1 2),(13553,.both 2 3),(14920,.nested 3 4),(7460,.successor 4)],0x1000000134f27ac510000000e3a5b95310000000c3206ba110000001453489b010000001146cc3ee10000000c320276d10000000a29adf6a10000001042a65721000000082158ee010000000d8cd4a141000000061900b30100000012fa9fbc7100000009d529c1910000000f239788d10000000775a7c2a10000000e181d69d1000000061902d4a10000000a299e19610000000410ab22010000000410a02581000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,0,1,1,31],⟨[0],[]⟩⟩,[(20604,.height 5),(41208,.vote 1 2),(10369,.vote 2 3),(27819,.vote 3 4)],0x100000013985fe50100000011470e3f010000000f8de67481000000101e656c010000000dd0e938010000000dd0e938010000000b836d04010000000dd0e938010000000935f0d0010000000935f0d00100000006e8749c010000000f8de674810000000af2ee0c810000000935f0d00100000006e8749c010000000b836d040100000006e8749c0100000006e8749c01000000049af86801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,1,2],⟨[0],[]⟩⟩,[(302,.height 3),(5025,.height 4),(28904,.vote 0 1),(25594,.vote 1 2),(22132,.vote 2 3),(17894,.vote 3 4),(3,.nested 0 1),(147,.both 2 3)],0x100000004ac7b2861000000040e4e4051000000037a9a56a1000000036bff28f100000002d7f9e1e100000002dca8d2f100000002488d92e100000001c5b3a03100000001319793c100000001af20a701000000011f886601000000001ff0db51000000001c0124a1000000000dd3d3f100000000097cc6e100000000090796e1000000000000000,0x1d4f6007f538fcb17ffd34ffe5e2fffa47fc3fff0e,25⟩,
  ⟨⟨[0,0,0,1,3,1],⟨[0],[]⟩⟩,[(4747,.height 5),(22562,.vote 0 1),(27867,.vote 1 2),(21773,.vote 2 3),(9412,.vote 3 4),(6272,.vote 4 5),(96,.successor 1),(1409,.both 2 3),(2626,.both 3 4),(3234,.nested 4 5)],0x100000004bc26a5a1000000034f3670710000000361dfaa2100000002a0a4a811000000025e031501000000023f278ad1000000020789df61000000025df05b1100000001b0e0c1d1000000015a48c3210000000103c0be4100000001b0ec5db100000000d87a329100000000d867af810000000056931601000000030b4737a10000000207935221000000012f0048010000000103d09d61000000015a38b43100000000d8710ad10000000081d90c2100000000569a92410000000103c39b6100000000569b78e100000000568ca9a1000000000000000,0x84e43164800130490040001c0dc90881dc888612400,8⟩,
  ⟨⟨[0,0,0,1,3,2],⟨[0],[]⟩⟩,[(6053,.height 5),(31684,.vote 0 1),(24609,.vote 1 2),(17448,.vote 2 3),(6321,.vote 3 4),(4561,.vote 4 5),(1827,.both 2 3),(3404,.both 3 4),(4092,.nested 4 5)],0x100000005da3ca16100000004c1e5f451000000046232922100000002edb8c0f1000000027fd09c210000000325528d7100000002a14e356100000002c8ac85a1000000023114b0f10000000178004dc10000000150a39981000000023122a98100000001188eb9f100000001188b2c91000000007035960100000002c8f4d15100000002a15c3a21000000019c9700710000000150ad736100000001188eb9f10000000070386d810000000150b2f1a100000000703c9861000000007039c0e1000000000000000,0x200000828104201884440206,7⟩,
  ⟨⟨[0,0,0,1,3,3],⟨[0],[]⟩⟩,[(4137,.height 5),(23644,.vote 0 1),(27342,.vote 1 2),(20573,.vote 2 3),(10793,.vote 3 4),(8712,.vote 4 5),(940,.both 2 3),(1752,.both 3 4),(2106,.nested 4 5)],0x100000004276b1681000000033da9fac1000000032b6c1281000000026bbae2410000000215ec8a81000000024cfd55410000000209ee5881000000020f823d2100000001b2e6c0e10000000153ab1e0100000001222e36010000000169e7f62100000000d97fd8a100000000d971b5e1000000007436fa01000000015a902a8100000000ad496a8100000000905d4fe10000000039c0420100000000ad4f64810000000039c8e6810000000039bd9781000000000000000,0x6428800003000006b2680904d9448204364010002,9⟩,
  ⟨⟨[0,0,0,1,3,4],⟨[0],[]⟩⟩,[(2998,.height 3),(2998,.height 4),(2998,.height 5),(30911,.vote 0 1),(36612,.vote 1 2),(19010,.vote 2 3),(4472,.vote 3 4)],0x100000007093e2a0100000005b226220100000005069a1e0100000004943cc60100000003af821601000000043e76c4010000000359bc14010000000303f61201000000023bd2b801000000023bd2b80100000001acde0a0100000002ae30100100000001acde0a01000000010152060100000000ab8c04010000000303f6120100000002586a0e0100000002ae3010010000000202a40c01000000010152060100000000ab8c040100000000ab8c0401000000000000000,0x7165006460400,6⟩,
  ⟨⟨[0,0,0,1,3,5],⟨[0],[]⟩⟩,[(2517,.height 3),(2517,.height 4),(2517,.height 5),(30269,.vote 0 1),(39362,.vote 1 2),(18158,.vote 2 3),(4660,.vote 3 4)],0x100000005e8403b010000000510370e0100000004382de10100000003f02ad201000000031821a50100000003a827c30100000002d01e960100000002881b870100000001e014640100000001e014640100000001680f4b01000000024018780100000001680f4b0100000000d8092d010000000090061e0100000001f815690100000001b0125a0100000000d8092d010000000090061e010000000090061e01000000000000000,0x346cc01ca3808810002,7⟩,
  ⟨⟨[0,0,0,1,3,6],⟨[0],[]⟩⟩,[(2374,.height 3),(2374,.height 4),(2374,.height 5),(28710,.vote 0 1),(38990,.vote 1 2),(18532,.vote 2 3),(6647,.vote 3 4)],0x10000000592559a010000000482a6d20100000003facf6e01000000043ebb2001000000035c542401000000035c54240100000002a734f401000000026349420100000001c4cdf80100000001db71de0100000001539a7a01000000021f5d900100000001539a7a0100000000cbc316010000000087d76401000000021f5d90010000000197862c010000000087d764010000000087d76401000000000000000,0x18cb800699022820002,7⟩,
  ⟨⟨[0,0,0,1,3,7],⟨[0],[]⟩⟩,[(1881,.height 3),(1881,.height 4),(1881,.height 5),(23513,.vote 0 1),(37173,.vote 1 2),(21560,.vote 2 3),(9792,.vote 3 4),(2320,.vote 4 5)],0x1000000050b948801000000046a21f70100000003c8af66010000000392de8b0100000002f16bfa0100000003273cd5010000000285ca440100000001e457b3010000000178b5fd0100000001ae86d8010000000142e5220100000001ae86d801000000010d14470100000000a1729101000000006ba1b6010000000142e52201000000006ba1b601000000006ba1b601000000000000000,0x18940511004400a0c0c0002,7⟩,
  ⟨⟨[0,0,0,1,3,9],⟨[0],[]⟩⟩,[(2754,.height 4),(3942,.height 5),(31578,.vote 0 1),(28083,.vote 1 2),(24502,.vote 2 3),(5388,.vote 3 4),(2565,.both 2 3),(1188,.successor 3)],0x10000000627b75ca1000000044f0e3231000000044f03d0610000000313e9861100000002c51b2a2100000002c51ea011000000027650442100000003e5f5486100000002c517b431000000020d48a8010000000189f67e01000000022777866100000000ec59c6210000000189edd721000000009d95cc01000000027645e2510000000189edd72100000000ec60b201000000009d95cc01000000009d8ee021000000000000000,0x1022000c000,6⟩,
  ⟨⟨[0,0,0,1,3,11],⟨[0],[]⟩⟩,[(1071,.height 4),(5679,.height 5),(36109,.vote 0 1),(28747,.vote 1 2),(22409,.vote 2 3),(496,.vote 3 4),(2586,.both 2 3),(1198,.successor 3),(1705,.slope 4 5)],0x10000000521592d81000000036403086100000003640497c1000000031495f621000000022652a5d100000001d6e5d62100000001877a53410000000364045531000000022652a5d1000000018779490100000000e8a13901000000022bf756c100000000ee452241000000018d1d74d1000000009ed81001000000018d1d74d1000000009ed81001000000009ed91a41000000000000000,0x80801c24000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,0,1,3,13],⟨[0],[]⟩⟩,[(614,.height 4),(6308,.height 5),(32566,.vote 0 1),(37607,.vote 1 2),(17847,.vote 2 3),(2211,.vote 3 4),(2847,.slope 4 5)],0x100000004990daf0100000003d3037101000000030cf9330100000002a9f4140100000001e3e9d6010000000246eef5010000000180e4b701000000030cf933010000000180e4b701000000011ddf980100000000bada790100000001ef199b0100000001290f5d0100000001290f5d0100000000c60a3e0100000001290f5d0100000000c60a3e01000000000000000,0x200040600000,7⟩,
  ⟨⟨[0,0,0,1,3,15],⟨[0],[]⟩⟩,[(570,.height 4),(5821,.height 5),(31609,.vote 0 1),(36117,.vote 1 2),(22579,.vote 2 3),(679,.vote 3 4),(2626,.slope 4 5)],0x10000000427df130100000003884fe80100000002d176d30100000003884fe801000000021a9dbe01000000021a9dbe010000000163c4a90100000002d176d3010000000163c4a9010000000163c4a90100000000aceb940100000001c90c650100000001123aa30100000001123aa30100000000b6d1c20100000000b6e06801000000000000000,0x10000530000,7⟩,
  ⟨⟨[0,0,0,1,3,19],⟨[0],[]⟩⟩,[(7926,.height 5),(34680,.vote 0 1),(21962,.vote 1 2),(11658,.vote 2 3),(5630,.vote 3 4),(1642,.successor 0),(2328,.successor 1),(3492,.both 2 3),(6505,.both 3 4),(4177,.successor 4)],0x100000006dbaae741000000046ca2830100000004b6277da1000000043566ace100000002fc06e47100000002bfac20810000000290b10161000000043083a4d100000002cafa21d100000001ad0385510000000141ba8fa1000000043066137100000002183621e10000000218464aa100000000d684fe0100000002836644c100000000d6731d2100000000d6800a81000000000000000,0x4920200,5⟩,
  ⟨⟨[0,0,0,1,3,23],⟨[0],[]⟩⟩,[(8162,.height 5),(41929,.vote 0 1),(19440,.vote 1 2),(17972,.vote 2 3),(2982,.vote 3 4),(1702,.successor 1),(4757,.both 3 4),(3055,.successor 4)],0x1000000088fbc09c100000005bde5264100000006474e2da100000005a11af1210000000490e5af31000000044c403e4100000003fed6f361000000036cb1651100000002487ed9a1000000024877d31100000001b65fb9210000000490d9145100000002da89532100000001b6565b0100000001243992010000000124344a21000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,1,3,27],⟨[0],[]⟩⟩,[(8190,.height 5),(41848,.vote 0 1),(22631,.vote 1 2),(13220,.vote 2 3),(4256,.vote 3 4),(2008,.nested 0 1),(1004,.successor 1),(4676,.both 2 3),(2166,.successor 3)],0x10000000767bd088100000005b8ee65c1000000052947eb81000000040a144341000000036e278dc1000000037a74af4100000002ead2ce8100000005b8e77f8100000003e3c2f9c1000000025b37d40100000001cb984001000000047ceed381000000020506ae810000000315e7ee210000000158b23001000000011f3a8e81000000000000000,0x480,5⟩,
  ⟨⟨[0,0,0,1,3,31],⟨[0],[]⟩⟩,[(8159,.height 5),(43748,.vote 0 1),(17951,.vote 1 2),(16955,.vote 2 3),(13187,.vote 3 4)],0x10000000834e0b501000000074b7268010000000662041b010000000662041b01000000057895ce01000000057895ce01000000048f278101000000057895ce0100000003a5b9340100000003a5b9340100000002bc4ae701000000048f27810100000002bc4ae70100000002bc4ae70100000001d2dc9a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,0,1,4],⟨[0],[]⟩⟩,[(15731,.height 4),(22165,.vote 0 1),(44567,.vote 1 2),(3118,.vote 2 3),(5244,.nested 1 2),(2622,.successor 2),(6555,.slope 3 4)],0x10000000697b7aa0100000002ee130b01000000023288ca01000000063a04d90100000003a9a0f581000000017705dc0100000000bb7b9b010000000520a32801000000023288ca0100000003a9a0f581000000017705dc0100000005dc52080100000003a9b3450100000002329ec30100000001771482010000000177148201000000000000000,0x3e30c00,8⟩,
  ⟨⟨[0,0,0,1,5],⟨[0],[]⟩⟩,[(690,.height 3),(12999,.height 4),(24432,.vote 0 1),(45421,.vote 1 2),(4599,.vote 2 3),(4563,.nested 1 2),(2282,.successor 2),(5014,.slope 3 4)],0x1000000061f65a9810000000392a04981000000024c414301000000061f509ae100000003929462a1000000024c329d010000000105d7400100000004764e6b8100000001e98cb501000000032fdfd4a10000000146540a01000000032ff22421000000014662b00100000001465f0681000000000000000,0x3e39880,8⟩,
  ⟨⟨[0,0,0,1,6],⟨[0],[]⟩⟩,[(12199,.height 4),(29248,.vote 0 1),(45912,.vote 1 2),(6541,.vote 2 3),(6100,.slope 3 4)],0x100000004c583850100000002ba00f701000000020b7b3b0100000004c5838501000000020b7b3b01000000015cfcd20100000000ae7716010000000368780d01000000020b7b3b01000000020b7b3b01000000015cfcd201000000020b913401000000015d0b7801000000000000000,0x1c200,6⟩,
  ⟨⟨[0,0,0,1,7],⟨[0],[]⟩⟩,[(11092,.height 4),(32892,.vote 0 1),(44401,.vote 1 2),(6068,.vote 2 3),(5546,.slope 3 4)],0x10000000456b4d20100000003195c960100000001dc045a010000000456b4d20100000001dc045a0100000001dc045a01000000009eac1e0100000003195c960100000001dc045a0100000001dc045a01000000013d583c01000000013d583c01000000000000000,0x1d1000,6⟩,
  ⟨⟨[0,0,0,1,9],⟨[0],[]⟩⟩,[(13149,.height 4),(12707,.vote 0 1),(22462,.vote 1 2),(12926,.vote 2 3),(6499,.nested 0 1),(10110,.nested 1 2),(15135,.both 2 3),(7011,.successor 3)],0x100000008eac9bce1000000057ccc6c9100000004cd2b012100000006b9747f410000000492bc25f100000002be6853b1000000020ecbb46100000006dc0c8db1000000036e01b2f1000000036e156dc1000000015f381c01000000041d9ebbc1000000015f2fa661000000015f3f6f01000000000000000,0x908,4⟩,
  ⟨⟨[0,0,0,1,11],⟨[0],[]⟩⟩,[(11227,.height 4),(10539,.vote 0 1),(35433,.vote 1 2),(21761,.vote 2 3),(4040,.nested 0 1),(3232,.nested 1 2),(9409,.both 2 3),(4359,.successor 3)],0x100000008719b34210000000624023671000000055f8fd0e1000000049afc84d100000003120538010000000311ff0cd1000000024d846da100000006240a701100000003d683f401000000024d7c34010000000188fd7801000000018905b1a1000000000000000,0x120,5⟩,
  ⟨⟨[0,0,0,1,13],⟨[0],[]⟩⟩,[(18676,.height 4),(26333,.vote 0 1),(38984,.vote 1 2),(10672,.nested 1 2),(5336,.successor 2)],0x10000000bed48a00100000007744d640100000005f6a450010000000e81be624100000009f067300100000005f6a450010000000478fb3c010000000a6f9f8c010000000478fb3c0100000007744d640100000002fb52280100000002fb522801000000000000000,0x1110,4⟩,
  ⟨⟨[0,0,0,1,15],⟨[0],[]⟩⟩,[(15714,.height 4),(18880,.vote 0 1),(65406,.vote 1 2)],0x10000000a897ca40100000008c7e7de0100000007065318010000000a897ca401000000070653180100000007065318010000000544be520100000008c7e7de010000000544be52010000000544be52010000000383298c01000000000000000,0x440,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,0,2,1],⟨[0],[]⟩⟩,[(3264,.height 2),(3264,.height 3),(6469,.height 4),(55402,.vote 0 1),(31600,.vote 3 4)],0x100000006c5093a010000000629657a010000000570511b0100000006e279d90100000004b58c9b0100000004582a5b01000000039f15fc0100000003bec6c70100000002b8288d81000000022b3d1d01000000017228be01000000026e8f000100000001d2eb4001000000011826c00100000000bac4800100000000bac48001000000000000000,0x101046106,6⟩,
  ⟨⟨[0,0,0,2,2],⟨[0],[]⟩⟩,[(5970,.height 2),(14631,.height 3),(10301,.height 4),(49714,.vote 0 1),(4753,.vote 3 4),(10301,.nested 0 1),(4330,.slope 2 3)],0x10000000ad36144410000001082237ac100000009e38fd5810000000bbbc26701000000068d8be7810000000c057018c1000000068d8be7810000000b39601b4100000005c17f93810000000679c41f61000000024d6d8e0100000009cfc80d61000000047cc208010000000679c41f61000000024d6d8e010000000679b1cfe1000000024d5ee80100000002e0c8f181000000000000000,0xc186,6⟩,
  ⟨⟨[0,0,0,2,3],⟨[0],[]⟩⟩,[(4247,.height 2),(10531,.height 3),(7389,.height 4),(67418,.vote 0 1),(7274,.vote 3 4),(3142,.slope 2 3)],0x100000009ce25a8010000000834ad70010000000753f1b30100000009e8cfd401000000069b35380100000005c7ce910100000004f467ea0100000005815704010000000421014301000000027a33f50100000001a6cd4e010000000332f0700100000001a6cd4e0100000001a6cd4e01000000000000000,0x1046,6⟩,
  ⟨⟨[0,0,0,2,4],⟨[0],[]⟩⟩,[(11212,.height 3),(14800,.height 4),(36503,.vote 0 1),(871,.vote 0 2),(16881,.vote 1 2),(8970,.nested 0 1),(7176,.nested 1 2),(3588,.successor 2)],0x10000000b470044010000000dc897b3c1000000085a84f0010000000dc897b3c1000000085a84f0010000000b470b40810000000643e3b401000000088c66b68100000003c2556c010000000643ecdbc100000002818e480100000008c5794f0100000003c2556c010000000643ecdbc100000002818e48010000000281959b01000000000000000,0x2,5⟩,
  ⟨⟨[0,0,0,2,5],⟨[0],[]⟩⟩,[(10380,.height 3),(10380,.height 4),(43386,.vote 0 1),(35855,.vote 1 2)],0x10000000a70c484010000000947cb200100000007bbd3f0010000000a70c4840100000007bbd3f00100000007bbd3f00100000005ccdef40100000004a3e59001000000037aec2c01000000037aec2c010000000251f2c801000000037aec2c010000000251f2c801000000000000000,0x2,5⟩,
  ⟨⟨[0,0,0,2,6],⟨[0],[]⟩⟩,[(17970,.height 3),(17970,.height 4),(46090,.vote 0 1),(17970,.nested 0 1)],0x10000000cda67c0010000001758b673c10000000d6381680100000013143201010000000a0aa10e010000001394ba0e810000000a0aa10e010000000ee5199081000000060660a2010000000b4bf52fc10000000404406c010000000b4bf52fc10000000404406c010000000505508701000000000000000,0x6,5⟩,
  ⟨⟨[0,0,0,2,7],⟨[0],[]⟩⟩,[(14530,.height 3),(14530,.height 4),(56411,.vote 0 1),(14530,.nested 0 1)],0x10000000a6485c00100000012e096f1c10000000ad360a8010000000f6d368901000000081e887e010000000f8fdaf181000000081e887e010000000b91e8e6c100000004df1eb20100000008ee62f101000000033f69cc01000000033f69cc01000000000000000,0x6,6⟩,
  ⟨⟨[0,0,0,2,10],⟨[0],[]⟩⟩,[(18414,.height 4),(41401,.vote 0 1),(21892,.vote 2 3),(18182,.nested 0 1),(112,.both 2 3)],0x1000000042f4d250100000012ac535ac10000000a4525f401000000093ce64c0100000004218e1f010000000f237ec48100000006268c74010000000b8fde6441000000042b6ac0010000000b7eab5d41000000041da8540100000005223cc9010000000006e1360100000005147a5d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,0,2,11],⟨[0],[]⟩⟩,[(12915,.height 4),(70084,.vote 0 1),(16901,.vote 2 3),(100,.both 2 3)],0x100000008a10df1c100000008a338922100000007330b9481000000089ae96f4100000005bda1b54100000005bf60ab21000000044f33ad810000000463dc214100000002ef499701000000045480db0100000002e30092010000000006248281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,2,14],⟨[0],[]⟩⟩,[(43261,.height 4),(19658,.vote 0 1),(24720,.nested 0 1),(12360,.successor 1)],0x1000000131beb8b010000001db30dd6010000000fe2c5c0010000001d023e2a010000000f31f6140100000018dd4f0b010000000bbde065010000001c166d83010000000e811f150100000014b868778100000009ab6a0e0100000006e81cb801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,0,2,15],⟨[0],[]⟩⟩,[(36523,.height 4),(63477,.vote 0 1)],0x10000001468a835010000001468a835010000001053b9c401000000187d96a6010000001053b9c4010000001053b9c4010000000c3ecb53010000001053b9c4010000000c3ecb53010000000c3ecb53010000000829dce201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,0,3,1,1],⟨[0],[]⟩⟩,[(9550,.height 5),(44561,.vote 0 1),(20130,.vote 3 4),(11538,.vote 4 5),(2101,.wait 2 3 2),(4869,.nested 3 4),(6408,.nested 4 5),(844,.slope 2 3)],0x100000007194e80e1000000065d19f62100000005bba0b75100000006be224241000000054431544100000004a2dfb8c10000000436900f810000000382ddfe71000000021b4d860100000003d275e69100000002ec9d4c61000000025735d3c100000001c169be6100000001c178d3f100000000b3c96401000000044a28f0e100000003465fd95100000002cef07641000000021b33e38100000001c166847100000000b3babe01000000022ef8b6e100000001850cfe51000000010d9d9b4100000000b3be678100000000b3ca78c1000000000000000,0x202404000001a800,6⟩,
  ⟨⟨[0,0,0,3,1,2],⟨[0],[]⟩⟩,[(4872,.height 2),(8770,.height 4),(4872,.height 5),(53385,.vote 0 1),(16889,.vote 3 4),(2441,.vote 4 5),(4872,.nested 0 1),(3898,.nested 3 4)],0x100000009cd7da8310000000c5352738100000008fc6425810000000a2123624100000006ced79a41000000090ca7f70100000006437058c1000000054f41f8810000000321b3988100000004e6947c4100000004e68b548100000002b8fec94100000002b8fb1fc100000002b8f1f8010000000116c73001000000083b24b6010000000571ed17c1000000057fddd18100000003445ce30100000002b8f1f8010000000116c7300100000002b8fb1fc10000000116ce83010000000116c73001000000000000000,0x411001a4042,6⟩,
  ⟨⟨[0,0,0,3,1,3],⟨[0],[]⟩⟩,[(3651,.height 2),(6573,.height 4),(3651,.height 5),(52631,.vote 0 1),(23443,.vote 3 4),(7130,.vote 4 5),(2921,.nested 3 4)],0x1000000086ef442c1000000083e34670100000006efe97be10000000868069441000000061f00f44100000005f537eec100000004e599a1810000000414a189810000000272cafc0100000004cb630b5100000003ac1fff4100000002db3777a1000000020a4c30e1000000020a479d0100000000d0e972010000000414b86ce10000000272dd4b81000000020a59ec8100000000d0f81801000000020a4c30e100000000d0ed1b8100000000d0e97201000000000000000,0x1a830001da900,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,0,3,1,4],⟨[0],[]⟩⟩,[(8065,.height 4),(4481,.height 5),(48077,.vote 0 1),(17720,.vote 1 2),(18073,.vote 3 4),(3585,.nested 3 4)],0x100000007d85acb410000000793f507410000000657bf524100000008030caa210000000657c08ac1000000061bebc5010000000501e632e1000000035698db010000000280f0cf810000000481d7e9410000000356b452410000000356b58ac1000000028107b2e100000001809b7901000000010067a60100000005cefb1d4100000004017f774100000003ce36cdc100000003011d4f8100000001005900010000000180a0f74100000001006b4f81000000000000000,0x2d600058e0042,7⟩,
  ⟨⟨[0,0,0,3,1,5],⟨[0],[]⟩⟩,[(6246,.height 4),(3470,.height 5),(44911,.vote 0 1),(3730,.vote 2 3),(28642,.vote 3 4),(10225,.vote 4 5),(2776,.nested 3 4)],0x100000007449e5c0100000007164a0201000000063f99120100000007fd1dce0100000005d129960100000005a973920100000004a754780100000002b6f146010000000253aa3c01000000037d7f5a01000000030090ee010000000295d9980100000001f06332010000000129d51e0100000000c68e1401000000031a3850010000000253aa3c0100000000c68e14010000000129d51e0100000000c68e1401000000000000000,0x1a606000001d30401a802,7⟩,
  ⟨⟨[0,0,0,3,1,6],⟨[0],[]⟩⟩,[(10009,.height 4),(5561,.height 5),(52199,.vote 0 1),(20364,.vote 3 4),(1857,.vote 4 5),(5561,.nested 0 1),(4449,.nested 3 4)],0x100000008b34c99410000000b3f9cc9410000000814381c810000000b3fd4a22100000007755b78a10000000a0452acc100000006d646fbe10000000459a73701000000036b21340100000003fa4790c10000000424b2b241000000031b884fa1000000031b867ae100000001dd4df101000000013e33f6010000000646ccf14100000003ba823f81000000013e255001000000013e379f81000000000000000,0x82402240282,6⟩,
  ⟨⟨[0,0,0,3,1,7],⟨[0],[]⟩⟩,[(8525,.height 4),(4736,.height 5),(53892,.vote 0 1),(25179,.vote 3 4),(3878,.vote 4 5),(3789,.nested 3 4)],0x10000000877fd7e410000000841c9c2c100000006e17d29810000000ae74aec4100000007f07dfe4100000007ba4a42c10000000659fda98100000003b47c8001000000032cfd000100000004a869b0c10000000387577e4100000003b482e8a100000002a58213e100000001967e8001000000010eff0001000000032d00a981000000010eff0001000000010f02a981000000000000000,0x14c0069800,6⟩,
  ⟨⟨[0,0,0,3,1,11],⟨[0],[]⟩⟩,[(3506,.height 4),(4789,.height 5),(43647,.vote 0 1),(32437,.vote 3 4),(12214,.vote 4 5),(100,.successor 1),(2715,.both 2 3),(592,.nested 3 4)],0x10000000671c83211000000065a8cee1100000005aa463bb1000000060404c4f100000004bf01a4f100000004ab17fcf1000000041840d1e1000000044df666d100000002cacc480100000002d09fe9d1000000027358320100000001831cb9f1000000012fbaace100000002270042510000000112075e0100000001a0e3fbd100000000a6bd8c0100000000a6c5a3e1000000000000000,0x104000104100002,6⟩,
  ⟨⟨[0,0,0,3,1,15],⟨[0],[]⟩⟩,[(4680,.height 4),(4680,.height 5),(50444,.vote 0 1),(32241,.vote 3 4),(7955,.vote 4 5)],0x100000006cca5780100000006cca5780100000005c0dac801000000085e5580010000000646c020010000000646c02001000000053af5700100000003a94568010000000323601001000000029d7ab801000000021795600100000002179560010000000191b008010000000191b00801000000010bcab001000000010bcab001000000000000000,0x40002400002,6⟩,
  ⟨⟨[0,0,0,3,1,17],⟨[0],[]⟩⟩,[(304,.height 2),(32637,.height 5),(19347,.vote 3 4),(1574,.successor 0),(16953,.gap 2 4),(13806,.nested 3 4),(15379,.successor 4)],0x100000019b68f7f81000000150a1e6f8100000014c67a26c1000000102140034100000010d483bc810000000d53279d810000000d26144f010000000cdb8cb80100000005c9357401000000153726c181000000115bab58810000000cdba65a8100000009a4bdae4100000009a4b4868100000003db82bc010000000cdb90618100000009a4ab5ec100000005c9391d8100000003db7b690100000003db741601000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,0,3,1,19],⟨[0],[]⟩⟩,[(32461,.height 5),(19703,.vote 3 4),(1708,.successor 0),(17085,.gap 2 4),(13668,.nested 3 4),(15376,.successor 4)],0x10000001964ff5f0100000014cfcc040100000014868e04010000000ff160c381000000109c8294010000000d2ca18e010000000cfbcb1d010000000cbaa36d0100000005ba5c2f01000000166f77c241000000112f407f010000000d5da3f101000000098c076301000000098c07630100000003d19c8e01000000098c07630100000003d19c8e0100000003d19c8e01000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,0,3,1,21],⟨[0],[]⟩⟩,[(38472,.height 5),(28551,.vote 3 4),(21984,.nested 3 4),(10992,.successor 4)],0x10000001eb61750010000001b06a3e0010000001891ac40010000001d2cfc8c010000001ba3e1c80100000017f46e5801000000157f76b8010000000c48d620010000000936a098010000001a9dcff001000000147964e001000000147964e0010000000f5b0ba8010000000936a0980100000006246b10010000000936a0980100000006246b1001000000000000000,0x80,4⟩,
  ⟨⟨[0,0,0,3,1,23],⟨[0],[]⟩⟩,[(38063,.height 5),(29312,.vote 3 4),(21750,.nested 3 4),(10875,.successor 4)],0x10000001e62819b810000001abd18f881000000184ecf8d010000001cdd9602410000001b58a6bf8100000017b33e1c810000001544f4b1010000000c276b7001000000091d9094010000001abd102e810000001441a813810000001544ef32c10000000f313d2441000000091d9094010000000613b5b8010000000613ae6501000000000000000,0x80,4⟩,
  ⟨⟨[0,0,0,3,1,27],⟨[0],[]⟩⟩,[(24428,.height 5),(29469,.vote 3 4),(6287,.successor 0),(14669,.wait 2 3 2),(16765,.nested 3 4),(8382,.successor 4)],0x100000011ee8fe2e100000011ee9cb4210000000f3dfa4a510000000c8d7802a10000000ac25b5b410000000ac26657c100000008f74c6f810000000bf45ffb2100000005612e98010000001140e1bc710000000d982930e10000000947f53d4100000006c8ffa18100000008f752e271000000039628d4010000000396197ac1000000000000000,0x100000,4⟩,
  ⟨⟨[0,0,0,3,1,31],⟨[0],[]⟩⟩,[(30062,.height 5),(69938,.vote 3 4)],0x1000000178490a601000000178490a60100000014287bfc01000000178490a60100000014287bfc0100000014287bfc0100000010cc6752010000000d7052a8010000000a143dfe0100000010cc6752010000000d7052a8010000000d7052a8010000000a143dfe010000000a143dfe0100000006b8295401000000000000000,0x800000,4⟩,
  ⟨⟨[0,0,0,3,2],⟨[0],[]⟩⟩,[(4201,.height 2),(15787,.height 4),(64066,.vote 0 1),(2817,.vote 3 4),(1543,.nested 0 1),(8423,.nested 3 4),(3164,.slope 2 3)],0x1000000089006fb3100000009ca45398100000006ef552b21000000085359ea61000000056afc0de1000000069e99238100000004965ff421000000041d800b8100000001a55f1801000000053f718241000000032ba86c8100000002e67c4b4100000001a56a148100000001a56dbe01000000000000000,0x48616,6⟩,
  ⟨⟨[0,0,0,3,3],⟨[0],[]⟩⟩,[(2436,.height 2),(9561,.height 4),(65633,.vote 0 1),(20420,.vote 3 4),(1949,.nested 3 4)],0x100000006cad0b80100000006cad0b8010000000594b1d981000000071936e8c100000004f62132c100000004f62132c100000003f287118100000002ca57180100000001b38fe801000000015c7d8fe1000000008b674181000000008b639801000000000000000,0x2216106,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,0,3,4],⟨[0],[]⟩⟩,[(9787,.height 3),(9787,.height 4),(45261,.vote 0 1),(35164,.vote 1 2)],0x100000009d8132901000000097abd1e01000000074ab8dc01000000094c121881000000074ab8dc01000000074ab8dc0100000005780aa5010000000348066301000000023004420100000005780aa501000000034806630100000003480663010000000230044201000000000000000,0x310,5⟩,
  ⟨⟨[0,0,0,3,5],⟨[0],[]⟩⟩,[(8070,.height 3),(8070,.height 4),(45239,.vote 0 1),(38622,.vote 1 2)],0x1000000081df6020100000007efc8b80100000006033af801000000081df6020100000006033af8010000000650311e0100000004826c3a0100000002b4a7560100000001cdc4e40100000002b4a7560100000001cdc4e401000000000000000,0x630,6⟩,
  ⟨⟨[0,0,0,3,6],⟨[0],[]⟩⟩,[(11649,.height 3),(11649,.height 4),(48736,.vote 0 1),(16316,.vote 1 2),(11649,.nested 0 1)],0x1000000091cf6c5010000000ef8b9fa8100000008added4010000000c5e2a54810000000682671f010000000c79f050c10000000682671f0100000003e7d77901000000029a8fa60100000007290b0881000000029a8fa601000000000000000,0x4206,5⟩,
  ⟨⟨[0,0,0,3,7],⟨[0],[]⟩⟩,[(9250,.height 3),(9250,.height 4),(49757,.vote 0 1),(23289,.vote 1 2),(8455,.nested 0 1)],0x1000000076a00ac010000000baa8ce28100000006e44c280100000009f43dda810000000558b6a001000000099942d681000000052b391e010000000319ef120100000002114a0c0100000002114a0c01000000000000000,0x102,5⟩,
  ⟨⟨[0,0,0,3,11],⟨[0],[]⟩⟩,[(13845,.height 4),(73597,.vote 0 1),(12528,.vote 2 3),(30,.wait 2 3 2)],0x100000009463ce48100000009463ce48100000007bafccf8100000009445c3801000000062ddc0e01000000062ddc0e0100000004a29bf901000000031bf8f7010000000318379e010000000001e0ac81000000000000000,0x10,5⟩,
  ⟨⟨[0,0,0,3,15],⟨[0],[]⟩⟩,[(16200,.height 4),(83800,.vote 0 1)],0x1000000090d6db801000000090d6db801000000073df160010000000adcea1001000000073df16001000000073df16001000000056e750801000000056e750801000000039ef8b001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,0,4],⟨[0],[]⟩⟩,[(30810,.height 3),(16168,.vote 0 2),(14330,.nested 0 1),(25794,.nested 1 2),(12897,.successor 2)],0x10000000d589737810000000e036fca0100000006017c310100000012045e9a010000000a02707f410000000a02707f410000000400fd76010000000a026757810000000400f623010000000400f62301000000000000000,0x4,4⟩,
  ⟨⟨[0,0,0,5],⟨[0],[]⟩⟩,[(26260,.height 3),(18168,.vote 0 1),(33063,.vote 1 2),(15006,.nested 1 2),(7503,.successor 2)],0x10000000eac85ec010000000862917c010000000649ed1d0100000010017288810000000a7b3f02c10000000649ed1d01000000043148be010000000431501101000000000000000,0x24,4⟩,
  ⟨⟨[0,0,0,6],⟨[0],[]⟩⟩,[(30143,.height 3),(10874,.vote 0 1),(18793,.vote 1 2),(18268,.nested 0 1),(14615,.nested 1 2),(7307,.successor 2)],0x10000000cc2a4fc81000000110378000100000007a7f8ee0100000011dd6e570100000007a81290810000000cc2a4fc81000000051aafb801000000051aa11201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,0,7],⟨[0],[]⟩⟩,[(22341,.height 3),(18082,.vote 0 1),(59577,.vote 1 2)],0x10000000c7be7db0100000009fcb97c01000000077d8b1d010000000c7be7db01000000077d8b1d01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,0],⟨[],[0]⟩⟩,[(25948,.height 5),(22159,.vote 3 4),(13544,.vote 4 5),(7842,.wait 2 3 2),(13136,.nested 3 4),(17371,.nested 4 5)],0x100000013cfaceac1000000104bd966a10000000e610acd410000000b80d283010000000995fe968100000005c061ee810000000a8b809fe100000008a0a52041000000066409af0100000004cb056e8100000004cafdbbe100000001eac7a6010000000c248e52c100000009961ea1a100000007ab50084100000005c07b910100000004cb0b778100000001ead2a2810000000664166b4100000004cb100b6100000002e041720100000001ead64c0100000001ead02381000000000000000,0xa0,4⟩,
  ⟨⟨[0,0,1,0,0],⟨[0],[]⟩⟩,[(11995,.height 4),(3094,.vote 1 2),(38424,.vote 2 3),(33433,.vote 3 4),(99,.successor 0),(2704,.both 1 2),(4405,.nested 2 3),(5846,.nested 3 4)],0x10000000892a4b2e10000000767b6b0c10000000611c39581000000050ed84c410000000365c7930100000004797c2b8100000004269093c100000002fee5a3c1000000028760a66100000002876e6201000000015fd93e0100000004744b17c100000003c32c59e100000002983e57c100000001f237db81000000019f39314100000000a61517010000000245250fc100000001f234050100000000f9099e4100000000a60dad8100000000a618aa01000000000000000,0x79ab000,7⟩,
  ⟨⟨[0,0,1,0,1],⟨[],[0]⟩⟩,[(17054,.height 5),(38218,.vote 3 4),(19051,.vote 4 5),(5044,.both 2 3),(8071,.nested 3 4),(12562,.both 4 5)],0x10000000c2b5d0ca10000000a49b14f6100000008c9d2fc410000000743180341000000060d3820d100000003a18ab5c100000006c920838100000005725d562100000003f2811c310000000306adb4d100000003069ff9310000000135ddc941000000060d290f0100000003a17ea78100000003068da9b10000000135cf23410000000306a336e10000000135e061010000000135d56481000000000000000,0x3b58000,6⟩,
  ⟨⟨[0,0,1,0,2],⟨[],[0]⟩⟩,[(14655,.height 5),(10471,.vote 2 3),(41958,.vote 3 4),(19356,.vote 4 5),(4380,.nested 3 4),(9180,.both 4 5)],0x10000000c5b6070410000000af77dc92100000009b4b4ab0100000007cb7c7b81000000045bc6994100000003f90c1c81000000059512bfc100000004f86ea6c1000000044e2f9841000000033f7729e100000001e93a29c1000000015fe3ef8100000004e516e4c100000003abd0ad010000000139443d8100000001d5ec4b010000000139483201000000000000000,0x769c0000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,0,3],⟨[],[0]⟩⟩,[(13080,.height 5),(9501,.vote 2 3),(47510,.vote 3 4),(19810,.vote 4 5),(3262,.nested 3 4),(6837,.both 4 5)],0x10000000b4f872f810000000a25abcc5100000008cf733a210000000741e58ba10000000474c3573100000003ed47ee610000000594c7f711000000046d825d91000000041f04715100000003061f67e1000000022637db110000000181fb522100000002bbf3954100000000e9514a2100000000e9510101000000000000000,0x769c000000,6⟩,
  ⟨⟨[0,0,1,0,5],⟨[],[0]⟩⟩,[(8451,.height 5),(24096,.vote 2 3),(38173,.vote 3 4),(29250,.vote 4 5),(15,.both 2 3),(15,.both 4 5)],0x1000000087e5c7ca1000000078d118701000000069aaa3de100000005a94f21e100000003c93c3e4100000003c6789d2100000005a6f95dc100000004b624585100000003c432ff6100000002d34dd39100000001e49e1f2100000001e2c65e6100000000024db0f10000000000ebe0610000000000ebe061000000000000000,0x2658200000,6⟩,
  ⟨⟨[0,0,1,0,7],⟨[],[0]⟩⟩,[(10394,.height 5),(8126,.vote 2 3),(51532,.vote 3 4),(28272,.vote 4 5),(1676,.both 4 5)],0x100000009f6d3ab81000000090e57118100000007e170e5c100000006b48aba010000000549983341000000045abe628100000005cb2189c100000004e2a4efc100000003e93865c100000002efcbdbc100000002efcbdbc100000001f9e58f810000000066f34381000000000000000,0x34c000000,5⟩,
  ⟨⟨[0,0,1,0,8],⟨[],[0]⟩⟩,[(35068,.height 5),(10832,.gap 2 4),(38995,.nested 3 4),(15105,.successor 4)],0x100000018e5adfcc100000012334dfb8100000012c459f0c10000000d47e1df8100000004ce8df901000000024ef1bd0100000021ee4c0441000000193fd1daa10000001aaadc644100000013324a2aa1000000089aa14a8100000004764ac20100000016653d59c10000000fbcc386810000001057b5a9c10000000ae523c681000000026bcfe001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,9],⟨[],[0]⟩⟩,[(33793,.height 5),(10627,.gap 2 4),(39205,.nested 3 4),(16376,.successor 4)],0x100000018943d994100000011e07a5e810000001290c0b6410000000d0d07f4810000000478f3e9010000000205967101000000211b974821000000187f2a656100000019fb587221000000128ef6086100000007d5dcfa0100000003e49bd6010000000fb452e1810000000af428fd81000000026014f201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,10],⟨[],[0]⟩⟩,[(10936,.height 3),(53005,.height 5),(24040,.nested 3 4),(12020,.successor 4)],0x10000002dcdfd070100000024a4c77e0100000027b292a7010000001e895aad0100000012525c6c010000000dbdc5510100000027b292a7010000001e895aad010000001e895f8f0100000016e705d6810000000dbdc5510100000009292e36010000000dbddb4a0100000009293cdc01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,11],⟨[],[0]⟩⟩,[(11898,.height 3),(52931,.height 5),(23447,.nested 3 4),(11724,.successor 4)],0x10000002e0d8d9c4100000024d7a5f4010000002886bcbd410000001eb3a824c1000000126bd6a3810000000dd0e1e5010000002886a83b410000001eb3970dc1000000203c912a610000001706b0d5210000000dd0d33f010000000935e22a010000000935de8081000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,13],⟨[],[0]⟩⟩,[(26992,.height 5),(10649,.wait 2 3 2),(44530,.nested 3 4),(17829,.successor 4)],0x100000016da3760e1000000107ccbb781000000104752b7810000000b3726a60100000003c1f464c10000000116ce83010000001affa6fcc10000001365f51f210000001330296d810000000d2228e40100000005d0828631000000020c4fa201000000029a7f2fc1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,0,15],⟨[],[0]⟩⟩,[(51657,.height 5),(48343,.vote 3 4)],0x100000028696e2d0100000022a383020100000022a38302010000001cdd97d7010000001717acac010000001151c181010000001cdd97d7010000001717acac010000001717acac010000001151c181010000001151c181010000000b8bd65601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,1,1],⟨[0],[]⟩⟩,[(13412,.height 5),(640,.vote 1 2),(31360,.vote 2 3),(17663,.vote 3 4),(9254,.vote 4 5),(3550,.both 1 2),(5680,.nested 2 3),(8840,.both 3 4),(9601,.nested 4 5)],0x10000000b2e256321000000097b2a4f210000000884858041000000073d795971000000051c546c01000000073bd3f471000000067ef4b30100000004cbf9dbf10000000442546b910000000442546b91000000028e337081000000067ebd8c4100000004422675f100000003d5300ba1000000022113eac100000003f0c155410000000221299d710000000221299d7100000000da1132010000000758d80221000000051c40b84100000004423d2a71000000028e20d60100000003f0c11d010000000221296e910000000221296e9100000000da110c81000000045d9c5661000000028e0d92c10000000221128b3100000000d9febd01000000023c9f7de100000000da1018c100000000da1018c1000000000000000,0x18181d56945200000,6⟩,
  ⟨⟨[0,0,1,0,1,2],⟨[0],[]⟩⟩,[(9676,.height 5),(8682,.vote 1 2),(34384,.vote 2 3),(21111,.vote 3 4),(12242,.vote 4 5),(2291,.nested 2 3),(4802,.both 3 4),(6812,.both 4 5)],0x100000009572f28c100000007fe86a78100000006d94e914100000004377ec581000000042d2dbb41000000054e5d8921000000047d180b11000000044e41b071000000037af9c6d1000000024be19b810000000224ea5bc100000004db5fab6100000003572ede2100000002355c0ee100000001bd819a71000000029dce730100000001bd7dff01000000010424cac100000000c0875581000000049c25a6c100000003d7313b4100000001eb97bac1000000020cabaff10000000199a7711100000000a3dbb0c100000001eb9e290100000000a3e0594100000000a3dd7681000000000000000,0x606c01ca5d84920c000000000,7⟩,
  ⟨⟨[0,0,1,0,1,3],⟨[0],[]⟩⟩,[(9021,.height 5),(8110,.vote 1 2),(34040,.vote 2 3),(24590,.vote 3 4),(11276,.vote 4 5),(2136,.nested 2 3),(4477,.both 3 4),(6351,.both 4 5)],0x100000008b5fb32c10000000759454ce100000006629c424100000003ee67475100000003e4ca494100000004ee4d7511000000042f4faae100000003e8eda761000000033ea8b65100000002241280b100000001ffbfa441000000048734f221000000031d4a27c1000000020f12faf1000000019f56bee10000000270783f31000000019f55a7f100000000f285ed3100000000b37d32610000000394a778c100000001ca52b221000000017defb8610000000098c53f8100000001ca57ba410000000098c833210000000098c75401000000000000000,0xe019326a4924030000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,0,1,5],⟨[0],[]⟩⟩,[(5482,.height 4),(3876,.height 5),(11664,.vote 1 2),(38557,.vote 2 3),(22071,.vote 3 4),(12055,.vote 4 5),(2413,.both 1 2),(760,.nested 2 3),(3121,.both 3 4)],0x100000008639688c100000006d9c216b10000000612b2c74100000005ed5e1801000000045607aee100000003fe7a9981000000035400abc100000002a881e981000000022b8f35e1000000039d05b4f1000000024fcbe7a1000000043256ea110000000275ac6031000000030958d52100000001ce833381000000022b8ea76100000001031d552100000001ce82816100000000ddc9580100000002e51d640100000001bcaba6e100000001728e58f100000000943937a100000001728e58f100000000943937a1000000009438a921000000000000000,0xc90508e03440602d0a06000040000,7⟩,
  ⟨⟨[0,0,1,0,1,7],⟨[0],[]⟩⟩,[(1989,.height 4),(5609,.height 5),(6285,.vote 1 2),(41519,.vote 2 3),(28192,.vote 3 4),(10984,.vote 4 5),(2541,.both 3 4),(2881,.both 4 5)],0x100000007755e2141000000067470579100000005a11ddb6100000003fc9f687100000003ccdd9581000000032bec5d51000000029d7011c100000002ada6e23100000002285f229100000002285f229100000001ec7f740100000003ae986dc100000002766a04a1000000021061d57100000001955f55f1000000018c4d45d100000000f03455d100000000f03455d100000000a836cba100000001d43932a1000000009c11dcc1000000009c157921000000000000000,0x1c1949d8249242468080100000,7⟩,
  ⟨⟨[0,0,1,0,1,8],⟨[0],[]⟩⟩,[(189,.height 4),(30483,.height 5),(9259,.both 1 2),(45181,.nested 2 3),(14887,.successor 3)],0x10000001130217d2100000011e740a5310000000ca9030561000000042d05f7e100000001dea62e010000001f835b0ca100000017712497e100000018c509523100000011cdff7561000000073d7b065100000003920a24010000001104df45210000000c88915b61000000040c944de100000001c9051201000000174b4aa6e100000011ad8dcb61000000072271a351000000037c690801000000159bdf70e10000000f46aac12100000010033230310000000aca5cd761000000024e5fc9e1000000000ad08e010000000f263917210000000ab4bbbb610000000238beade1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,1,9],⟨[0],[]⟩⟩,[(184,.height 4),(30086,.height 5),(9157,.both 1 2),(45237,.nested 2 3),(15336,.successor 3)],0x1000000111308e3e100000011dc148f510000000c98f62da1000000040d4b742100000001c5b376010000001f2cccc011000000172fbbc35100000018598fea510000001175bc49a100000006f86c3f2100000003610f140100000010e8dcfde10000000c795197a100000003eda6de2100000001b0963001000000170ae22b5100000011562659a100000006de19f721000000034c0074010000000f42b0d1e10000000ad33411a10000000247895821000000000a8750010000000f231ae1e10000000abe2571a100000002327ab821000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,1,10],⟨[0],[]⟩⟩,[(174,.height 4),(28831,.height 5),(10966,.both 1 2),(44343,.nested 2 3),(15686,.successor 3)],0x1000000111f45f6c100000010b325dfa10000000bc8297741000000044b766ac10000000195f357010000001e8ba40c0100000016dcc07cc1000000167a9539a1000000101c7e60410000000722bc0ec10000000304135e0100000010f772a6c10000000baa4afb41000000042d97eec1000000018209af0100000016b9e796c10000000ffe9fe4410000000709d7fcc100000002f029b6010000000f18381ea10000000a323620410000000009f4d4010000000a1e4c7841000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,1,11],⟨[0],[]⟩⟩,[(172,.height 4),(28689,.height 5),(10876,.both 1 2),(44390,.nested 2 3),(15872,.successor 3)],0x10000001111ef7c8100000010b57476410000000bc62abf81000000043bce6281000000018c1bcf010000001e51a2a20100000016aa81c4810000001657d6f3410000000ffebf2a810000000700c4868100000002f114160100000010eaa002810000000ba8b2cd81000000041e56708100000001787b650100000016880f68810000000fe138928100000006e829b28100000002dd6506010000000a3a1d96810000000009d788010000000a266e8681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,1,13],⟨[0],[]⟩⟩,[(1079,.height 4),(25897,.height 5),(5099,.vote 2 3),(8100,.both 1 2),(42786,.nested 2 3),(17040,.successor 3)],0x10000001003297f8100000010fe3d02c10000000bd9ad568100000003845af781000000014c6c19010000001a09777f4100000012f30c87c100000013f711f5c10000000dd96da3810000000581cb49a10000000276488a010000000f414c97810000000b558e188100000003003bb98100000001060a8501000000121af4b4c10000000d3f137a8100000004e77120a100000001facd3601000000026d089e81000000003dbdaa0100000001f18d4a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,1,15],⟨[0],[]⟩⟩,[(989,.height 4),(26225,.height 5),(10116,.both 1 2),(44373,.nested 2 3),(18297,.successor 3)],0x100000010d6fac30100000010d7db07810000000bbb16aa0100000003daf7f481000000012c76f2010000001b8a0d7281000000141eada521000000137ec6bd810000000d8373470100000005a35491810000000236d36c010000001024ae3b010000000b41617001000000036142ba8100000000eb5906010000001374e7bb210000000cf5f904010000000515da4e8100000001c5a4d0010000000038974e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,1,17],⟨[0],[]⟩⟩,[(5465,.height 1),(29720,.height 5),(8108,.gap 1 4),(14453,.nested 2 3),(26107,.both 3 4),(16148,.successor 4)],0x100000019c6a65fb1000000112ef79ba100000011f0c64ee100000010af6471810000000a1cb7fe01000000112ef997c100000011f0c8ca110000000b1dc4be410000000b9e639b710000000a1cbaf831000000048ce2e7e100000016fe64ff610000000f288047110000000da6d7a3d100000007958d50510000000f2883414100000008d6f1a8e100000007958fcb8100000003089898010000000f2896401100000008d7017d3100000007959f9fd10000000308a541e100000008d703f8610000000409c255810000000308a73e01000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,0,1,19],⟨[0],[]⟩⟩,[(30405,.height 5),(12528,.vote 2 3),(1392,.vote 2 4),(13690,.nested 2 3),(28693,.both 3 4),(13292,.successor 4)],0x1000000190ccdbd3100000018ebdf95410000001723329eb10000000f4cc91fe10000000cbff336010000000faec454310000000f4cd164c10000000d71992cc10000000d0fa63d5100000007a66c3da100000005bcd11f21000000172334fb61000000131fe16a910000000cbff45031000000098ff549210000000cc000b781000000098fff9f4100000005bcd2110100000003d336b6010000000b797d9f4100000003d3271e2100000003d32f6301000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,1,21],⟨[0],[]⟩⟩,[(1892,.height 1),(25915,.height 5),(4217,.successor 0),(10363,.both 1 2),(16872,.nested 2 3),(27843,.both 3 4),(12898,.successor 4)],0x100000015598125910000000e8c0de7710000000e65a1a4a100000010008bbc2100000009b2cc9a010000000e8c027a710000000e65935c6100000008ba6862910000000816131af100000009b2bb7681000000045d3a29e100000013e94899d10000000cb1c993810000000d17c94c2100000007462135910000000cb1b8700100000006eea548e1000000074612ed5100000002e8d6b60100000007461b5bf100000002e8dd74e100000002e8d207e1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,0,1,23],⟨[0],[]⟩⟩,[(26992,.height 5),(21946,.vote 2 3),(12991,.nested 2 3),(26018,.both 3 4),(12053,.successor 4)],0x100000017aa2f33910000001743f946b1000000153ba58a710000000d5b5368910000000b216ffa010000000dfdf2ffd10000000da5adfbd10000000b940d30510000000b372452b100000006ada7ee1100000005023e3e41000000153b9fa06100000010fc802ca10000000b216a74e10000000859106f110000000b371e68a100000008a369d38100000005023983010000000356d102010000000356d5bd41000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,1,25],⟨[0],[]⟩⟩,[(2822,.height 1),(42454,.height 5),(17112,.nested 1 3),(19370,.nested 2 3),(18241,.successor 3)],0x10000002078c43cc10000001b0f5a198100000015a5e3250100000015a5dbd2010000000ad2f53c0100000024fb4d26810000001dc406edc10000001773af5c01000000120a386781000000120a2d6b01000000081e37ed010000001dc406edc1000000120a386781000000120a2d6b01000000081e37ed01000000185a86d1810000000d87a963410000000d87a03b8100000005697a9e010000000d879713c10000000569734b0100000005696bf801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,1,27],⟨[0],[]⟩⟩,[(48755,.height 5),(9456,.vote 2 3),(27860,.nested 2 3),(13930,.successor 3)],0x1000000230729430100000026eb832e010000001f22cf58010000001375c197010000000f9167ac0100000026eb832e010000001f22cf580100000021bb0b4a0100000019f25774010000000f9167ac010000000bad0dc1010000001f22cf58010000001b3e756d010000000f9167ac010000000bad0dc10100000019f25774010000001375c197010000000bad0dc10100000007c8b3d60100000007c8b3d601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,1,29],⟨[0],[]⟩⟩,[(36191,.height 5),(9773,.vote 2 3),(24562,.both 1 2),(19649,.nested 2 3),(9825,.successor 3)],0x10000001c7f86fb01000000141b24ef4100000010fa1206a10000001792e6eac10000000bc96bb7810000001ad277cad1000000187b1a52f10000000f09163a110000000c4a6bd4f100000013a5070fe100000008d7030e01000000198d2cf7810000000dede786f100000013a51826e100000008d711b401000000141d7ea8c1000000093e44fec10000000ebbc7b09100000005e4acb40100000005e4bfd941000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,1,31],⟨[0],[]⟩⟩,[(29590,.height 5),(10100,.both 1 2),(44859,.nested 2 3),(15451,.successor 3)],0x100000011081a090100000011382ab9010000000c24e10c0100000004202aa98100000001a95929010000002138f307610000001960257d2100000018fa5150010000001257b78401000000095995dfa100000004bd8f630100000010fdb005010000000c1a7708010000000415c0a581000000019eef25010000001666fb36610000000f2ead42010000000729f6df8100000003290a4201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,2],⟨[0],[]⟩⟩,[(5205,.height 4),(26411,.vote 0 1),(19499,.vote 1 2),(27450,.vote 2 3),(21181,.vote 3 4),(82,.nested 2 3),(173,.both 3 4)],0x1000000049f7346c10000000409f292410000000373b79aa100000002d621beb1000000024741ab6100000002e4b99a1100000001beed3311000000012f52dca1000000012c64212100000001b04389910000000120a933210000000017a25f510000000011bc01410000000005ef45210000000008cc32810000000005dd7701000000000000000,0xf69c827b37b8f9d5f47f261f8e,25⟩,
  ⟨⟨[0,0,1,0,3,1],⟨[0],[]⟩⟩,[(11067,.height 5),(6709,.vote 1 2),(35057,.vote 2 3),(17401,.vote 3 4),(13192,.vote 4 5),(221,.successor 1),(2863,.nested 2 3),(6001,.both 3 4),(7488,.nested 4 5)],0x10000000a864c86d100000009152725e100000007ffed4ca10000000599aa377100000004ccc3c6e1000000063f7da0310000000599906bb100000004aec67d1100000003fff28ea100000003333a37d100000002666159a100000003fff3e73100000001fffc3d8100000001fff6512100000000cccac20100000006ecbc1dd100000004ccc244a100000002cce4907100000002666380e1000000033331101100000001fff7a9a100000001333f52d100000000cccbd5a100000002665ec3c100000000cccbd5a100000000ccc71881000000000000000,0x20787131c4906000000,6⟩,
  ⟨⟨[0,0,1,0,3,2],⟨[0],[]⟩⟩,[(7835,.height 5),(10800,.vote 1 2),(36357,.vote 2 3),(20758,.vote 3 4),(13944,.vote 4 5),(1824,.nested 2 3),(3823,.both 3 4),(4658,.nested 4 5)],0x100000007d082834100000006f48a656100000005e6043ee1000000039f874d1100000003a8cfcd2100000004906434f100000003cbb7b23100000003d9f54a81000000030caa4a3100000002377f78b100000001ee11cb6100000002cc7866710000000186507af1000000018650a78100000000b5ca160100000003c27d0261000000030edbe6e10000000187718b2100000001b8970881000000014631133100000000827d9f6100000001876308c10000000082764c610000000082767001000000000000000,0x30781e627588a030000000000000,7⟩,
  ⟨⟨[0,0,1,0,3,3],⟨[0],[]⟩⟩,[(7193,.height 5),(10025,.vote 1 2),(37420,.vote 2 3),(22160,.vote 3 4),(15664,.vote 4 5),(1334,.nested 2 3),(2797,.both 3 4),(3407,.nested 4 5)],0x10000000759909241000000065e190461000000059f21b02100000003cb3781f100000003a8329461000000045a3a481100000003acbfe191000000039b584cf1000000030c1e0341000000027032e4d10000000210adbda10000000274c1c6110000000186245561000000018610914100000000d8a2fc01000000023c95c021000000011e49a06100000000ee868d41000000005f67c5a1000000011e5e6f41000000005f7a1521000000005f6a4501000000000000000,0x3cf03f389de225000d0004000800000,7⟩,
  ⟨⟨[0,0,1,0,3,5],⟨[0],[]⟩⟩,[(1636,.height 4),(4310,.height 5),(6969,.vote 1 2),(39608,.vote 2 3),(26436,.vote 3 4),(20166,.vote 4 5),(56,.both 1 2),(818,.both 3 4)],0x1000000062ae39881000000057b2431c100000004d2beb141000000040f086de1000000037a99afc100000003b99a35a10000000327ced721000000032421f1210000000294dc014100000002b3eb81a1000000021f7ca94100000001ec93f421000000015b1d0681000000016ef6210100000000f69ec40100000000afdcbfe10000000096bd63c1000000004b5e97a100000000323f214100000000323f2141000000000000000,0x7deed3ffe3ed4f678cdda7ffc746495fff822086f001e800dfff0000000,22⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,0,3,7,1],⟨[0],[]⟩⟩,[(10928,.height 6),(33396,.vote 2 3),(18676,.vote 3 4),(9176,.vote 4 5),(10098,.vote 5 6),(372,.nested 2 3),(3578,.both 3 4),(6319,.both 4 5),(7459,.nested 5 6)],0x10000000b52a886a10000000bd39ebd110000000adaf2118100000008624821e100000007c0f1f82100000006fd3bd4a1000000066dabd1010000000602f82481000000056d8b1011000000058c83432100000004a6f9fa61000000056d87bfa100000003e0806f61000000031a0a24f10000000253812ae100000003e067f1e100000001f03420c100000001f03e435100000000c67f6e01000000070eeba9a100000006fa74eb8100000004e50ab2e100000004a6f440210000000353ae190100000002b6cd0f1100000002d5c5422100000002537bb061000000031a09859100000001f041dc610000000129cb91f100000000c6824ee100000002536d538100000000c67712a100000000c67f2e41000000000000000,0xc568000000000000,5⟩,
  ⟨⟨[0,0,1,0,3,7,2],⟨[0],[]⟩⟩,[(9629,.height 6),(14801,.vote 0 1),(27467,.vote 2 3),(13325,.vote 3 4),(11257,.vote 4 5),(7770,.vote 5 6),(130,.nested 0 1),(327,.nested 2 3),(3153,.both 3 4),(5568,.both 4 5),(6573,.nested 5 6)],0x100000008c9b511d10000000ad31035a10000000990a214a100000006983b57b100000006d503756100000006cb3555d10000000544665e1100000005b32a149100000004c8378c61000000047e252a1100000004195d8aa100000004c86f4f31000000036a8f83e100000002bb901ec1000000020caed181000000036a73d91100000001b529f18100000001b54a060100000000aedda00100000007114d45a100000006264df4a100000004198cf56100000002f7b3949100000002642fdc61000000020cc4aaa100000002bbd00ad100000001b56573e10000000106660ec100000000aef39181000000020cb240e100000000aedd87a100000000aef731a1000000000000000,0x7190000c00410004000,6⟩,
  ⟨⟨[0,0,1,0,3,7,3],⟨[0],[]⟩⟩,[(8741,.height 6),(36936,.vote 2 3),(20012,.vote 3 4),(13053,.vote 4 5),(7077,.vote 5 6),(297,.nested 2 3),(2862,.both 3 4),(5055,.both 4 5),(5966,.nested 5 6)],0x1000000080e8299a10000000975b4f09100000008aecd7381000000060a0f8f610000000633b659210000000581a7284100000004ced4f58100000004ced4f581000000045754cad1000000041adac0a100000003b89af5e1000000045776f4c10000000319e41321000000027b0c553100000001dc4e37610000000319f1ed41000000018cf5b1e1000000018cfe1271000000009ec96a010000000594de618100000003b890b121000000022b93d7d100000001dc3eb7e1000000027b196811000000018cec8a2100000000ee14cc31000000009ebb636100000001dc5e8701000000009ec7f121000000009ecea4c1000000000000000,0x71358040440080408000000000000000,6⟩,
  ⟨⟨[0,0,1,0,3,7,5],⟨[0],[]⟩⟩,[(5975,.height 6),(4340,.vote 1 2),(38484,.vote 2 3),(21893,.vote 3 4),(11894,.vote 4 5),(8212,.vote 5 6),(1803,.both 3 4),(3360,.both 4 5),(4039,.nested 5 6)],0x100000007246e1ec1000000066ad5e7e100000005c6f47ce100000004b23fc4910000000453c40f21000000035b7c403100000002e41f9c3100000002e41f9c3100000002779e5e21000000031afee0310000000298aacae100000002bf7119610000000229d6c8f100000001732e4a41000000014c51e0810000000229edb1010000000114fb3c510000000114e9a851000000006ec7600100000002bfbe94910000000298a68f210000000197451031000000014c54aae10000000114e458f1000000006ec32081000000014c5d2da1000000006ece69e1000000006ec059e1000000000000000,0x21800916b4feb800040008008014004001480200000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,0,3,7,7],⟨[0],[]⟩⟩,[(5501,.height 6),(6232,.vote 1 2),(37982,.vote 2 3),(22265,.vote 3 4),(12193,.vote 4 5),(7354,.vote 5 6),(1660,.both 3 4),(3093,.both 4 5),(3719,.nested 5 6)],0x10000000693631d4100000005e88446b10000000551a2cdc100000003e87d294100000003fbe520a1000000031750662100000002a96c132100000002a96c13210000000245866ef100000002a6bcd9c10000000263f1f4e10000000287a75e7100000001fde9a3210000000155c06b510000000131f672a100000001fde269f100000000fef11d8100000000feeaf8e10000000065f7840100000002640710a100000001320b68e100000000fefed9210000000066076aa10000000131f0d0c10000000065fc93a10000000065f7a981000000000000000,0x1825b69fd70800800828014008002000000c000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,0,3,7,8],⟨[0],[]⟩⟩,[(6766,.height 4),(18099,.height 6),(63801,.vote 2 3),(4567,.nested 2 3),(6766,.slope 5 6)],0x10000000d83c683c10000000db52d4de10000000acd1e2da100000008d4020301000000067a4e5e010000000db35be9410000000acf8913210000000bb23a4b0100000008bd032bc10000000711f0ba01000000050e8a968100000007145b9f8100000002c764b30100000004c2ebc32100000001c6e7140100000005b8bab401000000050e8a968100000002c764b30100000002887abe010000000aae43ec810000000870cbd18100000008ae18338100000006879cbd41000000054b09a60100000003c7e25201000000038b63428100000001832754010000000183275401000000000000000,0x3ef54030070900000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,0,3,7,9],⟨[0],[]⟩⟩,[(6529,.height 4),(19428,.height 6),(61144,.vote 2 3),(6370,.nested 2 3),(6529,.slope 5 6)],0x10000000e1559f8810000000e681f8bc10000000b53ecfb4100000008bd015701000000068b19af010000000f74f1e7c10000000baa8011410000000db42fb40100000009e9bddd810000000742dd2401000000056d994e010000000799703a0100000002e6a2bf0100000005d421794100000002274a5f0100000005d04ddc01000000056d994e0100000002e6a2bf0100000002e216320100000008e9abe90100000006f0dcb581000000051b92c50100000003a5fb1f0100000003f801a801000000017597a601000000017597a601000000000000000,0x1ee40100c080000000000000000,7⟩,
  ⟨⟨[0,0,1,0,3,7,10],⟨[0],[]⟩⟩,[(6510,.height 4),(19394,.height 6),(61213,.vote 2 3),(6374,.nested 2 3),(6510,.slope 5 6)],0x10000000e0dec1d810000000e60db31c10000000b4e257d410000000923c76601000000068715da0100000010fdfaf8810000000d8329a7810000000d2b3fb41100000009e6b57f810000000850494f01000000056b2abf01000000079608a50100000002e51e900100000005d36a5e410000000226f9ce0100000005ccd53001000000056b2abf0100000002e51e900100000002e13a7801000000094607770100000006ed926c8100000003a343520100000003f6a96b0100000001748154010000000174815401000000000000000,0x1ee40100c080000000000000000,7⟩,
  ⟨⟨[0,0,1,0,3,7,11],⟨[0],[]⟩⟩,[(6366,.height 4),(19116,.height 6),(61609,.vote 2 3),(158,.vote 4 5),(6384,.nested 2 3),(6366,.slope 5 6)],0x10000000dd2db44010000000e26a7e7010000000b1ff2b50100000008f7cc9c010000000667e19201000000112c5890910000000d5b5daa810000000d8928140100000009cbcd120100000008305428010000000557486a01000000077a322e0100000002d90bbe0100000005cab9a30100000002236d9a0100000005b193a6010000000557486a0100000002d90bbe0100000002d98f940100000006d7760601000000039571b90100000003eb047601000000016c43f401000000016c43f401000000000000000,0x1ee40100c080000000000000000,7⟩,
  ⟨⟨[0,0,1,0,3,7,13],⟨[0],[]⟩⟩,[(3427,.height 4),(17532,.height 6),(65075,.vote 2 3),(4921,.nested 2 3),(1873,.both 4 5),(7173,.slope 5 6)],0x10000000a77ffa6f10000000ab6b879d1000000083fd1d8e1000000061c7e3a71000000046c3d70510000000b9daecab100000008960d63f10000000a49e4e371000000074633c78100000004de6ee37100000003719fbc91000000052db50f9100000001674bf01100000003d8fa83f100000000bceeaa4100000004c8e8a2710000000469dd9581000000025f89c9010000000250bf2a0100000004314164710000000309dd42110000000137254da10000000137254da1000000000000000,0xfbd40002074200001000000000000000000,8⟩,
  ⟨⟨[0,0,1,0,3,7,15],⟨[0],[]⟩⟩,[(3786,.height 4),(17786,.height 6),(64544,.vote 2 3),(5359,.nested 2 3),(1579,.both 4 5),(6945,.slope 5 6)],0x10000000af06f77510000000b36adf2f100000008aa7d4da100000006d08abf0100000004ad8639710000000ddf4dcc210000000a93d0cdc10000000af03b08d100000007cab7e6810000000620b530a100000003be2b3081000000058a9a7831000000019e91ffb10000000449e1265100000000fe3556c100000004e1f508d1000000048f71c7d1000000026fd89701000000026c53b60100000003102498310000000139af8fe10000000139a0e9e1000000000000000,0x3ef5000107420000800000000000000000,8⟩,
  ⟨⟨[0,0,1,0,3,7,19],⟨[0],[]⟩⟩,[(575,.height 5),(10982,.height 6),(50359,.vote 2 3),(27359,.vote 3 4),(68,.vote 4 5),(4427,.both 3 4),(2051,.successor 4),(4178,.slope 5 6)],0x100000007c2100cb10000000959fc3161000000084a042b61000000051a25aed1000000051a1f7ba100000003c63501f100000002fa3753f100000002fa3753f1000000027236cee100000002723b50f100000001ea3acbe100000004d6066f2100000002fa21ead1000000016239270100000000da3d240100000003b7e654a10000000197f9aae100000002a7e0c9d1000000010ff80601000000043fc98db100000002a7e0c9d10000000197f40901000000010ff80601000000010fef01e1000000000000000,0xb30005800082000000000,7⟩,
  ⟨⟨[0,0,1,0,3,7,23],⟨[0],[]⟩⟩,[(10,.height 5),(10511,.height 6),(49798,.vote 2 3),(29465,.vote 3 4),(4031,.both 3 4),(1867,.successor 4),(4317,.slope 5 6)],0x100000006c681a2f10000000839e0dee100000007424914e1000000045b896891000000045b8834210000000395731d1100000002d384014100000002e82653c1000000026c5c78f100000001f0912e310000000174c75361000000045ba47b01000000026c6ec8710000000174d1e501000000007d3a1b0100000003628234210000000173591d61000000026b00927100000000f797ca01000000026b00927100000000f797ca0100000000f79bde61000000000000000,0x4b4002c00821040000000000,7⟩,
  ⟨⟨[0,0,1,0,3,7,27],⟨[0],[]⟩⟩,[(1621,.height 5),(17596,.height 6),(65596,.vote 2 3),(7199,.vote 4 5),(7988,.slope 5 6)],0x10000000cb7c21f010000000cb7c21f010000000a91f49c01000000086c2719010000000646599601000000097f118401000000075944010100000007594401010000000533767e01000000064659960100000004208c1301000000086c27190100000004208c1301000000030da8fb0100000001fabe9001000000044b8c60010000000338a948010000000338a948010000000225c630010000000338bf41010000000225d4d601000000000000000,0xed3800000000600000000000000,6⟩,
  ⟨⟨[0,0,1,0,3,7,31],⟨[0],[]⟩⟩,[(2790,.height 5),(15253,.height 6),(67070,.vote 2 3),(8656,.vote 4 5),(6232,.slope 5 6)],0x10000000ca63fb3010000000ca63fb3010000000aa208d201000000089dd1f10100000006999b10010000000aa208d201000000089dd1f101000000089dd1f10100000006999b100100000006999b10010000000495642f01000000089dd1f1010000000495642f010000000495642f0100000002912d4e0100000004085f1c010000000306475501000000030647550100000002042f8e0100000002043e3401000000000000000,0x1da70004000200000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,0,3,7,39],⟨[0],[]⟩⟩,[(11794,.height 6),(24529,.vote 2 3),(11500,.vote 3 4),(10475,.vote 4 5),(556,.successor 0),(4044,.successor 1),(6025,.nested 2 3),(10544,.both 3 4),(14032,.both 4 5),(6500,.successor 5)],0x100000009fb5156810000000982b713410000000867ad5381000000060e57670100000005e223f401000000070202838100000005c725a7c10000000437fa27c100000003b466b40100000003b07dfb01000000033cc88e0100000005ea8fb48100000003f1b4ab01000000025dc9ec8100000001c659c00100000005eaac270100000002f556390100000002f54fc701000000012eecd401000000038cd01801000000012ef1c001000000012eec9801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,3,7,47],⟨[0],[]⟩⟩,[(21367,.height 6),(52924,.vote 2 3),(5239,.nested 2 3),(2619,.successor 3),(12200,.both 4 5),(5652,.successor 5)],0x10000001098f8158100000010a18654a10000000de77659e10000000cf8c781c10000000bb5701dc100000011436b56810000000e6fac68410000000e6fac68410000000bb5951a810000000b05572f0100000009c1f8780100000008c7ff4e0100000005dab261c100000005dac7fd01000000046414290100000009c1db6a81000000075172a9410000000463fb420100000002ed5bf00100000002ed663101000000000000000,0x20800000000000,5⟩,
  ⟨⟨[0,0,1,0,3,7,55],⟨[0],[]⟩⟩,[(4329,.height 6),(38737,.vote 2 3),(32611,.vote 3 4),(24274,.vote 4 5),(49,.both 3 4)],0x100000004d2d8a91100000004d4c370210000000458e8e52100000003daeed1710000000360ca4be100000003d88664f1000000035df90dc1000000035e3943b100000002e3dffc8100000002e304f9d10000000268abb2a100000001f871c2e1000000017b15f41100000001ef6a2c0100000001738fa10100000002691535e10000000170f69ca100000000fdba254100000000f7b5160100000000030287a1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,0,3,7,63],⟨[0],[]⟩⟩,[(22341,.height 6),(77659,.vote 2 3)],0x100000013f972f80100000013f972f801000000117a4499010000000efb163a010000000c7be7db01000000117a4499010000000efb163a010000000efb163a010000000c7be7db010000000c7be7db0100000009fcb97c010000000efb163a0100000009fcb97c0100000009fcb97c01000000077d8b1d0100000009fcb97c01000000077d8b1d01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,8],⟨[0],[]⟩⟩,[(4430,.height 4),(23435,.height 5),(7358,.wait 1 2 1),(44022,.nested 2 3),(20754,.successor 3)],0x1000000112893ea0100000012e35f39810000000d0c03f20100000003ad581681000000015d4d630100000019d8e648c100000012d35b4901000000145a7765010000000e3b2f078100000004c845498100000001fc9e4c810000000b077c800100000000564285010000000bda7c9d01000000009968760100000017734470c100000010ba6dac01000000127538fb810000000ca2a4d9010000000348c0228100000000fd7c94010000000aa7abb101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,9],⟨[0],[]⟩⟩,[(5104,.height 4),(23495,.height 5),(10188,.both 1 2),(42275,.nested 2 3),(18938,.successor 3)],0x1000000121366ce0100000011debfc0810000000c993c2d0100000004c0de548100000001b882ff010000001bc331a18100000014c6eb2b410000001452d0aa010000000e8f71d9810000000678ac37c100000002b30231810000000a48167901000000008b6aeb010000000bbd22f6010000000104c0ee01000000117161c1010000000bfbbc5a010000000427e3bb8100000001240da00100000009b3a11a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,10],⟨[0],[]⟩⟩,[(149,.height 4),(26472,.height 5),(10202,.wait 1 2 1),(44751,.nested 2 3),(18427,.successor 3)],0x1000000104f3dfd81000000106ebda8c10000000b49b467810000000386a6558100000000ffa1e5010000001b1909428100000013d2ce138100000013f24dbec10000000deb552281000000054657b58100000001dd63ea010000000b302f338100000000eea34f010000000dd1c1488100000001cc56ae010000000f6aee6dc10000000a4a2128810000000008869e010000000a3913ec81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,11],⟨[0],[]⟩⟩,[(145,.height 4),(26215,.height 5),(10349,.both 1 2),(44680,.nested 2 3),(18610,.successor 3)],0x10000001059dfce61000000106281d5910000000b5a2db621000000037677d02100000000f278c1010000001ac710cb6100000013ab747b6100000013b41682910000000dd653b721000000051d2f252100000001c3c16a010000000b4149a42100000000e1e0b5010000000dbd6fa52100000001b3295e010000000a67b4f52100000000084c06010000000a571ce921000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,13],⟨[0],[]⟩⟩,[(451,.height 4),(25745,.height 5),(10952,.wait 1 2 1),(44233,.nested 2 3),(18619,.successor 3)],0x1000000106aa9858100000010044be7410000000aff16d78100000003b2c9680100000000f4acb8010000001a2a3d252100000012cd1f3fc1000000125a97f7410000000c8d41fe810000000597088f8100000001cb5da8010000000ac3fb018100000000d35f54010000000c4cbde1810000000197c0c40100000002d42ba9010000000019ce7201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,15],⟨[0],[]⟩⟩,[(271,.height 4),(25462,.height 5),(12418,.wait 1 2 1),(43591,.nested 2 3),(18257,.successor 3)],0x100000010884667810000000f297ff0c10000000a6a6e33810000000400ec018100000000ec4ab9010000001a082d1d8100000012f3b841010000001182074ac10000000bf87c0e81000000059a64398100000001bb4972010000000a4417bf8100000000d575ff010000000bd1b7bd81000000019c45fe01000000000f81ba01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,19],⟨[0],[]⟩⟩,[(20504,.height 5),(29986,.vote 2 3),(8560,.vote 3 4),(949,.successor 0),(5363,.successor 1),(7822,.nested 2 3),(16090,.wait 3 4 3),(10726,.successor 4)],0x10000000f15e4c9010000000f3110e7410000000dfe2be60100000008bdd1f68100000007a61913810000000afcd75e110000000887886001000000072dc24f01000000071297f681000000045eeadf01000000034731fc010000000aed5d32010000000576b32ce10000000576b7e641000000022f806c01000000068e63bc01000000022f755181000000022f791901000000000000000,0x210,4⟩,
  ⟨⟨[0,0,1,0,3,23],⟨[0],[]⟩⟩,[(17906,.height 5),(45684,.vote 2 3),(27858,.vote 3 4),(8552,.wait 3 4 3)],0x10000000d8022d4010000000e8bc2df010000000c748416010000000951a542010000000846068401000000079c43dc01000000068055560100000006a91cca01000000059d7e0c01000000052327b001000000041788f2010000000b3b029901000000079dccc2810000000600e26201000000040096ec010000000217401601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,3,27],⟨[0],[]⟩⟩,[(50167,.height 5),(6832,.vote 2 3),(28667,.nested 2 3),(14334,.successor 3)],0x1000000240ae62e81000000280c2011410000002009b1ca01000000140609a0010000001004d53b81000000280bf7c8c1000000200990d48100000022b511a3010000001ab2aaaec10000001004c2ec010000000c039231010000001c087d65810000000c03a0d70100000014060162a1000000080261760100000008026c7281000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,3,31],⟨[0],[]⟩⟩,[(34612,.height 5),(65388,.vote 2 3)],0x10000001b13cd04010000001b13cd040100000017358b28010000001357494c010000000f7907700100000017358b28010000001357494c010000001357494c010000000f790770010000000f790770010000000b9ac594010000001357494c010000000b9ac594010000000b9ac5940100000007bc83b801000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,0,5,1],⟨[0],[]⟩⟩,[(10813,.height 5),(10638,.vote 1 2),(34543,.vote 2 3),(16235,.vote 3 4),(12156,.vote 4 5),(3502,.both 1 2),(1622,.successor 2),(3437,.wait 3 4 3),(7054,.nested 4 5)],0x10000000aec1936810000000801eb2cc1000000078fbfed41000000072443a961000000050a83eec10000000517b0132100000005e1862cc10000000362e6bc61000000035c4a16410000000433737f3100000002853f1b0100000003c7faf3410000000219c1d7f10000000219c1f5f100000000d7177a0100000006b8a3d48100000004336205410000000433717e6100000002853d80c100000002f0b401c100000001428f65410000000219b8ce3100000000d71027010000000219c91ce100000000d71d32c100000000d71d4ac1000000000000000,0x7310c07001100,6⟩,
  ⟨⟨[0,0,1,0,5,2],⟨[0],[]⟩⟩,[(1554,.height 3),(1554,.height 4),(1867,.height 5),(26301,.vote 0 1),(25661,.vote 1 2),(23988,.vote 2 3),(10797,.vote 3 4),(8280,.vote 4 5)],0x1000000048498de0100000003f642e1010000000367ece4010000000280ab3b01000000024b40ea010000000317f5b301000000025435650100000001f2553e0100000001907517010000000163ff4101000000012e94f00100000001493cab0100000000f4b0618100000000a03ef301000000006ad4a201000000021586080100000001bc9a5c01000000010ac3040100000000b1d7580100000000856182010000000058ebac010000000058ebac01000000000000000,0x4e0731803ce63382011862401ccc670800002,9⟩,
  ⟨⟨[0,0,1,0,5,3],⟨[0],[]⟩⟩,[(1285,.height 4),(4309,.height 5),(16323,.vote 1 2),(34370,.vote 2 3),(24711,.vote 3 4),(18990,.vote 4 5),(13,.both 3 4)],0x100000005f6751ba10000000556626e1100000004b64fc08100000003f172746100000003762a656100000004b4a1e7910000000414f57091000000037548f99100000002d59c829100000002b13f1a210000000235f70b210000000173d73dd100000000f828f8410000000171d82d0100000000f6901e0100000000dc0f488100000000927a0b61000000006d3437910000000048d6cf210000000000cc6d21000000000000000,0x7f7fd9f9c4c07e72e03f5e7f8c8c060000000,13⟩,
  ⟨⟨[0,0,1,0,5,5],⟨[0],[]⟩⟩,[(5699,.height 5),(581,.vote 0 1),(11135,.vote 1 2),(40460,.vote 2 3),(21820,.vote 3 4),(16138,.vote 4 5),(1158,.both 1 2),(1158,.both 3 4),(1852,.nested 4 5)],0x100000005cbf32c0100000004f928afc100000004773d68c10000000465f594c10000000369a94f4100000003c99b13c10000000341c0da2100000002928732c100000002342cc0a100000002d4b9150100000001ff5417c1000000021c3805e1000000016a63dd81000000016a63dd8100000000dc208a01000000016383b1c100000000d547b14100000000b1c1d8e100000000471303c100000000b1d42861000000004721a9c1000000004721a9c1000000000000000,0xe0cf9a01c03f3cc1a817f3b2836c06c0200000,8⟩,
  ⟨⟨[0,0,1,0,5,7,1],⟨[0],[]⟩⟩,[(10603,.height 6),(21873,.vote 1 2),(16203,.vote 2 3),(6660,.vote 3 4),(12723,.vote 4 5),(15200,.vote 5 6),(408,.both 1 2),(3200,.both 3 4),(5962,.both 4 5),(7167,.nested 5 6)],0x10000000cf01e0b210000000b4f0c87310000000a19fe74a100000008694be17100000007a4bf823100000007aa761401000000077eb197410000000601246b01000000056d2250c100000005600eeba1000000049b80f1c100000004dd00334100000003d6ea68f1000000031255ffe1000000024dc4d0c100000003d6e7caa100000001eb7b385100000001eb776e0100000000c49c080100000008a55488c10000000693d0fa4100000004fd9a0361000000049b5d42c10000000409f3734100000002bd0034c100000002afeccfa1000000024dacd9c1000000028f2c1b4100000001eb6454f10000000126cfebe100000000c48cc0c1000000024db7008100000000c493584100000000c4905001000000000000000,0x720000480ce40000200,6⟩,
  ⟨⟨[0,0,1,0,5,7,2],⟨[0],[]⟩⟩,[(6061,.height 6),(14157,.vote 1 2),(33834,.vote 2 3),(18477,.vote 3 4),(9695,.vote 4 5),(8442,.vote 5 6),(1829,.both 3 4),(3408,.both 4 5),(4097,.nested 5 6)],0x10000000763578ea100000006cf64b1510000000600d62a8100000003f945f7210000000463b91ce100000004a057973100000004189c94d100000003bcd6519100000003267464d10000000280be1ae100000002a24055210000000272926e310000000231d8730100000001788f72c1000000015120c1810000000231da4c710000000118f25aa10000000118e96b21000000007061880100000004654c455100000003ceee828100000002a232fce100000001fb503191000000019d1f08d100000001511bbd210000000118e49f0100000000705db181000000015119e8610000000070605a210000000070593421000000000000000,0x4800034d740440000003000000001800000000000000000,7⟩,
  ⟨⟨[0,0,1,0,5,7,3],⟨[0],[]⟩⟩,[(5800,.height 6),(16427,.vote 1 2),(32706,.vote 2 3),(17648,.vote 3 4),(10212,.vote 4 5),(8274,.vote 5 6),(1751,.both 3 4),(3261,.both 4 5),(3921,.nested 5 6)],0x10000000711e0c281000000064c361c1100000005bea2972100000003cd6e2eb100000004334d4a4100000004432638f100000003eb5a06b1000000035b76b2f10000000303aa80b100000002651bcad100000002852cc7c10000000257a93bd10000000219b3f4010000000168580c5100000001429aeaa100000002198c3a71000000010cbfb821000000010cd7d331000000006b846a0100000003a50c852100000002853ba241000000018b5b0db100000001429f89c1000000010ce8eb01000000006b9216a10000000142855e61000000006b7b5c81000000006b8ea561000000000000000,0x240d434004002000013100000024b20000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,0,5,7,5],⟨[0],[]⟩⟩,[(6152,.height 6),(12274,.vote 1 2),(35620,.vote 2 3),(18609,.vote 3 4),(10443,.vote 4 5),(7196,.vote 5 6),(232,.wait 1 2 1),(1857,.both 3 4),(3459,.both 4 5),(4159,.nested 5 6)],0x10000000738334801000000067c67043100000005cf1ff66100000004e68e8bd1000000047491dac10000000454fee55100000003e0c09851000000035dfd155100000002e9bec851000000031e5a8d3100000002ac56e74100000002d25e97f1000000023a4eb4c100000001c838103100000001562d7561000000023a329bc1000000011d14d2a1000000011d22cd8100000000720a560100000002e56008d100000002ac6882c1000000018f366031000000015637e541000000017c3f95f1000000011d34ddc100000000ab1e3931000000007218c96100000001561e26a1000000007206528100000000721181a1000000000000000,0x800a8680050020000414000004082c0000000000200000000,7⟩,
  ⟨⟨[0,0,1,0,5,7,7],⟨[0],[]⟩⟩,[(4770,.height 6),(13475,.vote 1 2),(37395,.vote 2 3),(19456,.vote 3 4),(10994,.vote 4 5),(6563,.vote 5 6),(1440,.both 3 4),(2682,.both 4 5),(3225,.nested 5 6)],0x100000005a25515c10000000516d55dc1000000048b55a5c100000003208a6a6100000003745635c1000000036a4d84c1000000030b07dec100000002abc238c1000000024c7c92c100000001f834fc21000000021296dfc100000001ed22d78100000001ba2fc631000000012853b1e100000001094badc100000001ba155a2100000000dd02fc5100000000dd12f881000000005867d6010000000212b6ddc100000001095f5dc100000000dd2c2f3100000000587c01c1000000010942d8810000000058675a410000000058742401000000000000000,0x1c8caed87248c41a022488000000c70d0d920050088000058e5a1a920428041000000000000200000000000,9⟩,
  ⟨⟨[0,0,1,0,5,7,8],⟨[0],[]⟩⟩,[(5137,.height 4),(10305,.height 6),(31376,.vote 1 2),(42019,.vote 2 3),(6026,.vote 4 5),(5137,.slope 5 6)],0x10000000a5c919e0100000008a2c5080100000006e8f8720100000004fcff9f01000000046a071c0100000007c2528901000000069c61830100000005e58dec4100000004696fbe0100000003740ab28100000002e1122f81000000024e8b330100000001bb92b0010000000127b720010000000094be9d0100000003d70e990100000002e1122f8100000001bb92b0010000000127b720010000000809972a0100000006e3a6240100000005bdb51e010000000497c418010000000404cb95010000000371d3120100000001b8e989010000000125f106010000000125f10601000000000000000,0x3e1e6620801c323078731c000000200000,8⟩,
  ⟨⟨[0,0,1,0,5,7,9],⟨[0],[]⟩⟩,[(4993,.height 4),(10205,.height 6),(31245,.vote 1 2),(42796,.vote 2 3),(5767,.vote 4 5),(4993,.slope 5 6)],0x10000000a3d70de01000000088a9f640100000006d7cdea0100000004ed03d301000000045e2a000100000008461ec501000000067a72fd01000000060cce24010000000459fcaa010000000368c4f48100000002d9eb2181000000024e334f0100000001bf597c01000000012a3ba801000000009b61d50100000003cf502d0100000002d9eb218100000001bf597c01000000012a3ba80100000006b235e4010000000476ce980100000003e7f4c50100000003591af20100000001ac8d7901000000011db3a601000000011db3a601000000000000000,0x3e8f3300801c323078731c000000200000,8⟩,
  ⟨⟨[0,0,1,0,5,7,10],⟨[0],[]⟩⟩,[(4344,.height 4),(8688,.height 6),(29478,.vote 1 2),(43629,.vote 2 3),(4408,.vote 3 4),(5110,.vote 4 5),(4344,.slope 5 6)],0x10000000a0a57d00100000008957e98010000000720a560010000000587c6f7010000000436f2f00100000006cbf5b00100000005d364e00100000004f9e62a0100000003b8d5c80100000003b8d5c801000000026d6a0801000000026d6a08010000000174d938010000000174d93801000000007c48680100000003baaa8801000000026d6a08010000000174d9380100000000f890d00100000004dad4100100000003e243400100000002e9b2700100000000f890d00100000000f890d001000000000000000,0xf4c6010070c180f0e638000000,8⟩,
  ⟨⟨[0,0,1,0,5,7,11],⟨[0],[]⟩⟩,[(4308,.height 4),(8616,.height 6),(28779,.vote 1 2),(44094,.vote 2 3),(4824,.vote 3 4),(5070,.vote 4 5),(4308,.slope 5 6)],0x10000000a01fd240100000008903af001000000071e78bc01000000058a9c1001000000043af454010000000738cb040100000005c708d0010000000522b2800100000003b0f04c0100000003b0f04c01000000026843ac01000000026843ac010000000171c234010000000171c23401000000007b40bc0100000003bfb39801000000026843ac010000000171c2340100000000f681780100000003da05e00100000002e384680100000000f681780100000000f6817801000000000000000,0x7a6300803860c0787238000000,8⟩,
  ⟨⟨[0,0,1,0,5,7,13],⟨[0],[]⟩⟩,[(4488,.height 4),(10328,.height 6),(31996,.vote 1 2),(46208,.vote 2 3),(2493,.vote 4 5),(4488,.slope 5 6)],0x10000000a3cb270010000000894ced00100000006eceb300100000004e6a768010000000466405001000000098245d40100000007da62340100000006327e9401000000048a9af40100000003631e6c0100000002e2b754010000000275a7680100000001f5405001000000014e2ae00100000000cdc3c80100000003e5d9380100000002e2b7540100000001f5405001000000014e2ae0010000000382d1a80100000002ed00628100000001813548010000000100ce30010000000100ce3001000000000000000,0x1ec020001c3180f18c000000800000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,0,5,7,15],⟨[0],[]⟩⟩,[(4067,.height 4),(8135,.height 6),(27010,.vote 1 2),(46348,.vote 2 3),(6682,.vote 3 4),(3690,.vote 4 5),(4067,.slope 5 6)],0x100000009afc356010000000852a9380100000006f58f1a01000000057fdfa641000000043b5ade0100000007ba44c481000000065d2aa681000000050010888100000003a2f66a81000000037c2e70010000000245dc4c810000000245e74901000000015d28c401000000015d28c40100000000746a3f0100000003a2f2c1010000000245dc4c81000000015d28c40100000000e8c5d80100000002ba25960100000000e8b7320100000000e8b73201000000000000000,0x7b09010070c301e318000000020000,8⟩,
  ⟨⟨[0,0,1,0,5,7,21],⟨[0],[]⟩⟩,[(3036,.height 5),(4346,.height 6),(13871,.vote 1 2),(42562,.vote 2 3),(25325,.vote 3 4),(6724,.vote 4 5),(2828,.both 3 4),(1310,.successor 4)],0x100000008249d7981000000074b77b1c1000000067251ea010000000516e2ae8100000004c0065a8100000004949d63c1000000041252e5c100000003900867c1000000030dbde9c1000000030dbcdf8100000002b6e08b8100000003bb750261000000030dbbd541000000024312300100000001b24da4010000000260000e81000000010492e78100000001b24b0a6100000000adb8a80100000002430f114100000001b24b0a61000000010494fc0100000000adb8a80100000000adb69381000000000000000,0x528020020000000000,6⟩,
  ⟨⟨[0,0,1,0,5,7,23],⟨[0],[]⟩⟩,[(2875,.height 5),(4116,.height 6),(14540,.vote 1 2),(43357,.vote 2 3),(25304,.vote 3 4),(5890,.vote 4 5),(2678,.both 3 4),(1241,.successor 4)],0x100000007b63acec100000006e8958be1000000061af0490100000005242b1231000000047fa5c341000000045687a6e100000003db224be1000000035fbcf0e100000002e45795e100000003369a8ab10000000292153bc100000003c678fbd100000002e4467da1000000023fc7e701000000019b45a501000000023fdddc4100000000f6cf96c1000000019b42963100000000a4824201000000019b42963100000000a482420100000000a47fcfc1000000000000000,0x15400800800000000000,6⟩,
  ⟨⟨[0,0,1,0,5,7,29],⟨[0],[]⟩⟩,[(1507,.height 5),(11564,.height 6),(22862,.vote 1 2),(51015,.vote 2 3),(6070,.vote 4 5),(1955,.wait 1 2 1),(5028,.slope 5 6)],0x100000009f1041b410000000838a02e0100000006fa982a01000000069be01131000000047e88220100000008431e65410000000705166141000000054cb27401000000040eaa700100000004f56ed121000000030891450100000004f56ed1210000000308914501000000034249ff8100000001929a680100000002ebfc60010000000230fd48010000000230fd48010000000175fe300100000002ab4338410000000175ef8a01000000000000000,0xe8c000200000080000000008000000,6⟩,
  ⟨⟨[0,0,1,0,5,7,31],⟨[0],[]⟩⟩,[(1892,.height 5),(10745,.height 6),(27154,.vote 1 2),(49696,.vote 2 3),(6086,.vote 4 5),(4427,.slope 5 6)],0x10000000a3cab1d0100000008d31ef601000000076992cf01000000060006a80100000004967a810100000008d31ef601000000076992cf01000000060006a80100000004967a810100000004967a8101000000032cee5a0100000004967a8101000000032cee5a01000000032cee5a0100000001c362330100000002d309a801000000021e473e01000000021e473e01000000016984d4010000000169937a01000000000000000,0xd18000000000000000000,6⟩,
  ⟨⟨[0,0,1,0,5,7,39],⟨[0],[]⟩⟩,[(14272,.height 6),(39935,.vote 1 2),(2403,.vote 2 3),(22783,.vote 4 5),(2367,.wait 1 2 1),(5742,.both 3 4),(10697,.both 4 5),(1802,.successor 5)],0x10000000ad80a14e100000009c6ae3f6100000008c7aaa53100000008f896d711000000084824e1b1000000082bdd9be1000000077b8a72e10000000637121fa10000000586bef6a100000006372ebb310000000586c298a100000006373a04910000000586cde2010000000375cf2d9100000002c56eb0a100000008505ea0310000000534c14cb10000000534cf687100000002c98a04010000000371b7ab210000000160aa39610000000160b582c1000000000000000,0x84300000000000c0000000000,6⟩,
  ⟨⟨[0,0,1,0,5,7,47],⟨[0],[]⟩⟩,[(16586,.height 6),(44415,.vote 1 2),(17708,.vote 4 5),(5259,.wait 1 2 1),(235,.nested 2 3),(118,.successor 3),(10716,.both 4 5),(4964,.successor 5)],0x10000000e247e3b210000000b923820a10000000a491825610000000b925523e10000000a491da7610000000e243f83810000000cdb26db410000000a48e813c100000008ffcf6b810000000a490ee6c100000008ffdc4081000000066dc06921000000052492b661000000052488d20100000003db5ff58100000008923f9f41000000066da236e100000003db741601000000029243a00100000002923e2581000000000000000,0x200000480000,5⟩,
  ⟨⟨[0,0,1,0,5,7,55],⟨[0],[]⟩⟩,[(11662,.height 6),(38995,.vote 1 2),(8734,.vote 2 3),(35040,.vote 4 5),(5570,.wait 3 4 3)],0x10000000c954116c10000000b512952a100000009dc0db34100000008fcb7e08100000007f748df6100000007feb7f60100000007506cd20100000006a221ae0100000005f3d68a010000000643847d0100000005458b66010000000892ec5fa100000006d250234100000005369c280100000003e8f51e01000000055e79b54100000002aa3d520100000004f5e5fb61000000029b4e1401000000015c9d1b81000000000000000,0x2000000000,6⟩,
  ⟨⟨[0,0,1,0,5,7,63],⟨[0],[]⟩⟩,[(14118,.height 6),(34237,.vote 1 2),(51644,.vote 2 3)],0x10000000e3345e2010000000c9f5a90010000000b0b6f3e01000000097783ec0100000007e3989a010000000c9f5a90010000000b0b6f3e01000000097783ec0100000007e3989a0100000007e3989a01000000064fad480100000007e3989a01000000064fad4801000000064fad480100000004bbc1f601000000064fad480100000004bbc1f60100000004bbc1f6010000000327d6a401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,5,8],⟨[0],[]⟩⟩,[(12177,.height 4),(16630,.height 5),(46700,.vote 2 3),(11133,.wait 1 2 1),(8906,.nested 2 3),(4453,.successor 3)],0x1000000129946aaa10000000ef83624810000000c3f73c8010000000ef8462bf1000000091294140100000010549335f10000000ef833dc710000000ae305c88100000009128b88810000000c3f81282100000006cdef0f0100000009129a2121000000041529090100000006cdf419f100000002b8c606010000000ae309d14100000009129195a10000000571810f81000000041521b60100000006cdf419f100000002b8c6060100000002b8ca0ec1000000000000000,0x780000,7⟩,
  ⟨⟨[0,0,1,0,5,9],⟨[0],[]⟩⟩,[(12096,.height 4),(16272,.height 5),(13527,.vote 1 2),(34308,.vote 2 3),(11268,.both 1 2),(8352,.nested 2 3),(4176,.successor 3)],0x1000000144712f3810000000eaf63cb410000000c2aa2a6810000000edec6e021000000090321000100000012426087010000000edece20610000000b87e5870100000009032462410000000c2aa419c100000006c258c00100000009032559c1000000040e35400100000006c25c602100000002b4238001000000097684f381000000040e38268100000006c25c602100000002b423800100000002b4266681000000000000000,0xc0000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,0,5,10],⟨[0],[]⟩⟩,[(3550,.height 4),(18821,.height 5),(13710,.vote 1 2),(53621,.vote 2 3),(1331,.wait 1 2 1),(1065,.nested 2 3),(532,.successor 3),(7370,.slope 4 5)],0x10000000fabd90a710000000cf75a07410000000a868de881000000087de4fd1100000005a4f5ab0100000008693622c10000000730c7d60100000005a514cbc1000000046ca67f0100000005f8523641000000033432b4010000000549a3a31100000003a920c90100000003fc7d54410000000270ca4a0100000004e1b75e4100000003a94911810000000270d8f001000000000000000,0xd400000,5⟩,
  ⟨⟨[0,0,1,0,5,11],⟨[0],[]⟩⟩,[(3816,.height 4),(17957,.height 5),(16910,.vote 1 2),(54247,.vote 2 3),(7071,.slope 4 5)],0x10000000f83f54a010000000d150713010000000aa618dc0100000008372aa50100000005c83c6e01000000096ea56a0100000006ffb7330100000006ffb733010000000490c8fc0100000005c83c6e0100000003594e370100000004ddcdc80100000003a65a560100000003a65a5601000000026ee6e40100000003a6704f01000000026ef58a01000000000000000,0x1a800000,5⟩,
  ⟨⟨[0,0,1,0,5,13],⟨[0],[]⟩⟩,[(10316,.height 4),(16931,.height 5),(42665,.vote 2 3),(19471,.wait 1 2 1),(5847,.nested 2 3),(2924,.successor 3),(1846,.slope 4 5)],0x100000010fe3506410000000adf9c5ec10000000983a90d810000001180eb1bd100000008b7a7b6010000000f1e0c7e010000000dc2207fc100000007a38f2b410000000647a32d010000000ec797a7610000000647ae29810000000b8e67c1410000000413d81f010000000959213b5100000002b7dba6010000000959338ad100000002b7ea4c0100000004c2a55641000000000000000,0x6008020,5⟩,
  ⟨⟨[0,0,1,0,5,15],⟨[0],[]⟩⟩,[(100,.height 4),(24035,.height 5),(13295,.wait 1 2 1),(43253,.nested 2 3),(19318,.successor 3)],0x1000000101d9a8f310000000e4efd384100000009bacad28100000003e3ab2d4100000000981edf01000000184c079c2100000011a14d0c310000000fd8688d410000000ac01e3c8100000004e345bf4100000001195a5e0100000003d280a541000000008cad2f0100000004d4f7a341000000010de8ae010000000005b8d801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,5,21],⟨[0],[]⟩⟩,[(13028,.height 5),(14998,.vote 1 2),(24004,.vote 2 3),(10784,.vote 3 4),(199,.successor 0),(5423,.both 1 2),(9944,.nested 2 3),(14414,.wait 3 4 3),(7207,.successor 4)],0x10000000b0f58c5a1000000087519cb71000000072809526100000007280ec811000000048dd7138100000005dac4d99100000005344edf210000000340a1bd31000000029a231c610000000456517d9100000001f39ed50100000005db002c510000000340c64e210000000340be32f1000000014d148e010000000340d11e11000000014d23b081000000014d1d3461000000000000000,0x808,5⟩,
  ⟨⟨[0,0,1,0,5,23],⟨[0],[]⟩⟩,[(11701,.height 5),(18134,.vote 1 2),(36729,.vote 2 3),(14814,.vote 3 4),(3921,.nested 2 3),(9801,.wait 3 4 3),(4901,.successor 4)],0x10000000b6662f44100000009e1454da1000000085c27a70100000006147cb3410000000551ec59c100000005520de9c1000000048f78120100000003cce23a41000000030a4c6281000000030a450f810000000247b4b6010000000510f09ca100000003ccb33d310000000247a61001000000018519600100000001850f9dc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,5,29],⟨[0],[]⟩⟩,[(33086,.height 5),(18187,.vote 2 3),(22149,.wait 1 2 1),(17719,.nested 2 3),(8860,.successor 3)],0x100000019b8bd3a9100000012f3ea74410000000f91f5e24100000015a90d96410000000ad4846781000000185dffff0100000015a8e54dc10000000d89891fc10000000ad46e6e81000000120ccad121000000081f559201000000120cdbe821000000081f6438010000000d89992af1000000056a390c01000000056a417cc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,5,31],⟨[0],[]⟩⟩,[(23597,.height 5),(26161,.wait 1 2 1),(36868,.nested 2 3),(13374,.successor 3)],0x10000000ec8e2163100000007e4410f0100000005a746ee01000000079b8574c100000001304511010000001986e2b0c1000000146aaac4310000000c6480a5010000000905fd6c010000000c1bc50ac1000000036d7277010000000795a0aac1000000012a60470100000009d2ce10c10000000248f6fa01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,7,1],⟨[0],[]⟩⟩,[(9298,.height 5),(5640,.vote 1 2),(43396,.vote 2 3),(20717,.vote 3 4),(11967,.vote 4 5),(3358,.wait 3 4 3),(5625,.nested 4 5)],0x10000000990e1f481000000084e5fb301000000076393cf8100000005bf3ad84100000004ed0d4d81000000051e4e3b8100000004ed0f6bc100000003ca6a83810000000348b456410000000348b45641000000027686cb81000000020d6ceb2100000000d22bb60100000005bf3fc381000000041ae4f78100000002dfa1db4100000002768a2b81000000020d766ec1000000013b470f41000000013b470f4100000000d22f5f8100000000d22b6c81000000000000000,0x1700eca488080000000,7⟩,
  ⟨⟨[0,0,1,0,7,2],⟨[0],[]⟩⟩,[(4809,.height 5),(24925,.vote 0 1),(19050,.vote 1 2),(27858,.vote 2 3),(12605,.vote 3 4),(6109,.vote 4 5),(1737,.wait 3 4 3),(2909,.nested 4 5)],0x100000004eed44dc100000004756355a100000003d2554a0100000002a5b19581000000028c3932c100000003125fa541000000026297a541000000021f822f0100000001b2cfa54100000001893291c100000001461d1b81000000010fcaceb1000000006cb80801000000028c2731a1000000021f752a010000000146111ac100000000d95a170100000000a3039141000000006cad0b81000000006cb703c1000000000000000,0x2783c96c8a030c00139919206020,7⟩,
  ⟨⟨[0,0,1,0,7,3],⟨[0],[]⟩⟩,[(4608,.height 5),(9666,.vote 1 2),(38726,.vote 2 3),(25469,.vote 3 4),(20950,.vote 4 5),(59,.both 3 4),(522,.nested 4 5)],0x1000000051cc1bc6100000004951029f10000000414d63681000000037c06395100000003057311a100000003fe481ff1000000037fde107100000002f9fc61f1000000027b92527100000002741ab37100000001f5d066e100000000f10d13c100000000e9cd8401000000006da0268100000000480a85a100000000331088710000000022355ee100000000039fc7e1000000000000000,0x3fffdffffcf3fff9ffcfe93bfec7e897e100dfff7f39701fff7fce7b8f8803feff30008000,23⟩,
  ⟨⟨[0,0,1,0,7,5,1],⟨[0],[]⟩⟩,[(11156,.height 6),(26384,.vote 1 2),(13440,.vote 2 3),(4665,.vote 3 4),(11611,.vote 4 5),(16256,.vote 5 6),(3372,.wait 3 4 3),(5648,.nested 4 5),(7468,.nested 5 6)],0x10000000d277e9f810000000b639f79c10000000a2c36d0810000000909f42c8100000007c9d331c10000000844786801000000080603a301000000068710f80100000005ddc79101000000062e93290100000004f20f5401000000041f1840c1000000027907aa010000000488ae4841000000041f2a904100000002bf6e2001000000020f929801000000020f97f84100000000d30770010000000908596f8100000006e019108100000005bdd66c8100000004e73929c10000000450622b0100000002fb2d8901000000034bf921010000000278f90401000000020f85a8c100000000d2f8ca0100000002e29e550100000002791a9d01000000013c8b280100000000d307700100000000d30bbd01000000000000000,0xbd400001419480000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,0,7,5,2],⟨[0],[]⟩⟩,[(5597,.height 6),(6976,.vote 1 2),(37812,.vote 2 3),(20698,.vote 3 4),(11753,.vote 4 5),(8737,.vote 5 6),(1655,.both 3 4),(2649,.nested 4 5),(4123,.both 5 6)],0x10000000698b138e100000005fdc02b210000000551780b810000000460da741100000003f8e7cc4100000004132e5441000000039e107dd10000000335f3f4c100000002bc8059d100000002e2654751000000026225ae4100000001fc630bc100000001310c99a10000000264733d7100000001fc823f41000000014bacee9100000000fe44c47100000000fe2de1110000000065aedde100000003ce7e66d100000003550db62100000002622c54c1000000019f387d4100000001589c514100000001311914a100000000fe2de1110000000065aedde100000001311fbb210000000065bb58e10000000065a90961000000000000000,0x1180002a26a25228dd400250042018ec300100080200400000000400000000000000000000000,9⟩,
  ⟨⟨[0,0,1,0,7,5,3],⟨[0],[]⟩⟩,[(5194,.height 6),(6914,.vote 1 2),(39427,.vote 2 3),(20791,.vote 3 4),(11789,.vote 4 5),(8064,.vote 5 6),(1536,.both 3 4),(2458,.nested 4 5),(3826,.both 5 6)],0x1000000061f1b3801000000057f3ab36100000004ef717c010000000410253f0100000003afb072c100000003bbfd9b21000000035b6143c100000002eaad9f21000000028a1147c100000002ad3abec1000000023638e54100000001d7d20db1000000011b1b17c100000002384e1a3100000001d7d8d4110000000133c1f73100000000ebef4c5100000000ebe62491000000005e5e5d41000000031799a9c1000000023636fdc1000000013fc70161000000011b1dcd8100000000ebe62491000000005e5e5d41000000011b1be601000000005e611301000000005e59c001000000000000000,0x18f001a03b41a0a077664440d201880068048145800a0029002006000000030800000000000000000000000,9⟩,
  ⟨⟨[0,0,1,0,7,5,5],⟨[0],[]⟩⟩,[(6399,.height 6),(14744,.vote 1 2),(33588,.vote 2 3),(17172,.vote 3 4),(11279,.vote 4 5),(7245,.vote 5 6),(134,.wait 1 2 1),(1992,.both 3 4),(3187,.nested 4 5),(4261,.nested 5 6)],0x100000007adbea70100000006eded0f0100000006367e7981000000057f31cb0100000004c7a14e810000000492463681000000041805d3810000000395626e01000000031b220b010000000395bb558100000002de2d26810000000263ce3aa1000000016f15638100000002a0ef65810000000263bd46010000000197d191810000000131dadd610000000131df7141000000007a565c010000000358ad2d0100000002de47de8100000001e98d1381000000016f2a12810000000131f654a1000000007a68ab8100000001ac3ed4c1000000016f0ddc0100000000b78766c1000000007a58bb81000000007a5c6501000000000000000,0x3502000004800004a0400000000800000,6⟩,
  ⟨⟨[0,0,1,0,7,5,7],⟨[0],[]⟩⟩,[(4489,.height 6),(12776,.vote 1 2),(37102,.vote 2 3),(19422,.vote 3 4),(12301,.vote 4 5),(7151,.vote 5 6),(1328,.both 3 4),(2124,.nested 4 5),(3307,.both 5 6)],0x1000000053c797f2100000004b9402d21000000043606db210000000382ec0241000000032f943721000000033333438100000002d8c36881000000027e538d810000000223e3b28100000002502e886100000001e9586b610000000197d31a8100000000f4af8da100000001eb0039e10000000197b013510000000109dc5de100000000cbd30fd100000000cbe55f5100000000518af7e100000001e96857a100000000f4b783c100000000cbf7aed10000000051999de100000000f49b7e010000000051844801000000005192ee01000000000000000,0x6065403531180d4006010c00400001186328032010c1c6cc006600000000000000000000,10⟩,
  ⟨⟨[0,0,1,0,7,5,8],⟨[0],[]⟩⟩,[(1613,.height 5),(12173,.height 6),(17107,.vote 1 2),(50470,.vote 2 3),(3509,.vote 3 4),(3939,.wait 1 2 1),(3939,.nested 4 5),(7250,.slope 5 6)],0x1000000088b03c781000000067ac1b9410000000561082441000000060cb37841000000034f95cfc1000000037b0bd0f100000002ee2b5cf100000001739434e100000000e6b3c0e1000000040ad4026100000001738eb6a10000000059ceb900ffffffff40152401000000063faf3a41000000040f7205c100000004cab0386100000002c04b60a100000001a68b63010000000119b24201000000055d895a2100000004d0a8e621000000034d3ff8e100000002c05f84e100000004cac6316100000002c05db0210000000119c0e801000000029d2457010000000119bd3e81000000000000000,0xfd079c3a000180070000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,0,7,5,9],⟨[0],[]⟩⟩,[(3013,.height 5),(10348,.height 6),(23578,.vote 1 2),(45513,.vote 2 3),(4336,.vote 3 4),(3817,.wait 1 2 1),(3817,.nested 4 5),(5577,.slope 5 6)],0x10000000952bc89010000000752c875410000000641ba1d4100000006b9aecc41000000041f9d6d410000000509fb70c100000003a673b05100000002c014722100000001af061a2100000004ba47862100000002378074e100000001267c2f0100000000156dd701000000061b952a41000000040a124a4100000004a4bc632100000002aa83d0e100000001997f8b010000000110ffb20100000004aab7fae100000002aab5412100000004a4e8552100000002aaa86fe100000001111cfe0100000002886ac5010000000111035b81000000000000000,0x3e1e61d00070c407a391800000008000,8⟩,
  ⟨⟨[0,0,1,0,7,5,10],⟨[0],[]⟩⟩,[(776,.height 5),(11146,.height 6),(4952,.vote 1 2),(59460,.vote 2 3),(10870,.vote 3 4),(2502,.vote 4 5),(3406,.nested 4 5),(6888,.slope 5 6)],0x1000000081b717a01000000073abee4c100000005e5a78ec10000000465fe2681000000033b78e2c100000004909038c100000003b54b68c100000003131efda100000001f4d9c60100000002564de4c100000000e8d9fc40fffffffff53e1800ffffffff01990c0100000004c223430100000003ce81e0810000000354b4d8c10000000261137641000000016d77920100000000f3a50c01000000046aa04ec1000000038f5b7ec100000002cc73414100000000f3a50c0100000000f39db901000000000000000,0x3f70e03cc3a08710030000400000000000000,9⟩,
  ⟨⟨[0,0,1,0,7,5,11],⟨[0],[]⟩⟩,[(1469,.height 5),(10059,.height 6),(6563,.vote 1 2),(57436,.vote 2 3),(13145,.vote 3 4),(2092,.vote 4 5),(3294,.nested 4 5),(5942,.slope 5 6)],0x1000000087bc61f010000000756571a41000000060c85824100000004d4c121810000000378e2524100000005387db94100000003eeac21410000000394df3d01000000024b0da50100000002a949ca410000000147e8b3c1000000005c4bee00ffffffff70b850010000000499f80f0100000003ae60c7810000000338917a41000000024cfa32c100000001615d6d0100000000eb939e01000000036339e34100000002a6c198c100000000eb939e0100000000eb9af101000000000000000,0x3ec38a508e43a08600030000400000000000000,8⟩,
  ⟨⟨[0,0,1,0,7,5,13],⟨[0],[]⟩⟩,[(3404,.height 5),(8501,.height 6),(27950,.vote 1 2),(46425,.vote 2 3),(6068,.vote 3 4),(3402,.nested 4 5),(4249,.slope 5 6)],0x10000000999a038c100000008450565c100000006f06a92c10000000511f5d501000000044734ecc1000000079aa9564100000006460e834100000004f173b041000000039cd8dd4100000003a4f71c8100000002609349c1000000016d3cfa010000000079f725010000000446f12d0100000003cd46ef81000000032b0e9d8100000002604a0bc1000000016cf3bc0100000000f34d2801000000032af8a481000000026037bc4100000000f33e8201000000016cfeb88100000000f3547b01000000000000000,0x7c1e6760003d3203e9d3000000020000,9⟩,
  ⟨⟨[0,0,1,0,7,5,15],⟨[0],[]⟩⟩,[(2659,.height 5),(7940,.height 6),(26797,.vote 1 2),(47717,.vote 2 3),(7705,.vote 3 4),(3028,.nested 4 5),(4155,.slope 5 6)],0x10000000856cb918100000007278e2c8100000005f850c78100000004debbd1810000000399d5fd81000000068ff6cd010000000560b9680100000004317c030100000003023e9e01000000032d8f7c0100000001e8a9a8010000000110155201000000003779a901000000043ae5ae01000000036251580100000002f6072d01000000021d72d7010000000144de810100000000d8945601000000021d85268100000000d8a2fc0100000000d8945601000000000000000,0x780e4e8000f4c80f61c60000000020000,8⟩,
  ⟨⟨[0,0,1,0,7,5,23],⟨[0],[]⟩⟩,[(2044,.height 5),(2925,.height 6),(12497,.vote 1 2),(41621,.vote 2 3),(23728,.vote 3 4),(11090,.vote 4 5),(2375,.vote 5 6),(934,.wait 1 2 1),(1904,.both 3 4),(882,.successor 4)],0x100000005bfabfc81000000050dc4ce010000000496529a01000000041c520f0100000003a76e3201000000033efd1f810000000302053681000000028a985301000000024da06a0100000002bd87088100000002489e44010000000248a56281000000015ec2ec0100000001d39d0001000000019933d70100000000e9c7618100000000af5951010000000124522e010000000074e6c2010000000124647d810000000074f568010000000074f49601000000000000000,0x110903000000080401000010000008000000,7⟩,
  ⟨⟨[0,0,1,0,7,5,31],⟨[0],[]⟩⟩,[(448,.height 5),(10970,.height 6),(27292,.vote 1 2),(54393,.vote 2 3),(1636,.vote 4 5),(5261,.slope 5 6)],0x1000000088b73cb010000000744c7dd0100000005fe1bef0100000004b77001010000000370c413010000000744c7dd0100000005fe1bef0100000004b77001010000000370c413010000000370c41301000000022a182501000000022a18250100000000e36c37010000000330add301000000028d57dc01000000028d57dc0100000001ea01e50100000001ea01e5010000000146abee010000000146abee01000000000000000,0x7a10c6a1008006a3803b47000000000020000000,8⟩,
  ⟨⟨[0,0,1,0,7,5,37],⟨[0],[]⟩⟩,[(27152,.height 6),(29404,.vote 4 5),(4851,.wait 3 4 3),(21722,.nested 4 5),(8373,.successor 5),(8498,.slope 3 4)],0x100000013d6c832010000001309a30fd10000001074de2ce1000000140e59d5610000000f26a04ad10000000ef42ea6010000000dab186ec10000000ce5a281810000000b5aba50810000000e709205810000000b5abdfa010000000b069edae1000000052f15e3010000001075d40f410000000c1183c9e10000000be9264681000000091a7b64c1000000091a84fc1100000004328b02010000000797cbf4a10000000481f0698100000004a0c38f810000000315d7b5010000000315df6141000000000000000,0x1a800000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,0,7,5,39],⟨[0],[]⟩⟩,[(26571,.height 6),(30915,.vote 4 5),(4814,.wait 3 4 3),(21257,.nested 4 5),(8197,.successor 5),(8246,.slope 3 4)],0x1000000136b15852100000012a4d82291000000101eeba5c100000013a4e4cc810000000ed97854010000000ea2f7a2010000000d60d756a10000000c9f8fa9c10000000b1d0224c10000000e2220d8410000000b1d03f9810000000aca932fc10000000512ca3c0100000010ecaacca10000000bd9daaea10000000c78dae92100000008e89c5d6100000008e8a1eaa1000000041b5e64010000000473cb728100000003051eb3810000000305232481000000000000000,0x35000000000000,5⟩,
  ⟨⟨[0,0,1,0,7,5,45],⟨[0],[]⟩⟩,[(34969,.height 6),(35058,.vote 4 5),(19982,.nested 4 5),(9991,.successor 5)],0x10000001d4f8a5f410000001c79282b810000001890af90810000001bea385f810000001654fb5d010000001e25ec93010000001a84ea094100000019ae87d58100000015c60f3a81000000191f980981000000138a5b07010000000b2a815801000000085fe1020100000018315db581000000129c21eb81000000129c1f7a810000000df5188641000000085fe10201000000059540ac01000000085fd605810000000595395901000000000000000,0x900000,4⟩,
  ⟨⟨[0,0,1,0,7,5,47],⟨[0],[]⟩⟩,[(34412,.height 6),(36092,.vote 4 5),(19664,.nested 4 5),(9832,.successor 5)],0x10000001cd8039e010000001c050ad401000000182c81d0010000001b7864f80100000015f9ea60010000001daafc68010000001a18c652010000001945cd8801000000156d44840100000018b927ac01000000133aad14010000000afcf53001000000083db7e401000000182c81d0010000001250435001000000133aad14010000000dbc327c01000000083db7e401000000057e7a9801000000057e7a9801000000000000000,0x1200000,4⟩,
  ⟨⟨[0,0,1,0,7,5,55],⟨[0],[]⟩⟩,[(21370,.height 6),(10102,.vote 2 3),(47810,.vote 4 5),(6959,.wait 3 4 3),(10359,.nested 4 5),(3400,.slope 3 4)],0x100000010a5bde40100000010e3d0ed810000000e5865c2610000000de442eca10000000b643489f10000000b6361e4010000000a34b43be10000000a0fa8494100000008d4a150410000000968d11ac100000007e3b23c8100000009bf692a6100000004d97480010000000fb6f6a5d10000000bdb9577a10000000a6be1e7c100000007be637481000000090c1fa0d100000004c6cd1c01000000027618fe41000000000000000,0x1200000000000000000000000,5⟩,
  ⟨⟨[0,0,1,0,7,5,63],⟨[0],[]⟩⟩,[(26089,.height 6),(73911,.vote 4 5)],0x100000017534c580100000017534c58010000001468e2cd010000001468e2cd01000000117e79420100000017534c58010000001468e2cd010000001468e2cd01000000117e794201000000117e7942010000000e940fb7010000000ba9a62c0100000008bf3ca1010000000e940fb7010000000ba9a62c010000000ba9a62c0100000008bf3ca10100000008bf3ca10100000005d4d31601000000000000000,0x10000000000000,5⟩,
  ⟨⟨[0,0,1,0,7,7,1],⟨[0],[]⟩⟩,[(8429,.height 6),(37954,.vote 2 3),(19862,.vote 3 4),(9209,.vote 4 5),(12111,.vote 5 6),(2624,.both 3 4),(4199,.nested 4 5),(5612,.nested 5 6)],0x100000008ecfc91410000000957f3ab0100000008896b210100000006af5bf941000000064bca890100000005b0844441000000053ff4594100000004efac97410000000471bb61410000000471bb614100000003c70f96810000000325de710100000001e3834c010000000326073cc1000000019304dd210000000192f7218100000000a130a6010000000576710041000000056377e30100000003da010e4100000003c707f10100000002bb31c141000000023d911c41000000023d911c4100000001e37da4810000000192e4d20100000000a122000100000001e3a1f10100000000a139a48100000000a12ea801000000000000000,0xc16800000000000000000000,6⟩,
  ⟨⟨[0,0,1,0,7,7,2],⟨[0],[]⟩⟩,[(6154,.height 6),(1980,.vote 1 2),(40118,.vote 2 3),(20418,.vote 3 4),(12559,.vote 4 5),(9691,.vote 5 6),(1916,.both 3 4),(3065,.nested 4 5),(4098,.nested 5 6)],0x1000000067e5d8701000000070cfd2741000000063b94cf01000000046c3a4d810000000498c41e81000000044c7ea18100000003e0e9bcc100000003d537f681000000033ea84301000000030408f00100000002c20c2f01000000024c6487210000000161058901000000024c4bd86100000001261e5c4100000001262c17e10000000075a530010000000485f09f4100000003ef5adf0100000002c22f5e8100000001fea3368100000001a2e61b0100000001611c9f010000000126478f210000000075bb29010000000160fde3810000000075a64d010000000075b14981000000000000000,0x632f66002404c6401000c000001800000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,0,7,7,3],⟨[0],[]⟩⟩,[(5154,.height 6),(7295,.vote 1 2),(39476,.vote 2 3),(21012,.vote 3 4),(11774,.vote 4 5),(7686,.vote 5 6),(1604,.both 3 4),(2567,.nested 4 5),(3432,.nested 5 6)],0x10000000665fdbb8100000005b69d0c41000000053854b90100000003b44c650100000003d9935a8100000003cfe27e810000000382ddb2810000000304c08a8100000002b7bbbe810000000286a36281000000024f5a630100000001ecbb6aa10000000127a87a0100000001ecc0b0a100000000f66150c100000000f65395210000000062889c01000000034ba9ad01000000024f70ea81000000015edd9c810000000127c08f0100000000f665e4a100000000629742010000000127ab24810000000062920b010000000062870e81000000000000000,0x6380b4cdd990094805100e200401480100000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,0,7,7,5],⟨[0],[]⟩⟩,[(4500,.height 6),(14155,.vote 1 2),(37338,.vote 2 3),(19685,.vote 3 4),(11071,.vote 4 5),(6613,.vote 5 6),(1401,.both 3 4),(2241,.nested 4 5),(2996,.nested 5 6)],0x1000000056b461a2100000004e794ead10000000463e3bb810000000391ac2cb1000000035c815ce1000000033e8fb51100000002e5e5f411000000028d3c33110000000234927211000000025f6e2011000000020450202100000001ae4bc3c100000001022dc00100000001ae2f541100000000d717e82100000000d725a3c100000000560f4001000000020e678cb10000000204445ce1000000013238c011000000010222602100000000d725a3c100000000560f40010000000102169ce1000000005603e02100000000560edca1000000000000000,0x98014cdd98012c8019910008000221251006408c265480190000000000000000000,10⟩,
  ⟨⟨[0,0,1,0,7,7,7],⟨[0],[]⟩⟩,[(3794,.height 6),(8412,.vote 1 2),(38130,.vote 2 3),(21552,.vote 3 4),(13862,.vote 4 5),(10035,.vote 5 6),(889,.both 3 4),(1423,.nested 4 5),(1902,.nested 5 6)],0x100000004b278a12100000004440df7d100000003d5a34e8100000002fef657b100000002f8cdfbe1000000031b77961100000002c85abb1100000002753de0110000000222210511000000022221051100000001e8aaff2100000001972f0a81000000010f239f01000000015436909100000000cba3cd6100000000cb9611c1000000006c42d8010000000147c29be100000000a3e27721000000008887ee8100000000369def0100000000a3e8cee10000000036a6992100000000369b9ca1000000000000000,0x3d07e67def707add6307cbb41d9447c42c802c363f8d86d400666400066a74d000163f8e8ac000001c7f8744e000000000004f8c10000000000000000000,14⟩,
  ⟨⟨[0,0,1,0,7,7,8],⟨[0],[]⟩⟩,[(515,.height 4),(17179,.height 6),(69632,.vote 2 3),(3742,.nested 4 5),(8933,.slope 5 6)],0x100000008b0251a8100000008b0251a8100000006b5ea608100000004cb0aecc1000000039bef198100000004ed6ea2c100000003df1f6ac100000003df1f6ac100000002d0d032c100000002d0d032c100000001a9e626c100000000ac766400ffffffff2c06dd01000000051eb7368100000003c13248c100000002c3c2860100000001d7d7040100000005f6d969c100000004e88a31c100000004e88a31c100000003da3af9c100000003da3af9c100000002e6af90410000000129080a0100000001291e0301000000000000000,0x3ec1e61c0018060000000000000000,8⟩,
  ⟨⟨[0,0,1,0,7,7,9],⟨[0],[]⟩⟩,[(711,.height 4),(16290,.height 6),(70849,.vote 2 3),(672,.vote 3 4),(3313,.nested 4 5),(8165,.slope 5 6)],0x1000000088c59972100000008ca6e3ac100000006e4072fc100000004bf8b812100000003b8eece4100000005bd7d452100000003d7163a2100000004bf8b812100000002d924762100000002d924762100000001c646dc6100000000df722600ffffffff6c2bc30100000005080b614100000003a0348b6100000002b95fd50100000001d0ea8e01000000049a4b5f21000000039c599b21000000039c599b2100000002b61a1fe10000000115a238010000000115a5e181000000000000000,0x7d83cc3a00180600000000000000000,8⟩,
  ⟨⟨[0,0,1,0,7,7,10],⟨[0],[]⟩⟩,[(710,.height 5),(14820,.height 6),(69059,.vote 2 3),(3353,.vote 3 4),(604,.vote 4 5),(3743,.nested 4 5),(7711,.slope 5 6)],0x100000008a58c944100000008dc204241000000071fcf2441000000052cea584100000003af3d1dc1000000056421e761000000047334a86100000003a7d0c96100000002b6e38a61000000033acbd9e10000000199405f2100000000b04bd600ffffffff5f11450100000004db4632c1000000034b20262100000002622b9d010000000196c7be01000000047e3fce61000000038d528f6100000002b72af3a1000000010bad6401000000010bb86081000000000000000,0x3ec1e61d020e10c00040000000000000,8⟩,
  ⟨⟨[0,0,1,0,7,7,11],⟨[0],[]⟩⟩,[(860,.height 5),(14253,.height 6),(69913,.vote 2 3),(3546,.vote 3 4),(673,.vote 4 5),(3574,.nested 4 5),(7182,.slope 5 6)],0x1000000089722458100000008d76d418100000007270a568100000005365c6f8100000003c64480810000000626abd841000000047648ed41000000047648ed4100000002c5e60241000000034be1534100000001b50e98c100000000daab0100ffffffff9088d80100000004caad8a8100000003394c3ec1000000025ee8a70100000001949b1a01000000036884de41000000029bffb0c100000000ffa9380100000000ffa1e501000000000000000,0x3ec1e60e8107086001040000000000000,8⟩,
  ⟨⟨[0,0,1,0,7,7,13],⟨[0],[]⟩⟩,[(1511,.height 5),(8812,.height 6),(6915,.vote 1 2),(58424,.vote 2 3),(14086,.vote 3 4),(2177,.vote 4 5),(2949,.nested 4 5),(5125,.slope 5 6)],0x100000007e259152100000006bb012c210000000593a9432100000003ae75d6210000000344f97121000000058ee3088100000004a29b0ea1000000037b4325a10000000253eb3ca10000000229b8ee010000000141ab1b61000000006ec00d00ffffffff9bc74301000000034bc7b0c1000000020f603d61000000013c752f0100000000d2f8ca010000000315913621000000026ccd79e100000000d2f8ca0100000000d2edcd81000000000000000,0x3eeb2781d810d00600010000000000000000,8⟩,
  ⟨⟨[0,0,1,0,7,7,15],⟨[0],[]⟩⟩,[(2024,.height 5),(10403,.height 6),(70303,.vote 2 3),(8244,.vote 3 4),(1738,.vote 4 5),(2865,.nested 4 5),(4423,.slope 5 6)],0x100000008396ab1c10000000864f07aa100000007016669a10000000572568fc1000000043a5247a10000000649b19aa100000004e62789a100000004e62789a100000003829d78a100000003829d78a100000002339160610000000188f62501000000007763f701000000040191c6c100000002abdfb7610000000201447c0100000001562da801000000024af1436100000000ccf6b40100000000ccebb781000000000000000,0x1f70f63b020f418304301800300000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,0,7,7,23],⟨[0],[]⟩⟩,[(1075,.height 5),(3743,.height 6),(10552,.vote 1 2),(48257,.vote 2 3),(31574,.vote 3 4),(3798,.vote 4 5),(1001,.both 3 4)],0x100000004f1e171210000000465ee7cd100000003d9fb88810000000328f98ff100000002c2159fe10000000358b1485100000002eb7cbd51000000027e483251000000021113a751000000021113a75100000001a5f9faa100000001eaecdc610000000151333e0100000001eacae0e1000000010c324da1000000015126bf4100000000d62d1a010000000099bfddc1000000003d831201000000003d7cd2a1000000000000000,0x2f578b0806a28402844000030000000000000000000,9⟩,
  ⟨⟨[0,0,1,0,7,7,31],⟨[0],[]⟩⟩,[(10468,.height 6),(9611,.vote 1 2),(65262,.vote 2 3),(4732,.vote 3 4),(5059,.vote 4 5),(4867,.slope 5 6)],0x1000000088545c3010000000759c7d701000000062e49eb0100000004bf1ae50100000003d74e130100000006762fae010000000563369d010000000437b8b101000000030c3ac501000000030c3ac50100000001e0bcd90100000001e0bcd90100000000b53eed0100000003213abf0100000001e0bcd90100000001e0bcd90100000001407de60100000001167df201000000000000000,0xfbb4f71aa210006821000800030000000000000000,8⟩,
  ⟨⟨[0,0,1,0,7,7,39],⟨[0],[]⟩⟩,[(14590,.height 6),(26635,.vote 2 3),(8736,.vote 3 4),(26694,.vote 4 5),(6968,.wait 3 4 3),(11672,.nested 4 5),(4704,.successor 5)],0x10000000d07bc32010000001032c2bc810000000ddc23b201000000099f7d4c010000000b1664638100000007eb60ca0100000007114f980100000007114f980100000006373e660100000006373e660100000006373e660100000006041c850100000002cef99e01000000092693ad8100000004e4450e0100000004e43db3810000000235ae7401000000051c614a0100000001b422640100000001b41c8201000000000000000,0x35000000000,5⟩,
  ⟨⟨[0,0,1,0,7,7,47],⟨[0],[]⟩⟩,[(17229,.height 6),(68003,.vote 2 3),(9845,.nested 4 5),(4923,.successor 5)],0x10000000e075960410000000e075960410000000c1a6c69410000000c1a6c69410000000b00c34f010000000e1ec885810000000c31db8e810000000c31db8e810000000a44ee97810000000a44ee9781000000092b457d41000000058061a78100000004204a2801000000092b34664100000006e067c1e100000004203b820100000002c027ac0100000002c02b5581000000000000000,0x223000000000000,6⟩,
  ⟨⟨[0,0,1,0,7,7,55],⟨[0],[]⟩⟩,[(11422,.height 6),(30023,.vote 2 3),(11906,.vote 3 4),(41193,.vote 4 5),(5455,.wait 3 4 3)],0x10000000b2a3605810000000bd4eb48a10000000a7f7e6881000000087f5c454100000007d4a4a8410000000729f1bf01000000067f3a2201000000067f3a220100000005d482850100000005d48285010000000529cae80100000006ae56f36100000003d45bae010000000547123441000000029c38740100000004dbbc38d1000000028d92740100000001556a8641000000000000000,0x2400000000000000000,5⟩,
  ⟨⟨[0,0,1,0,7,7,63],⟨[0],[]⟩⟩,[(16028,.height 6),(78845,.vote 2 3),(5127,.vote 4 5)],0x10000000e5484a0010000000e5484a0010000000c89f40c010000000b9b6a5f8100000009d0d9cb810000000d65faf3810000000b9b6a5f810000000b9b6a5f8100000009d0d9cb8100000009d0d9cb810000000806493781000000072a425001000000055fb1bc01000000072a425001000000055fb1bc01000000055fb1bc010000000395212801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,7,8],⟨[0],[]⟩⟩,[(14363,.height 4),(14528,.height 5),(70616,.vote 2 3),(329,.nested 2 3),(165,.successor 3)],0x100000011c5cd736100000011cbaf7e410000000e8a0893810000000de97566010000000ab39773010000000eb50844410000000d0c6069e10000000d124274c10000000acefa8ec10000000ab3865c010000000806a4c50100000004d0d7e9010000000335db82010000000831c914c10000000689213a61000000068f03454100000004e8516e8100000004d0c943010000000335db8201000000000000000,0x3d200000,7⟩,
  ⟨⟨[0,0,1,0,7,9],⟨[0],[]⟩⟩,[(12755,.height 4),(14457,.height 5),(71937,.vote 2 3),(851,.slope 4 5)],0x100000010b9fa860100000010b9fa86010000000daf6fe2010000000cf0cfd58100000009fa8f49010000000ebaf8a7010000000bb06e03010000000cdc85be0100000009d1fb1a0100000009d1fb1a01000000075d7c5381000000048fcff601000000030a8aa4010000000615154801000000048fcff601000000048fcff601000000030a8aa401000000000000000,0x3d200000,7⟩,
  ⟨⟨[0,0,1,0,7,10],⟨[0],[]⟩⟩,[(8001,.height 4),(18903,.height 5),(67645,.vote 2 3),(5451,.slope 4 5)],0x10000001089834c010000001089834c010000000d87c884010000000bfce0530100000008fb258b010000000bfce053010000000a7c02ef0100000008fb258b01000000077a48270100000008fb258b0100000005f96ac3010000000482982c010000000301bac80100000006037590010000000482982c010000000301bac801000000000000000,0xe0000,6⟩,
  ⟨⟨[0,0,1,0,7,11],⟨[0],[]⟩⟩,[(7689,.height 4),(18680,.height 5),(68136,.vote 2 3),(5496,.slope 4 5)],0x1000000103548cc01000000103548cc010000000d42dc79010000000ba9ef6a0100000008b78317010000000d23293d010000000a30bcea010000000a30bcea01000000073e50970100000008b783170100000005c516c401000000046b97800100000002f2650001000000046bad790100000002f273a601000000000000000,0xe0000,6⟩,
  ⟨⟨[0,0,1,0,7,13],⟨[0],[]⟩⟩,[(3966,.height 4),(20042,.height 5),(67954,.vote 2 3),(8038,.slope 4 5)],0x10000000cf2d6a2010000000e4a468e010000000b9b66b601000000079516f201000000063da706010000000a43f6ca01000000079516f20100000008ec86de01000000063da7060100000004e6371a01000000038ec72e0100000004064fc40100000002aedfd80100000004064fc40100000002aedfd801000000000000000,0x30000000,5⟩,
  ⟨⟨[0,0,1,0,7,15],⟨[0],[]⟩⟩,[(103,.height 4),(24793,.height 5),(10879,.wait 1 2 1),(44458,.nested 2 3),(19767,.successor 3)],0x100000010021fa2810000000fa92a6f810000000aa49c000100000003501e694100000000a15c98010000001918a617210000001220b45411000000114cef5f810000000bbb807c01000000046702e541000000012b60a0010000000095a1aa01000000011f970c010000000005e4ca01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,0,7,23],⟨[0],[]⟩⟩,[(8266,.height 5),(7880,.vote 1 2),(51201,.vote 2 3),(28706,.vote 3 4),(3948,.wait 3 4 3)],0x100000007ae17d50100000006b701848100000005bfeb3401000000044d488d0100000003d1be930100000003d1b9da0100000003562fe00100000002daa5e601000000025f1bec01000000025f1bec0100000001e391f201000000038419d34100000001d8fbfc0100000000f718ad01000000000000000,0x60080000,6⟩,
  ⟨⟨[0,0,1,0,7,31],⟨[0],[]⟩⟩,[(25045,.height 5),(10894,.wait 1 2 1),(44504,.nested 2 3),(19557,.successor 3)],0x100000010041d9b010000000fad8eb4010000000aaad8ae010000000354dcde8100000000a83a680100000019f363a94100000012e51f0ca10000001210c950010000000c73ddc001000000051de1f08100000001d709f00100000000a29edc01000000013a06a001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,0,8],⟨[0],[]⟩⟩,[(28806,.height 4),(9522,.wait 1 2 1),(45113,.nested 2 3),(16559,.successor 3)],0x100000010ab72f38100000011394224410000000bf51bcc8100000003cf306481000000016ccf1d010000001da4da756100000015df8b2ce1000000168ec474410000000ff3701b810000000654ec9be100000002bcc76a010000001588b89a010000000f21cd06810000000fb6d1eb410000000a79e147810000000253f5df81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,9],⟨[0],[]⟩⟩,[(28117,.height 4),(9305,.wait 1 2 1),(45226,.nested 2 3),(17352,.successor 3)],0x10000001078d70181000000112c51c3810000000bde2d700100000003962d5ac10000000141e4c9010000001cb50d0d510000001516aecbf100000015d983b2810000000f5e55f10100000005d9f249310000000267fa6e010000000f1b2314810000000a8e611501000000024660ffc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,0,10],⟨[0],[]⟩⟩,[(26934,.height 4),(11654,.wait 1 2 1),(44059,.nested 2 3),(17354,.successor 3)],0x100000010a0b081810000000fc1977cc10000000ae0ca7e810000000405b0c281000000011f3082010000001c1ac1bc0100000014c1b9178100000013e92d51c10000000dfcd78e81000000060fa7ce8100000002242c08010000000e8ebf3dc100000009b47f7e81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,0,11],⟨[0],[]⟩⟩,[(26658,.height 4),(11467,.wait 1 2 1),(44154,.nested 2 3),(17721,.successor 3)],0x10000001087b19c810000000fc8ddab810000000adf6e980100000003e721e641000000010c9071010000001ba95c89a1000000145fd4168100000013a77018810000000dc4c06d0100000005ccc3304100000001ff61160100000009c5fe4101000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,0,13],⟨[0],[]⟩⟩,[(25725,.height 4),(9030,.wait 1 2 1),(45380,.nested 2 3),(19865,.successor 3)],0x10000000fdf2b4f0100000010c36431010000000b68d17e0100000002f4db168100000000b3ac1801000000193bd1fe810000001225040c41000000129c5187010000000ca018fe010000000465995521000000014f4fd80100000002352ad281000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,0,15],⟨[0],[]⟩⟩,[(25909,.height 4),(10492,.wait 1 2 1),(44651,.nested 2 3),(18949,.successor 3)],0x1000000102d5562810000001016bc5cc10000000b0025d681000000036f7cad0100000000d2f8ca010000001a466fc24100000012fb02da61000000124e817bc10000000c76b6828100000004e60d5901000000018e412001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0],⟨[],[0]⟩⟩,[(17735,.height 5),(6696,.vote 2 3),(24109,.vote 3 4),(25296,.vote 4 5),(5521,.both 2 3),(8834,.nested 3 4),(11808,.nested 4 5)],0x10000000dc165d2310000000c61f661d10000000959e22e5100000007f2c6bca1000000069fa45a8100000003f9613801000000069fc16991000000034fe298c1000000034fd971010000000153254a01000000081aaad8f100000007bef3ded100000004b6dfab5100000003f956dea1000000034fc72181000000015316a40100000003f97570e100000001532996a100000001532243a1000000000000000,0x3000,5⟩,
  ⟨⟨[0,0,1,1,0,1],⟨[0],[]⟩⟩,[(13016,.height 5),(2800,.vote 1 2),(14778,.vote 2 3),(29441,.vote 3 4),(13799,.vote 4 5),(3384,.both 1 2),(5415,.nested 2 3),(7239,.nested 3 4),(10128,.both 4 5)],0x10000000b06adc26100000009385ee701000000081edde48100000006e6f857e100000004df479081000000067f0bd9e1000000040f635661000000040f559ac1000000026f99f40100000007600c4da1000000068f5f524100000004c10f4ea1000000040f822c2100000003a77563410000000207b753a1000000040f6a55010000000207b245e10000000207a48a4100000000cfd91a01000000075f5ccd6100000004df797c81000000040f807ce1000000026fbc4281000000040f7ca4810000000207c495610000000207b6d9c100000000cfe7c0010000000487b1ad61000000026fc23c810000000207bd1ce100000000cfecc281000000026faf2a0100000000cfe8b78100000000cfddbb01000000000000000,0x1ed0793800000,8⟩,
  ⟨⟨[0,0,1,1,0,2],⟨[0],[]⟩⟩,[(10874,.height 5),(8530,.vote 1 2),(17480,.vote 2 3),(33269,.vote 3 4),(14853,.vote 4 5),(2658,.nested 2 3),(4784,.nested 3 4),(7552,.both 4 5)],0x10000000a8f0ed3c1000000095232978100000007ec1f470100000004e390960100000004d3ece0010000000532e16a410000000405f2acc100000002a93e8e010000000279d7e8010000000600a4a78100000005a199998100000004b736fe0100000003de2b5fc1000000028ecba8010000000202eaf20100000003084c37810000000202f419c1000000012d02a20100000000ddd90c01000000056be1e1810000000474bb1701000000023a61bc0100000001db540ec100000000be25d00100000002d25d8981000000023a49a70100000000be161c0100000000be1d6f01000000000000000,0x3da701ea7747000000000,8⟩,
  ⟨⟨[0,0,1,1,0,3],⟨[0],[]⟩⟩,[(10268,.height 5),(8468,.vote 1 2),(17517,.vote 2 3),(34153,.vote 3 4),(15435,.vote 4 5),(2510,.nested 2 3),(4518,.nested 3 4),(7131,.both 4 5)],0x10000000a0a246e6100000008af359821000000077b13c221000000049dcae2b1000000048f04f86100000004e8b3fde100000003cc8668c10000000283413bd100000002567da7a100000006057bf85100000005516be3f100000004817a1ba100000003a7194991000000026a5f41c100000001e6469b1100000002dd11bc7100000001e6469b11000000011c3f0df100000000d17dcfe100000004351c82a1000000021a8b88c100000001c0cbe11100000000b38207e1000000021a966b0100000000b387790100000000b3877901000000000000000,0xf69c03d4eece000000000,8⟩,
  ⟨⟨[0,0,1,1,0,5],⟨[0],[]⟩⟩,[(10194,.height 5),(11057,.vote 1 2),(17830,.vote 2 3),(32243,.vote 3 4),(12488,.vote 4 5),(2962,.both 1 2),(2102,.nested 2 3),(4226,.nested 3 4),(6898,.both 4 5)],0x100000009a8307f8100000007b6d056c100000006d06f8fc100000006874f9dd100000004aea05d4100000003fa678561000000028e8a486100000003e6d5964100000002691f87c1000000056c719501000000050b8b56e100000003751ee4c100000002e9b1d461000000036850b84100000001f37fc251000000028e9498610000000122b870e100000001f3713d2100000000d99c0d41000000038dad6f710000000221cc358100000001c6cf752100000000b5e76d4100000001c6eade5100000000b5fd5b0100000000b5f1bd41000000000000000,0xe69807003903a4c0002000,7⟩,
  ⟨⟨[0,0,1,1,0,7],⟨[0],[]⟩⟩,[(8530,.height 5),(10568,.vote 1 2),(21409,.vote 2 3),(36378,.vote 3 4),(15222,.vote 4 5),(2549,.nested 3 4),(5343,.both 4 5)],0x100000008cf8eb52100000007be0b773100000006ac88394100000004ac828971000000048981bd610000000312406ba100000002897c0d9100000002897c0d91000000025002a92100000005079858310000000451414471000000039aea30b100000002e4931cf1000000026ec9d18100000001e3f06fd100000001d323b931000000011cc72731000000011cc7273100000000ccd52a610000000223023e4100000000b658546100000000b6519581000000000000000,0xeaa003a9aa0808000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,0,9],⟨[0],[]⟩⟩,[(12259,.height 5),(15,.vote 1 2),(25943,.vote 2 3),(33842,.vote 3 4),(8639,.vote 4 5),(757,.successor 0),(4235,.both 1 2),(6776,.nested 2 3),(3298,.successor 3),(4235,.both 4 5)],0x10000000aae1e470100000008c5ae8e41000000082df63941000000079d3556c1000000054cdfb78100000007f3fa5b91000000055aefe661000000055aefe66100000003449c21a1000000058f1a9fc1000000056f46c2a10000000386d709e100000003713099d10000000375d83a1100000001943de1f100000004bd6a6af100000002ad77f33100000002ad77f33100000001203c2be1000000049345d7f1000000028a5978b1000000028a5978b1000000010423c9e1000000028afe4431000000010423c9e1000000010423c9e1000000000000000,0xdaecd620000,7⟩,
  ⟨⟨[0,0,1,1,0,11],⟨[0],[]⟩⟩,[(4790,.height 4),(6706,.height 5),(8119,.vote 1 2),(28867,.vote 2 3),(36157,.vote 3 4),(9612,.vote 4 5),(3832,.nested 2 3),(1916,.successor 3)],0x10000000b43b9a48100000009875d8a010000000890b0200100000005e3791601000000055a6e1401000000073a149b01000000055a6e140100000003bf4d0e010000000336420c0100000005aca7e20100000005e3791601000000042cef760100000003bf4d0e0100000002242c0801000000019b210601000000044858100100000002ad370a01000000019b210601000000011216040100000002ad370a0100000001121604010000000112160401000000000000000,0x1b3b54a4180000,7⟩,
  ⟨⟨[0,0,1,1,0,13],⟨[0],[]⟩⟩,[(3979,.height 4),(6355,.height 5),(11151,.vote 1 2),(18712,.vote 2 3),(36634,.vote 3 4),(12883,.vote 4 5),(1331,.successor 0),(3707,.both 1 2),(3812,.nested 2 3),(1436,.successor 3)],0x100000009505781a100000007890033f100000006a54e25e100000006ebbc69d100000004ddf9ba010000000643f5e501000000043b6e5bd100000004f8e6ff5100000003169d7601000000048d4e4fd1000000041b6b7aa100000002c5eb3df100000002541040e1000000031ad500d1000000017069f701000000043ba28ca100000001f254b8e1000000027c77c051000000011977aa0100000002393bd65100000000e3ae220100000000e3b4efe1000000000000000,0x834c0812400800,6⟩,
  ⟨⟨[0,0,1,1,0,15],⟨[0],[]⟩⟩,[(4786,.height 4),(4786,.height 5),(6180,.vote 1 2),(26976,.vote 2 3),(42856,.vote 3 4),(14416,.vote 4 5)],0x1000000099812e201000000088edb6001000000077cfff40100000005e236d2010000000559491c01000000048be48b0100000003be7ffa0100000003be7ffa01000000033592440100000004476db00100000003be7ffa01000000033592440100000002aca48e010000000223b6d801000000019ac9220100000002aca48e01000000019ac92201000000019ac922010000000111db6c010000000111db6c01000000000000000,0x160d369808000000,6⟩,
  ⟨⟨[0,0,1,1,0,16],⟨[0],[]⟩⟩,[(21094,.height 5),(6840,.gap 1 3),(27129,.nested 2 3),(32861,.nested 3 4),(12076,.successor 4)],0x10000000fd7f61c610000000f13223b810000000bf8d3f2810000000513cb7f6100000002bc0ca5810000000bda3e5b8100000008b9c95d8100000002acc1da010000000113b02c010000001940c9f64100000014699f664100000013c3f398610000000fb07ab06100000007b31f8b4100000004815e25610000000f8e1266810000000b9c720b81000000046e40a7010000000204039c01000000126d3ac7610000000e981205610000000dd33e24810000000ac1c70a8100000003e595c6610000000196ae1b810000000aa331738100000007946ad3810000000187635001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,17],⟨[0],[]⟩⟩,[(20880,.height 5),(6787,.gap 1 3),(27065,.nested 2 3),(32921,.nested 3 4),(12347,.successor 4)],0x10000000fd6cd7ae10000000f1a2bfd810000000bfbd4fd81000000050f6e8de100000002b8d102810000000bc135aa8100000008a6fd5a81000000029b8159010000000105a3fb0100000018ff71724100000014338ca041000000138fe52de10000000f862dd4e100000007956d0141000000046c6927e10000000f443a97810000000b605d2f810000000447c5940100000001e8431e010000000ea56371e10000000ad32c2a8100000003ef86f0e100000001a1aa9b810000000a988cd781000000078fd6f38100000001845af201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,18],⟨[0],[]⟩⟩,[(20077,.height 5),(8468,.gap 1 3),(25872,.nested 2 3),(32682,.nested 3 4),(12901,.successor 4)],0x10000000fcbc6e8c10000000e11dedb810000000b23ecc60100000005272395c10000000263d46b010000000c03b6d0010000000829b0f00100000002d3b9700100000000de3e880100000018286f5501000000138361238100000011cfa23c410000000e1cd986c1000000075510908100000003d313ebc10000000f062160010000000a6fbcd801000000044c76c001000000019a9d30010000000d09487b810000000a23ce5e010000000174a5f301000000073a827801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,19],⟨[0],[]⟩⟩,[(19991,.height 5),(8415,.gap 1 3),(25910,.nested 2 3),(32690,.nested 3 4),(12994,.successor 4)],0x10000000fc5918dc10000000e13a89f010000000b24360401000000051fdf3bc10000000260064c010000000bfb12e60100000008272c680100000002cb74bd0100000000d910d901000000180607f581000000136615238100000011baef29c10000000e0bbda4c10000000740e4fd8100000003c81018c10000000ee92d44010000000a5df88101000000043a11470100000001905f1e010000000a296297010000000176142901000000073d3a4501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,21],⟨[0],[]⟩⟩,[(25036,.height 5),(7749,.gap 1 3),(8115,.nested 2 3),(41930,.nested 3 4),(17170,.successor 4)],0x1000000124343fb2100000012904b86410000000dc49bce010000000cb28d1d01000000092bf4a901000000060851c3a1000000034510548100000002bc08fc0100000000f0d746010000001ce73c1a010000001664b230c100000016be42a84100000011196c1e010000001005b0f5810000000baf83a301000000087772554100000004e7930081000000045cdf308100000001c2189c010000000ba21fe701000000082b526b0100000001bb66be01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,23],⟨[0],[]⟩⟩,[(18716,.height 5),(7580,.gap 1 3),(25978,.nested 2 3),(33084,.nested 3 4),(14642,.successor 4)],0x10000000fa94068810000000e765230810000000b61fb010100000004e79a538100000002521014010000000b4925950100000007d60199010000000245a55e0100000000843c8a010000001637a1ef8100000011ddb5240100000010416f26010000000cc05fee8100000006429eff0100000003511480810000000cec580901000000089fc3fd01000000030f67c20100000000e91dbc0100000001be25de01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,25],⟨[0],[]⟩⟩,[(20232,.height 5),(6699,.gap 1 3),(26215,.nested 2 3),(33397,.nested 3 4),(13457,.successor 4)],0x1000000101ef17f610000000f715539010000000c39c5ec8100000005427c9f6100000002dca2ee810000000b45a45d8100000008364b4181000000026292270100000000d28aed010000001853703e4100000013a2bd17c10000001300066e010000000f0efc388100000007535265c1000000043ee368810000000e19c457810000000a5a61508100000003c3bc4f010000000183ab2a010000000a51aec08100000007530afc81000000017f51e201000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,0,27],⟨[0],[]⟩⟩,[(20215,.height 5),(8103,.gap 1 3),(25086,.nested 2 3),(33262,.nested 3 4),(13334,.successor 4)],0x1000000104bd9c6410000000ecae83e010000000bb869780100000005897c964100000002c5b492010000000b97bd360100000007e800880100000002b55e710100000000d54a0d0100000018a1affb4100000013eab52a410000001269c3a2010000000e9a9cf60100000007af082e41000000042e9844010000000e79f0b4010000000a15c22d01000000041e4223010000000189bbe60100000007024a6101000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,29],⟨[0],[]⟩⟩,[(18718,.height 5),(7890,.gap 1 3),(25699,.nested 2 3),(33069,.nested 3 4),(14625,.successor 4)],0x10000000fb75880610000000e55ce37010000000b48e0008100000004fac2ce61000000024fc27a810000000b5936218100000007c2981d810000000257ed8b010000000084c7b301000000164acc8d4100000011eedf0fc100000010687080010000000cee3f18810000000657c2fbc1000000031a9b30810000000cb3118f41000000088d70d381000000035917488100000000ea340e0100000001c3782c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,0,31],⟨[0],[]⟩⟩,[(19056,.height 5),(7679,.gap 1 3),(24655,.nested 2 3),(33696,.nested 3 4),(14913,.successor 4)],0x1000000104ff960a10000000f199b56410000000be8c70f81000000057ec77f8100000002c5bbe5010000000af7a68b8100000007793cd181000000024d2ba301000000008627430100000016e535aa610000001269f5fca100000010d1f522610000000d326821a100000006bb52a78100000003938e53010000000c9bb3cf2100000008470f3f81000000031afe110100000000ed107a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,1,0],⟨[],[0]⟩⟩,[(27606,.height 6),(4752,.vote 3 4),(722,.vote 4 5),(11543,.vote 5 6),(7577,.both 2 3),(12123,.nested 3 4),(16206,.nested 4 5),(19472,.nested 5 6)],0x1000000167e29ff010000001401f407d1000000107b6acb210000000e8daa98310000000dc1c10e7100000009362d3cc10000000da2b275a1000000091721b7e10000000917264bc100000005744b2c010000000d85f588d100000008fa634b31000000082e79c171000000048b9d21c1000000082e6749a1000000048b8dbde1000000048b9251c100000001d16e64010000000f38706f010000000da4f1a9d10000000a1e686d2100000009195f6c31000000084d75e27100000004aa9942c1000000082e6749a1000000048b8dbde1000000048b9251c100000001d16e640100000008fa614e21000000055785eda1000000048b9b798100000001d175b701000000048b8c15b100000001d169672100000001d16d10a1000000000000000,0x2,3⟩,
  ⟨⟨[0,0,1,1,1,0],⟨[0],[]⟩⟩,[(14714,.height 5),(16883,.vote 2 3),(21072,.vote 3 4),(17814,.vote 4 5),(4039,.both 1 2),(6462,.nested 2 3),(8638,.nested 3 4),(10379,.nested 4 5)],0x10000000c98f808f10000000ab7de0d7100000009b0b6bde1000000083ca2c9b100000005d06b280100000007448ce56100000004d855539100000004d85e7b5100000002e831ea8100000007449263a100000004d859e771000000045c586b91000000026c2998c1000000045c557ca1000000026c2726f1000000026c304eb100000000f80cfa0100000008f3bbfed1000000083cbda3f1000000065ba3a87100000005d082d5e100000004d8755eb100000002e8443a01000000045c65f761000000026c34e291000000026c3e0a5100000000f817f68100000004d869c53100000002e83af261000000026c39767100000000f8144d01000000026c3704b100000000f812586100000000f819ab61000000000000000,0x1d4324000,6⟩,
  ⟨⟨[0,0,1,1,1,1],⟨[],[0]⟩⟩,[(23114,.height 6),(13734,.vote 3 4),(10226,.vote 4 5),(6558,.vote 5 6),(6344,.both 2 3),(10151,.nested 3 4),(13569,.nested 4 5),(16304,.nested 5 6)],0x1000000149c43bc4100000013b47b9a410000000fd792b1210000000f2364d7a10000000cf06334210000000922281d810000000b6abbe0c1000000079c808a61000000079c72cec10000000491123a010000000b6ab0e441000000079c7762a100000006d99119c100000003ce3239e100000006d9a253c100000003ce4094e100000003ce32d9410000000185abdc010000000cf0895ce10000000922499281000000079c89b221000000049124898100000006d9b84cc100000003ce52e46100000003ce4528c10000000185ba8201000000079c7c95e100000004911a0c8100000003ce376d210000000185af858100000003ce45c8210000000185bb01810000000185b00501000000000000000,0x1c,3⟩,
  ⟨⟨[0,0,1,1,1,2],⟨[],[0]⟩⟩,[(16646,.height 6),(6856,.vote 2 3),(19995,.vote 3 4),(21424,.vote 4 5),(9082,.vote 5 6),(844,.both 2 3),(4802,.nested 3 4),(8018,.nested 4 5),(12332,.both 5 6)],0x10000000fd1c05f410000000e8ce276c10000000d11c8f6410000000bab2821010000000795950641000000070049d48100000007e05005e100000005d5941441000000041574c8410000000380243281000000082802668100000005d597ab0100000003e3b24e4100000002eacaa02100000004a7d9e58100000002eacb3f8100000001c00cb541000000012ab6bb8100000007d192aa8100000007004d3301000000038025a20100000002eacb3f81000000012ab6bb810000000380290081000000012ab82b01000000012ab8aa81000000000000000,0x24b40000,5⟩,
  ⟨⟨[0,0,1,1,1,3],⟨[],[0]⟩⟩,[(16571,.height 6),(6668,.vote 2 3),(20373,.vote 3 4),(22362,.vote 4 5),(8146,.vote 5 6),(841,.both 2 3),(4781,.nested 3 4),(7982,.nested 4 5),(12277,.both 5 6)],0x10000000fb256c4a10000000e6eb365110000000ccef52a510000000b9d9bd901000000078ce5dd3100000006f826a3a100000007d73f2d7100000005cecff0210000000410cadd71000000037c124a61000000081a076d0100000005cec2c5d100000003df2b565100000002e75af0e1000000049dfd9c0100000002e765425100000001be0878b10000000129568c2100000006f841a881000000037c22ff4100000002e77791d10000000129653221000000037c1212210000000129589b01000000012960dc21000000000000000,0x192924000,5⟩,
  ⟨⟨[0,0,1,1,1,5],⟨[],[0]⟩⟩,[(15294,.height 6),(10860,.vote 2 3),(18090,.vote 3 4),(21123,.vote 4 5),(7656,.vote 5 6),(4562,.both 2 3),(4041,.nested 3 4),(7150,.nested 4 5),(11222,.both 5 6)],0x10000000e19db78c10000000e3a84f6010000000a9b8a8b8100000009d9bb5d41000000094db244d100000006912ba9c1000000060516660100000003d4a9e5210000000579068fa1000000034898274100000007a95255210000000460bb742100000004ece8080100000002bc78fd7100000003d4b112a100000001a44844a100000002bc87c441000000011832b7c1000000057900c1b1000000034893828100000002bc87c441000000011832b7c100000002bc81f65100000001182e1301000000011839e541000000000000000,0x4802100,5⟩,
  ⟨⟨[0,0,1,1,1,7],⟨[],[0]⟩⟩,[(11457,.height 6),(6252,.vote 2 3),(30294,.vote 3 4),(27799,.vote 4 5),(13607,.vote 5 6),(3465,.nested 4 5),(7127,.wait 5 6 5)],0x10000000be9ebf1210000000b361dcaa100000009d1fd64e100000008b61cc1c1000000064a999a0100000005ceb7bc01000000041d0941d10000000363349441000000036334944100000002e752b64100000005ced67e4100000003df3cb6c10000000339fd3f41000000026b803961000000026b6956010000000173a59a010000000173a59a0100000000f7c3bc0100000002e76c880100000000f7cb3e4100000000f7d60b81000000000000000,0x249241000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,1,9],⟨[],[0]⟩⟩,[(9103,.height 5),(27253,.height 6),(20994,.vote 3 4),(7521,.both 2 3),(4894,.gap 2 4),(15949,.nested 3 4),(10421,.successor 4),(3865,.slope 5 6)],0x100000018dc100401000000172fe4b42100000010f1cc8d510000000ff0e162e10000000fb45892d100000008f0fb01010000001335ae7c510000000bf6a0f0310000000bf69b71f1000000062a91c5010000000ff0dd9af10000000a24de002100000009a942a4710000000458e8c9010000000d0b0eaa21000000073f04d461000000073f00408100000002e5fa4a010000000d0b24a321000000073f1723e1000000073f12900100000002e608f001000000073f135bf100000002e609932100000002e605e9a1000000000000000,0x10400,4⟩,
  ⟨⟨[0,0,1,1,1,11],⟨[],[0]⟩⟩,[(5937,.height 5),(26104,.height 6),(6632,.vote 2 3),(37892,.vote 3 4),(10681,.nested 3 4),(5340,.successor 4),(7413,.slope 5 6)],0x100000016d03ed8210000001420b85fe100000013190e34a1000000106987bc610000000ac712058100000007cb29b8010000000f7f81c3410000000ac7303be100000007cb385e0100000004cf4c67010000000dcb4743610000000a71b9e08100000005f7d444810000000479de49010000000ab04402410000000775e4cce10000000479ecef0100000002fbf34a010000000775d27d6100000002fbe4a40100000002fbf6f381000000000000000,0xa6042000,5⟩,
  ⟨⟨[0,0,1,1,1,13],⟨[],[0]⟩⟩,[(6931,.height 5),(21395,.height 6),(12591,.vote 2 3),(30176,.vote 3 4),(11251,.both 2 3),(8339,.nested 3 4),(4170,.successor 4),(5147,.slope 5 6)],0x1000000131b63a3e1000000118c5c2b010000000c973e7f010000000b79555eb10000000e38ccc45100000007ec3531010000000ed90d120100000007ec2220610000000a9f416d9100000005390ab7010000000c261f95a100000006bfde736100000008ffc20d51000000040cb864010000000972d7cfa1000000040ca5536100000006bfc4a09100000002b31bd40100000006bfc4a09100000002b31bd40100000002b31b12e1000000000000000,0x88400200,5⟩,
  ⟨⟨[0,0,1,1,1,15],⟨[],[0]⟩⟩,[(17728,.height 6),(14233,.vote 2 3),(67474,.vote 3 4),(566,.wait 5 6 5)],0x10000000fa02332010000000e0c78e7410000000c0cb69b810000000a1307b4c100000008164f1b8100000006199682410000000a1307b4c100000006199682410000000619968241000000041cdde9010000000d6d0fb20100000009970b360100000007ac08f80100000005c106ba0100000009970b360100000005c106ba0100000005c106ba0100000003d6047c0100000000236cb681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,1,17],⟨[],[0]⟩⟩,[(19578,.height 2),(3011,.height 3),(34036,.height 6),(13254,.nested 3 5),(15663,.nested 4 5),(14458,.successor 5)],0x100000025c2765581000000230208654100000019c8d589a10000001811635e6100000018115a36a10000000e96346bc1000000181155a2c10000000e962eed810000000e9623f10100000006905604010000001ea1f5cf2100000013b149754100000013b13e78c10000000af0b581a100000013b138fa810000000af0b0edc10000000af0a7c6010000000460431c0100000013b14975410000000af0bea9610000000af0b581a100000004604e18810000000af0b0edc100000004604a6f010000000460431c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,19],⟨[],[0]⟩⟩,[(26144,.height 6),(9337,.gap 2 5),(24828,.nested 3 4),(28138,.nested 4 5),(11554,.successor 5)],0x1000000122609fc81000000129571e2410000000c6c769bc10000000d5104214100000007410de241000000040adc51010000000ce413560100000008aac7d00100000003d136040100000001ae2ef40100000019c15ed5010000001287259b010000000be1bd4d8100000006f77454c100000012d19e8c010000000cbf5ab38100000006fa8984010000000342d8b4010000000b8fabc801000000024feac30100000006efd64201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,1,21],⟨[],[0]⟩⟩,[(29622,.height 6),(24617,.gap 2 5),(11000,.nested 3 4),(19773,.nested 4 5),(14989,.successor 5)],0x10000000e140a9521000000133eee8e4100000007750e9121000000096ece9ce10000000c7813536100000004cccb88810000000c7a7d4e8100000004ceb9eb01000000073c8a7d0100000001af4c99010000001a2dbcd6210000000e2e3fdf4100000011c221344100000007ebb2456100000011d5de4e0100000007fabde5010000000af760f70100000003454e96010000000ab5cec5610000000310d9a1810000000580989601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,1,23],⟨[],[0]⟩⟩,[(2303,.height 4),(53669,.height 6),(29352,.nested 4 5),(14676,.successor 5)],0x10000002b03ef2d010000002738635b0100000026a855ea0100000022dcca180100000022dcca18010000001d0d53140100000015c9fe4f01000000116e650c01000000116e650c010000000d12cbc90100000022dcca18010000001d0d5314010000001d0d53140100000015c9fe4f01000000116e650c010000000d12cbc9010000000d12cbc90100000008b732860100000008b7328601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,25],⟨[],[0]⟩⟩,[(21345,.height 2),(39448,.height 6),(5034,.gap 2 5),(21104,.nested 3 4),(10552,.successor 4),(2517,.successor 5)],0x100000026748350010000002360951b810000001961780d010000001795bb2e010000001795ac88010000000bcad64401000000206ddf8a8100000013a77b150100000013a7651c0100000008d820b301000000206ddf8a8100000013a77b150100000013a7651c0100000008d820b3010000001a887812010000000ebd9e24810000000ebd8bd50100000005e56b22010000000ebd9e248100000005e579c80100000005e56b2201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,27],⟨[],[0]⟩⟩,[(3610,.height 3),(53568,.height 6),(28547,.nested 3 4),(14274,.successor 4)],0x10000002b8554c9410000002786059f8100000027211b45c10000002321cc1c0100000015f5233b010000001190e9b7810000002321ab26810000001d46b6d9c10000001190d768010000000d2ca18e010000002321cc1c010000001d46c7f0c10000001190e9b7810000000d2cb034010000001d46b6d9c100000015f508ae210000000d2ca18e0100000008c86bb40100000008c8680a81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,29],⟨[],[0]⟩⟩,[(11648,.height 2),(62784,.height 6),(25568,.gap 2 5)],0x10000002f4e9880010000002b25d660010000001eab9000010000001a82cde001000000258f53700100000014ec4af001000000258f53700100000014ec4af0010000001f89bb00010000000f55c800010000002fe2e940010000001c110f00010000002634942001000000150ccb40010000002634942001000000150ccb40010000001bf08eb0010000000e088780010000000851844001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,31],⟨[],[0]⟩⟩,[(56165,.height 6),(10314,.gap 2 5),(12893,.nested 3 4),(10314,.nested 4 5),(10314,.successor 5)],0x10000002ccd93ea01000000291568f8610000002258ff14810000001f06439ac10000001d1440c281000000147f31dc41000000227b90914100000018fff45de10000001760f1ff010000000f5f6c4301000000227b8594c100000018ffeb36210000001760e8d7410000000f5f64f0010000001be1ab58e100000012f99a248100000011ad983f010000000a3f9d8201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,2,0],⟨[],[0]⟩⟩,[(28750,.height 6),(6788,.vote 3 4),(2050,.vote 4 5),(19359,.vote 5 6),(573,.successor 2),(7438,.nested 3 4),(15590,.both 4 5),(19452,.nested 5 6)],0x100000017fcd63551000000146ae2a8f1000000144b901ce100000011117d09c10000000d6431c9210000000abc22e3610000000d29831e010000000a64223b71000000085023b2e1000000063c1989c10000000c60dad7e10000000a641fc2a1000000053214753100000005320dc6410000000214092c010000000f03863af10000000c917506510000000d057002e10000000ad56185c10000000728164521000000058a0bf56100000006ed679a0100000005320b4d71000000031e0cc4e100000002140731c100000007a41cdb21000000063c103c8100000002140731c1000000021401d901000000000000000,0x100,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,2,0],⟨[0],[]⟩⟩,[(11116,.height 5),(5318,.vote 1 2),(17987,.vote 2 3),(18993,.vote 3 4),(33945,.vote 4 5),(168,.successor 1),(2184,.nested 2 3),(4578,.both 3 4),(5712,.nested 4 5)],0x10000000ac060cd7100000009d0beea41000000087e496841000000065d0cfae100000005746065c100000005ea4476a1000000048b9cd21100000003ef6147a10000000306ad9f4100000004799854e100000003cc6343210000000245d2d5110000000245c9fd01000000013538280100000005c142aec10000000550e41971000000046142364100000003a968c8410000000222c86ee100000001d4b7edc10000000270dc79a10000000186906e1100000000ea54e3a1000000009c3d4f41000000023e6ba0e100000001d4b0da81000000009c3d4f41000000009c363c01000000000000000,0x30048049020000000,5⟩,
  ⟨⟨[0,0,1,1,2,1],⟨[],[0]⟩⟩,[(16412,.height 6),(18341,.vote 3 4),(18671,.vote 4 5),(24375,.vote 5 6),(665,.successor 2),(3446,.nested 3 4),(7223,.both 4 5),(10866,.both 5 6)],0x10000000e4dd22de10000000ca3ee29b10000000d1cf7af210000000b731706a100000008556776110000000724970a610000000776c1c50100000005f3ce2e2100000004fd5ae77100000003cc9133210000000690c9a7710000000562265f4100000002f9eddc4100000002f9e6b5d1000000016b0b394100000006423ba81100000005c6ea21a1000000035ec02db100000002e3755ea10000000335a019410000000268321f010000000171bed85100000000f67ac0a100000002e379dfc100000000f67fdd6100000000f67a2501000000000000000,0x2240420000,5⟩,
  ⟨⟨[0,0,1,1,2,2],⟨[],[0]⟩⟩,[(18315,.height 6),(35621,.vote 1 2),(5523,.vote 3 4),(14798,.vote 5 6),(4557,.nested 3 4),(9550,.both 4 5),(11635,.nested 5 6)],0x10000000db93fa1d10000000be1edbbf10000000cc0d574710000000aca15fe8100000007c7f577a100000006ea4d058100000007c81294c100000006ea65487100000004d5d744a100000004425fdd4100000007e998ac6100000006a3e249c100000003751fa4f1000000037537e7e1000000017e3b900100000007951c7041000000065d7ac251000000032eb81d81000000032ed060710000000145e8bd4100000004ae39c9e100000003d1acab010000000145ddc0c10000000145f12981000000000000000,0x8444000,5⟩,
  ⟨⟨[0,0,1,1,2,3],⟨[],[0]⟩⟩,[(15856,.height 6),(20325,.vote 3 4),(23890,.vote 4 5),(28126,.vote 5 6),(1945,.nested 3 4),(4076,.both 4 5),(5783,.both 5 6)],0x10000000f013b70810000000d521243010000000e5d3d2be10000000ca581c2a10000000999d15e0100000008ab77bf6100000008539788c100000006dde5ca21000000066cae7c81000000053c8bbfa1000000066aa2daa100000004f87947d1000000036edc9c61000000036ef010610000000258b409610000000342b19d2100000001a15ba341000000015bd21c71000000008b23ace100000001a1469681000000008b144981000000008b1e0381000000000000000,0x21201080000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [] [0,0,1,1,2,3,39,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3))) (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.all validated5)) (Vetted.join (Vetted.all validated6) (Vetted.all validated7)))) (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.join (Vetted.all validated11) (Vetted.all validated12)) (Vetted.join (Vetted.all validated13) (Vetted.all validated14))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated15) (Vetted.join (Vetted.all validated16) (Vetted.all validated17))) (Vetted.join (Vetted.join (Vetted.all validated18) (Vetted.all validated19)) (Vetted.join (Vetted.all validated20) (Vetted.all validated21)))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated22) (Vetted.all validated23)) (Vetted.join (Vetted.all validated24) (Vetted.all validated25))) (Vetted.join (Vetted.join (Vetted.all validated26) (Vetted.all validated27)) (Vetted.join (Vetted.all validated28) (Vetted.all validated29))))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [] [0,0,1,1,2,3,39,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [] [0,0,1,1,2,3,39,0,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.split [.split [.leaf ⟨[0,0,1,1,2,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,34],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,50],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,51],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,2,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,3,39],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.split [.split [.leaf ⟨[0,0,1,1,1,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,2],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,3],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,5],true⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,1,1,7,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,2],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,3],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,5],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,7],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,9],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,11],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,13],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,15],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,17],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,19],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,21],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,23],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,25],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,27],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,29],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,31],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,39],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,47],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,55],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,7,63],true⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,1,1,9],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,11],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,13],true⟩ [⟨[0],[]⟩],.split [.leaf ⟨[0,0,1,1,1,15,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,2],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,3],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,5],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,7],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,9],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,11],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,13],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,15],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,17],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,19],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,21],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,23],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,25],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,27],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,29],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,31],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,47],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,15,63],true⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,1,1,17],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,19],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,21],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,23],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,25],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,27],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,29],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,1,31],true⟩ [⟨[0],[]⟩]],.split [.split [.leaf ⟨[0,0,1,1,2,1,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,2],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,3],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,5],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,7],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,9],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,11],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,13],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,15],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,18],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,19],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,23],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,27],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,31],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,33],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,35],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,37],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,39],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,41],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,43],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,45],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,47],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,51],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,55],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,59],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,1,63],true⟩ [⟨[0],[]⟩]],.leaf ⟨[0,0,1,1,2,2],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,2,3,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,2,3,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,18],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,3,39],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [] [0,0,1,1,2,3,39,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,2,2,2],⟨[0,1],[]⟩⟩,[(15884,.height 6),(28751,.vote 0 1),(5350,.vote 2 3),(9133,.vote 4 5),(6145,.vote 5 6),(2576,.nested 0 1),(3700,.nested 2 3),(7755,.both 3 4),(9448,.nested 4 5),(11259,.nested 5 6)],0x10000000f4488a0d10000000c67da0dd1000000082b197d9100000008c995e3f1000000082b1999b100000008c996071100000005e4b5cdb10000000633f400e10000000a9d8ef6210000000845359e41000000052b46b671000000052b46d9a10000000319fa0e8100000009fd83b0d100000007c0d52e7100000004a6e646a100000004a6e670d100000002959c6bd100000006ff3ced71000000052b38d7b100000002959c6bd100000002959c8f010000000108a506010000000a9da205d1000000084545f5d1000000052b544ef1000000052b547211000000031a04eee100000006ff4d6831000000052b4693510000000295aa27710000000295aa4aa10000000108b0028100000006ff3cc341000000052b38b48100000002959c48b100000002959c6bd10000000108a4e9e10000000485487bd10000000319eed9c10000000108a4e9e10000000108a50601000000000000000,0x359300c482,6⟩,
  ⟨⟨[0,0,1,1,2,2,3],⟨[0,1],[]⟩⟩,[(10611,.height 6),(43540,.vote 0 1),(3061,.vote 2 3),(11853,.vote 4 5),(9415,.vote 5 6),(2341,.nested 2 3),(4907,.both 3 4),(5978,.nested 4 5),(8294,.both 5 6)],0x100000008f2f4797100000007d9563a6100000005f4fd3191000000058f415f7100000005f4f41601000000058f39c8710000000437dd947100000003eca1afa10000000606c0d2d1000000053b9b580100000003453df3610000000345365c7100000001f654194100000005bdbef3a100000004e7e7a6d100000002f18b92c100000002f182773100000001a29f7bc100000003e777ddb100000003454ab44100000001a2a8a38100000001a2a10c9100000000a7763fc1000000053b7d3b61000000034523805100000003451be95100000001f63ef06100000003453864c100000001a296540100000001a28ebd1100000000a76799c100000003454290a100000001a2a07ff100000001a298e8f100000000a76fbce100000001f65f1d4100000000a7770fe100000000a770fd81000000000000000,0x431b1d331000198e8c34c008,8⟩,
  ⟨⟨[0,0,1,1,2,2,5],⟨[0,1],[]⟩⟩,[(7109,.height 6),(42975,.vote 0 1),(3688,.vote 2 3),(19130,.vote 4 5),(19535,.vote 5 6),(1486,.both 3 4),(2377,.nested 4 5),(3700,.both 5 6)],0x100000005db733301000000055f06f0e1000000054b5cf4e100000004a97e664100000004493d192100000003c4453681000000041663c3a10000000389a40ec1000000040cdb1041000000038a2ee36100000002f2be30d1000000024ab4a7c1000000020083db8100000003b11d3c81000000030aaf4da1000000024db6414100000001f8d8d161000000017953d7f100000002997f6fc100000002109358210000000179619391000000012c609b4100000000d2a02a810000000200dc4ae100000001c84dd1810000000135332ee10000000111c38f4100000000e42dc691000000005b43868100000000e4250141000000005b3c8241000000005b477ec1000000000000000,0x66041a1c24034c18205ee611080006a838314001d400400,8⟩,
  ⟨⟨[0,0,1,1,2,2,7],⟨[0,1],[]⟩⟩,[(8472,.height 6),(45996,.vote 0 1),(4692,.vote 2 3),(16962,.vote 4 5),(12843,.vote 5 6),(2168,.both 3 4),(3468,.nested 4 5),(5398,.both 5 6)],0x100000006d8d482610000000659a673e100000005ec1e7c010000000550cbd681000000048e052c01000000040260666100000004637a258100000003e32f47c100000004a2a0bda1000000041a547c21000000033d61e7d100000002483a71a100000002125583410000000460bc6a3100000003a8cc550100000002b953b9a10000000219484c01000000019ea416f100000002f18a55e100000002601fe161000000019eb66671000000011331d9e100000000c6991bc10000000299b3f561000000018f63f481000000014ce322710000000085234bc1000000014cdbb80100000000851d5d0100000000852c0301000000000000000,0x8234720ca301d9801032389060040,8⟩,
  ⟨⟨[0,0,1,1,2,2,9],⟨[0,1],[]⟩⟩,[(36,.height 5),(9328,.height 6),(19461,.vote 2 3),(23433,.vote 3 4),(24051,.vote 4 5),(14903,.vote 5 6),(2154,.nested 2 3),(2154,.nested 4 5),(4481,.both 5 6)],0x10000000a9297f531000000097d43b76100000007dfd20fa10000000714faddc10000000836908651000000070efc7141000000064342d3a10000000546c2ef21000000043ff9194100000003967cf69100000002625800710000000465a356d100000002ea71c0e10000000545e23751000000047d955c5100000002af5b4851000000038a7cfd710000000232d302c100000002dd9e8b5100000002625a25d1000000012e30fcd10000000232d302c10000000128317da10000000395ca8fd100000003024f39910000000236959bf100000001ce2e76410000000181279cc1000000009a0ec5a100000001812a4b81000000009a10eb01000000009a10eb01000000000000000,0x250000420044086cd0c1406400006000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,2,2,11],⟨[0,1],[]⟩⟩,[(4759,.height 5),(4759,.height 6),(42046,.vote 0 1),(8531,.vote 3 4),(20422,.vote 4 5),(15252,.vote 5 6),(2115,.nested 2 3),(2115,.nested 4 5)],0x1000000093e1be081000000086a5084410000000737b4b20100000006bca73b0100000007dc1429c100000006ad82e34100000005f7fab84100000004f6cb7c81000000042301f501000000037c97b921000000024e075d010000000422fd612100000002b7ea4c0100000004d3757741000000040ecac9410000000299a37141000000035e4c4a8100000002117c66a100000002c1fda4810000000248f65dc1000000011f726d0100000002117c66a100000001104fea0100000002f46b304100000001c5dbbe81000000017a35982100000000974a7801000000017a310441000000009746ce81000000009746ce81000000000000000,0x40868c83000018a3080310000c0,7⟩,
  ⟨⟨[0,0,1,1,2,2,13],⟨[0,1],[]⟩⟩,[(5773,.height 6),(45028,.vote 0 1),(8133,.vote 1 2),(4361,.vote 2 3),(3654,.vote 3 4),(17395,.vote 4 5),(11344,.vote 5 6),(1393,.nested 4 5),(2919,.both 5 6)],0x1000000057b44a9a10000000510b7454100000004d05706a100000004698a79e100000004019a7681000000036c89caf100000003d4c774a1000000033993666100000002d71b0ec1000000026c8daa610000000202004611000000020200461100000001c2c31c21000000037e99acb100000002fb210ef100000001f42fd37100000001c9089381000000015806011100000001f00f4eb1000000019e67fcb100000000fb1958b100000000fb1958b100000000af956961000000016e3c83d1000000012ad32a4100000000639849610000000063a29781000000000000000,0x1a2181a18800d34309034c10012300c00b4d0704480d300400,9⟩,
  ⟨⟨[0,0,1,1,2,2,15],⟨[0,1],[]⟩⟩,[(4736,.height 5),(3678,.height 6),(52678,.vote 0 1),(835,.vote 2 3),(1730,.vote 3 4),(21203,.vote 4 5),(13034,.vote 5 6),(2105,.nested 4 5)],0x1000000062f08590100000005c5cddf01000000061a696ac10000000538bdcf810000000585ecb8c100000004a4411d81000000051cb23ec1000000043b06a381000000039afaf5810000000331c07b8100000002a4b06c0100000002a4b06c01000000023b75f20100000003fd867f810000000356d595e100000002952cdd410000000263adf74100000001c345d1610000000231f9f78100000001c8bf7d81000000013baf6e01000000013baf6e0100000000d274f40100000001c3a7c78100000000968c0a0100000000968fb381000000000000000,0x2030d1c8069a380d310120300d321c2069840480c00,8⟩,
  ⟨⟨[0,0,1,1,2,2,18],⟨[0,1],[]⟩⟩,[(6057,.height 5),(12805,.height 6),(47560,.vote 0 1),(9534,.vote 2 3),(6381,.vote 3 4),(4846,.nested 2 3),(10156,.both 3 4),(2661,.successor 4)],0x10000000e9cb944c10000000ca40a93c100000008d1a5530100000007e70778a100000008d1bc0b4100000007e71a678100000005b6be8f01000000051f26efc10000000ce8c019410000000b861fa90100000007765fa6410000000776765e810000000486c92b810000000ad96dae0100000009419a9a810000000531e22a81000000051f31ec41000000027cc6a381000000096f1395c100000007e934bc010000000486bf64610000000486d25341000000024471c00100000008104956c100000006c4e1878100000003626c2fe100000003627f1ec1000000015a95960100000004fa44a1c1000000040fb87001000000015a8dc381000000015a9ce901000000000000000,0x15290700125140e0008,8⟩,
  ⟨⟨[0,0,1,1,2,2,19],⟨[0,1],[]⟩⟩,[(5709,.height 5),(12970,.height 6),(25077,.vote 2 3),(36277,.vote 3 4),(4221,.vote 4 5),(4567,.nested 2 3),(9572,.both 3 4),(1607,.successor 4)],0x10000000f639986410000000d87ec402100000009a38598810000000910a62b6100000009a388a48100000008c17254610000000653c50e010000000591524f410000000e1ae841010000000b7739404100000007a34504c100000007a34996c100000004c515a8010000000a6d5e2dc100000008ecfb7801000000051908c2810000000518894a01000000028bbe51810000000a17d753e100000007f5ae216100000004c50d452100000004c5111421000000028a3232010000000661464c610000000330a570210000000330a93f210000000146abee0100000003d3f2b5810000000146a538810000000146a84481000000000000000,0x9b4d21c0018ada523800040000000,7⟩,
  ⟨⟨[0,0,1,1,2,2,23],⟨[0,1],[]⟩⟩,[(5436,.height 5),(9650,.height 6),(48924,.vote 0 1),(17536,.vote 2 3),(12913,.vote 3 4),(5064,.both 3 4),(478,.successor 4)],0x10000000b4193728100000009d5993c01000000087fb1bc010000000719b578c10000000682f782c1000000057c8f454100000005a1c5ca01000000049b5d8c810000000b278eb8e10000000939f1670100000006b86867810000000594c1b8010000000414d87801000000083b7ce5010000000719b9350100000004ab996b01000000030e727841000000023d79a10100000007a98a6a01000000061ce4f0810000000414dc344100000003133d3401000000020cd378010000000309a4004100000001370ce80100000001370fe501000000000000000,0x80700000144180010,7⟩,
  ⟨⟨[0,0,1,1,2,2,27],⟨[0,1],[]⟩⟩,[(5762,.height 5),(10371,.height 6),(55987,.vote 0 1),(3614,.vote 2 3),(19657,.vote 3 4),(4609,.nested 2 3)],0x10000000b55470d0100000009ea9e2b6100000008a0f79b010000000746c4e5810000000bcbe9a8010000000987a9872100000007fc162201000000062e8483010000000903d81b0100000007992f396100000004fad56c01000000075732d4410000000481ec0d81000000085ef876c1000000075738528100000004c3dab701000000062e740841000000037a266b01000000060d8984c10000000505c9608100000002726bc5010000000481de51e100000002516ef20100000003383502610000000149b44c010000000149a94f81000000000000000,0x18002200030,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,2,2,31],⟨[0,1],[]⟩⟩,[(6238,.height 5),(6238,.height 6),(80281,.vote 0 1),(478,.vote 2 3),(1203,.vote 3 4),(5563,.vote 4 5)],0x100000008bc72848100000007dc24a481000000080cc77b4100000006a710312100000007e73b717100000006736fa3a100000006a9e76d010000000544f67901000000065abfc10100000005a847470100000004a5cdd80100000004a5cdd801000000037c5a62010000000483df03e100000003c47e668100000002fd82758100000002c9e1e8010000000217696e010000000390ddd90100000002de655f010000000217696e010000000217696e010000000164f0f4010000000164f0f401000000000000000,0x1c00c04070030100c,6⟩,
  ⟨⟨[0,0,1,1,2,2,34],⟨[0,1],[]⟩⟩,[(8090,.height 2),(33333,.height 6),(5299,.successor 1),(7484,.gap 2 5),(15574,.gap 3 5),(12460,.nested 4 5),(17759,.successor 5)],0x1000000204d99d2810000001a127afe0100000011f9425d0100000011aa63ef0100000011f9425d0100000011aa63ef010000000b02f4d5010000000a6b611f01000000185e0f5c0100000013255536010000000b9a8138010000000b9a8138010000000538ba26010000001e75b07f01000000185e28fe810000000faa446b010000000faa446b0100000008b3f33981000000147383bf810000000faa2e720100000008b3e0ea0100000008b3e0ea01000000037b26c40100000014739d62010000000faa446b0100000008b3f3398100000008b3f33981000000037b356a010000000c2f07ae0100000008b3e0ea01000000037b26c401000000037b26c401000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,2,2,35],⟨[0,1],[]⟩⟩,[(7862,.height 2),(33333,.height 6),(5385,.successor 1),(7665,.gap 2 5),(15527,.gap 3 5),(12422,.nested 4 5),(17806,.successor 5)],0x10000002029fb2b8100000019f532a78100000011e83c7401000000119520354100000011e83c740100000011952035410000000af75e86010000000a5d514481000000184ae4220100000013164159010000000b91681e010000000b91681e0100000005349423010000001ee35e9f01000000184b48d7410000000f9e1f49810000000f9e1f498100000008ad30e0c100000014d2c5bc010000000f9e144d0100000008ad27b90100000008ad27b9010000000378764a010000000f9e1f498100000008ad30e0c100000008ad30e0c100000003787d9d0100000008ad27b9010000000378764a010000000378764a01000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,2,2,39],⟨[0,1],[]⟩⟩,[(32336,.height 6),(2741,.vote 4 5),(4651,.successor 1),(2685,.gap 2 5),(16543,.both 3 4),(26469,.nested 4 5),(14577,.successor 5)],0x10000001d2eed9591000000182ae8f4d10000001543655741000000148851c15100000010bf1d9141000000103045bf610000000d530b72e10000000ccdfbaed10000001539cf40b1000000113a63f7e10000000d3b40b49100000008b067058100000005f44467010000001c9ba0d811000000174b32f7f100000011dccec4610000000dee846dd100000009ec74f15100000011edea38610000000dee7eef9100000009ec705d71000000068de7750100000003f82d9a0100000009ec734dd100000003f82ff3e100000003f82c4a61000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,2,43],⟨[0,1],[]⟩⟩,[(1880,.height 2),(40626,.height 6),(1248,.successor 1),(19997,.gap 2 5),(17501,.nested 4 5),(18749,.successor 5)],0x10000002370c601410000001cfd8de861000000136b8559c10000001347cb3b8100000019f09503810000001a8ba5f9610000001028f5478100000010053b294100000018730f5601000000138f3f780100000009c79fbc01000000104cb4e4010000000755b7cd010000002169fbf2410000001ae4e98961000000104ca46941000000160116ec410000000c3979ef61000000153084c201000000104cb4e4010000000755b7cd010000000c3987ab0100000004e3cfde010000000c3979ef6100000004e3c4e18100000004e3cfde01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,2,47],⟨[0,1],[]⟩⟩,[(32673,.height 6),(6373,.vote 3 4),(21114,.vote 4 5),(5586,.nested 0 1),(5832,.gap 2 5),(17004,.nested 4 5),(11418,.successor 5)],0x1000000207a25a1810000001a552f68810000001481eb7e010000001523e1e50100000015c026c70100000015d213668100000010a0c5e30100000010a0c5e30100000012b26c66e10000000dd51de10100000009807114010000000b21943001000000072054cf010000001cabe5ac010000001645be4d21000000108c670b01000000115b65c4010000000be08d59010000000fb81604010000000b21943001000000072054cf01000000086e0a7f0100000004c0388a0100000004c0388a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,2,50],⟨[0,1],[]⟩⟩,[(5446,.height 2),(33333,.height 6),(9566,.successor 1),(10669,.gap 2 5),(16115,.gap 3 5),(7653,.nested 4 5),(17218,.successor 5)],0x10000001b8c82cf6100000016255ef2a100000010be4b90a10000000ef12d4ce100000010be4b90a10000000ef12d4ce1000000098a146ca100000007bd0125610000001936950c0100000013cf7304010000000c01a025010000000c01a0250100000005671ab5010000001d525bcec100000017431fb8010000000e804ef3c10000000e804ef3c1000000078a8bf881000000152961f9c100000010357c1101000000090144ed01000000090144ed01000000039a1b92010000000c9b607f01000000090144ed01000000039a1b9201000000039a1b9201000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,1,2,2,51],⟨[0,1],[]⟩⟩,[(5356,.height 2),(33333,.height 6),(9580,.successor 1),(10734,.gap 2 5),(16090,.gap 3 5),(7664,.nested 4 5),(17244,.successor 5)],0x10000001b81e49c01000000161ce7e50100000010b7e3db010000000eeb94800100000010b7e3db010000000eeb948001000000098697c90100000007ba486e01000000192c8a3f0100000013c78d88010000000bfcd1ad010000000bfcd1ad010000000564ee11010000001d810bea51000000173bf157010000000e7c5a61010000000e7c5a610100000007891a19010000001593f2dc01000000102ef6250100000008fd9f168100000008fd9f168100000003989eb60100000008fdb166010000000398ad5c010000000398ad5c01000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,1,2,2,55],⟨[0,1],[]⟩⟩,[(27806,.height 6),(642,.vote 2 4),(2269,.vote 3 4),(16189,.vote 4 5),(7698,.successor 1),(17122,.both 3 4),(18849,.nested 4 5),(9425,.successor 5)],0x1000000185c59e921000000141c7b2e81000000148b0209a100000011d77a9c010000000e73b895810000000c6efb73710000000c537156610000000a458579c10000001442f2a521000000106f2cdec10000000db1eb24e100000008379c2b810000000629b60b01000000188da9f9710000001400efafc100000010359023c10000000a79ac7d7100000007e21eebc100000011859881410000000db1da0de10000000a456290910000000629a76501000000041bc4ee01000000041bbd1f41000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,2,2,59],⟨[0,1],[]⟩⟩,[(39631,.height 6),(2621,.vote 2 3),(2610,.vote 4 5),(8615,.successor 1),(24123,.gap 2 5),(6892,.nested 4 5),(15508,.successor 5)],0x10000001ebc4f1c010000001957f3870100000011371929c10000000e8f3c5d01000000192ec58901000000167cb161010000000e661d05010000000bb3fa37010000001af5cd9281000000159171fd810000000ac8bad38100000011f929f30100000008168d09010000001fa52fcf0100000019529775010000000d30d9e081000000143835dd010000000a0372ad0100000017f366ac01000000128f126a0100000008167e63010000000d7ad2a50100000005645442010000000564544201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,2,63],⟨[0,1],[]⟩⟩,[(22341,.height 6),(77659,.vote 0 1)],0x1000000117a4499010000000efb163a010000000efb163a010000000c7be7db010000000efb163a010000000c7be7db010000000c7be7db0100000009fcb97c010000000efb163a010000000c7be7db0100000009fcb97c0100000009fcb97c01000000077d8b1d010000000efb163a010000000c7be7db0100000009fcb97c0100000009fcb97c01000000077d8b1d010000000c7be7db0100000009fcb97c01000000077d8b1d01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,3,2],⟨[0,1],[]⟩⟩,[(11224,.height 6),(38934,.vote 0 1),(3189,.vote 2 3),(12479,.vote 4 5),(11371,.vote 5 6),(2459,.nested 2 3),(5154,.both 3 4),(7312,.both 4 5),(7878,.nested 5 6)],0x100000009b8c46191000000087ccec46100000006732666e1000000060d7081a1000000067324e2c1000000060d6f3e310000000499af2921000000044df54b4100000006b9c502f100000005a9d7fb5100000003964c8d5100000003964b49e1000000022ec0ff01000000053e885b61000000032ee1efc1000000032ee06ba100000001cb364e910000000382e3bf4100000001cb2e659100000001cb2d222100000000bf75ac01000000065b32db91000000057ef81461000000036f54a7a1000000036f536431000000020f944741000000041f8deaa1000000036f5bb90100000001b7a65f5100000001b7a51be100000000afd5a701000000036f73dfd100000001b7be862100000001b7bd42b100000000afe8f941000000020fa6ed0100000000afe2a54100000000afe1a281000000000000000,0x2134c3100019308808,7⟩,
  ⟨⟨[0,0,1,1,2,3,3],⟨[0,1],[]⟩⟩,[(9640,.height 6),(15011,.vote 2 3),(17119,.vote 3 4),(21401,.vote 4 5),(22303,.vote 5 6),(1566,.nested 2 3),(3283,.both 3 4),(4658,.both 4 5),(5019,.nested 5 6)],0x10000000a6f4dc961000000098a99d02100000006bcb2f99100000006c2005e610000000655b2c72100000005cdabd6c100000004e0e4d0b10000000469693da100000005d0069b8100000005235c505100000003ad29bf4100000003ad1b16f10000000280e027c10000000476eecc6100000002eec6fd6100000002dcc028b100000001d69d3ca100000002eeab09f100000001d696971100000001d687eec100000001086a6e01000000046085aa2100000002a056a66100000002303755c1000000015029f3a10000000230341f2100000001181fac4100000001181103f100000000700b4bc100000002a0587b21000000015034c32100000001181b18610000000070135c2100000001501e66c100000000700e0ae10000000070025101000000000000000,0x1009281023040010064610002000000,7⟩,
  ⟨⟨[0,0,1,1,2,3,5],⟨[0,1],[]⟩⟩,[(5684,.height 6),(6292,.vote 1 2),(20396,.vote 2 3),(21268,.vote 3 4),(22308,.vote 4 5),(20715,.vote 5 6),(610,.both 3 4),(1136,.both 4 5),(1591,.both 5 6)],0x1000000069e56479100000005ff0fe741000000051cbd3d2100000004a4718561000000042f44eb6100000003a781c8b100000003ce3dca810000000343222c2100000003820eb52100000002f580cb710000000277b40fe100000002725bb61100000002074b222100000002435e953100000001ac286ba100000001c040e1d1000000013bc6dfe100000001c05356d1000000013bd5a3e10000000162a690b100000000f0e5056100000000e0b6a4f100000000e0dd6fe100000000831c37b10000000070731c01000000005db7c041000000002581176100000000705a29c1000000002570ed410000000025784f41000000000000000,0x8bcd1a6d0f0415252aca48b5248644918200040c601114600c3231400000004000000000000000000000,11⟩,
  ⟨⟨[0,0,1,1,2,3,7],⟨[0,1],[]⟩⟩,[(7016,.height 6),(18576,.vote 2 3),(21045,.vote 3 4),(26938,.vote 4 5),(23495,.vote 5 6),(536,.both 3 4),(998,.both 4 5),(1397,.both 5 6)],0x1000000084d070a3100000007873c5e41000000067acb248100000005e2ffa4a1000000057c17364100000004caf55f9100000004e7149d810000000438e2d2e100000004703aab0100000003bae195710000000312789d210000000347a54cf100000002afb2a82100000002aaa3253100000001ebe87e6100000002377056f100000001892c03a1000000023788089100000001893ef82100000001e5386711000000014765aa2100000000c568fc210000000062b1d481000000005248f9910000000020e753e10000000062b300810000000020e32cc10000000020eca701000000000000000,0x3bdf46651481484122618200018401c18c581200000000000000000000,12⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,2,3,9],⟨[0,1],[]⟩⟩,[(6403,.height 6),(9011,.vote 1 2),(22200,.vote 2 3),(25214,.vote 3 4),(18664,.vote 4 5),(12229,.vote 5 6),(1449,.nested 2 3),(1687,.both 4 5),(3143,.both 5 6)],0x10000000709c4445100000006638c76c100000005563da4e100000004c507872100000005d90b322100000004c14cbbc1000000043e3f38a1000000038e26930100000002dc6ee0e1000000026a073201000000019ac1f57100000002f67a17c100000001f7241781000000030576630100000001ce91d8210000000262891b61000000017b3a9c71000000019ac58c3100000000cb813eb1000000017b3f4a1100000000c7c1d96100000002ba03cca100000002062642f1000000018318bfd10000000136e106e100000001031578510000000067a064c100000001031547110000000067a03d610000000067a3fb81000000000000000,0x12800018c00c4c09201831318406520001800000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,3,11],⟨[0,1],[]⟩⟩,[(7942,.height 6),(20535,.vote 2 3),(23693,.vote 3 4),(25586,.vote 4 5),(17476,.vote 5 6),(1100,.nested 2 3),(1281,.both 4 5),(2386,.both 5 6)],0x100000009217bca81000000084b257621000000071f257441000000066027efa100000006ee0cf59100000005fe8e6b210000000597a4d84100000004c3d803210000000495111c4100000003e612b4b100000002f093538100000003ca96b36100000002de8de561000000040401c4510000000267aae0b100000002aa05e56100000001e553548100000002f09a4aa100000001a2f340a100000001e54ed5410000000147f3a14100000001895567b100000000ebfd1f6100000000c4a94c11000000004ea6a2e100000000c4b4d081000000004eafd9a1000000004ead9a01000000000000000,0x8800218006401930c20c90800180000000,7⟩,
  ⟨⟨[0,0,1,1,2,3,13],⟨[0,1],[]⟩⟩,[(4968,.height 6),(9329,.vote 1 2),(26995,.vote 2 3),(23113,.vote 3 4),(20568,.vote 4 5),(13525,.vote 5 6),(525,.both 4 5),(978,.both 5 6)],0x100000005efae5c0100000005639a20a100000004c2333a81000000043ecd3921000000040bbe80c10000000381df848100000003a5edca81000000031a0051a100000003533e216100000002d749bc91000000025d129d01000000025d129d0100000001f11670e100000002adb3849100000001a924937100000001a92493710000000128eb9781000000023cd4a6a100000001588562a100000001588562a100000000e86c3d41000000007872f4210000000060bb99e100000000203df66100000000203fad21000000000000000,0x1200a0008400c498cc9186c9958470cc024c9830000030000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,3,15],⟨[0,1],[]⟩⟩,[(4881,.height 6),(8458,.vote 1 2),(26142,.vote 2 3),(22430,.vote 3 4),(21664,.vote 4 5),(15660,.vote 5 6),(267,.both 4 5),(498,.both 5 6)],0x100000005e9d00041000000055f3693e100000004c7ab31c100000004439470e1000000042995de4100000003a01be9c100000003b0602bc10000000327f24de1000000038861cef10000000305fbaf81000000028479c6c1000000028479c6c1000000020a37fda100000002ad71723100000001a23ebe5100000001a23ebe51000000011db17b0100000002740a57a100000001793e3da100000001793e3da100000000fce44741000000003145782100000000106f6f2100000000106699e1000000000000000,0xe20500042001f25b1f92d1f0df32b0e3e491c2f9930c60c000d000002000002000000,12⟩,
  ⟨⟨[0,0,1,1,2,3,18],⟨[0,1],[]⟩⟩,[(2365,.height 5),(7042,.height 6),(42866,.vote 2 3),(47408,.vote 3 4),(103,.nested 2 3),(216,.both 3 4)],0x100000007f4e8c1e100000006e8826e2100000006620f2401000000054e965d4100000004c0a705c100000003b6776a0100000004a6de120100000003a05d7481000000031b77de4100000002cd11b14100000002b346e50100000002b34247c100000002a0d750810000000576132d8100000003dfd69101000000026362e8410000000250f7f10100000001b7cdc40100000001a1b1f60100000001a1ae45010000000192f24c0100000000f4d5f44100000000ac2f0601000000009613380100000000960f87010000000087538e0100000000161da68100000000075fd50100000000075dfc81000000000000000,0x8010e208d4d554e80e35b4daa704000000000,9⟩,
  ⟨⟨[0,0,1,1,2,3,19],⟨[0,1],[]⟩⟩,[(5092,.height 5),(13950,.height 6),(27308,.vote 2 3),(40952,.vote 3 4),(88,.vote 4 5),(4073,.nested 2 3),(8538,.both 3 4)],0x10000000e04bc3e210000000c01125ae10000000944cc2e8100000007cf15aaf10000000944afc56100000007cefdfe01000000067977f181000000055ee69ca10000000e678cce210000000b8191000100000008177c046100000008175f9b410000000551fd6f010000000905fce8c10000000565ae62c1000000055c5199e100000002e8b2b841000000082a6e320100000005520760510000000551efb361000000031e39b40100000005b0db5f0100000002d8748d5100000002d85ce06100000001235dd801000000036a1e7401000000012365cc41000000012352db81000000000000000,0x18069b468838100c69b4a1800000000,7⟩,
  ⟨⟨[0,0,1,1,2,3,23],⟨[0,1],[]⟩⟩,[(1325,.height 5),(12517,.height 6),(40428,.vote 2 3),(45677,.vote 3 4),(54,.both 3 4)],0x10000000caa0b8cc10000000b1e05b6c1000000098fa8e1a1000000080585c34100000008026aec810000000678546db100000006776311e100000004ed05cfc10000000688f3014100000004fb7ebb21000000036dd0514100000004efe2b0010000000363dcda0100000009c8d867c100000006fc29a2410000000594e0e3b1000000042f7adcc1000000043aa2a06100000002d2dccd81000000043257bd0100000002cc3a7e010000000052737d81000000004bd12e0100000000035127c1000000000000000,0x11000800000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,2,3,27],⟨[0,1],[]⟩⟩,[(614,.height 5),(13275,.height 6),(36364,.vote 2 3),(45741,.vote 3 4),(3956,.vote 5 6),(50,.nested 2 3)],0x10000000d94a695410000000c07a40fc10000000a9eb9a701000000090f252c0100000007b05e9681000000062136c00100000007a3da3e0100000006167c2b010000000a9d0c934100000009100a0dc1000000061325ad01000000049421eb01000000048b3119810000000a6075b6010000000768249901000000047c57d48100000004736703010000000768dbb40100000004708a970100000002fec1100100000002f79a0201000000002a49320100000000232224010000000003938701000000000000000,0x200100000,5⟩,
  ⟨⟨[0,0,1,1,2,3,31],⟨[0,1],[]⟩⟩,[(3216,.height 5),(8843,.height 6),(44599,.vote 2 3),(43342,.vote 3 4)],0x10000000a270a010100000008ce074001000000083c5fa70100000006d4071e010000000753987a1100000005f3c9b8c1000000060cb5ba0100000004b3b2f901000000082d09df0100000006d4071e0100000004b3b2f90100000004b3b2f901000000035e86e28100000006eb00770100000004f100550100000003f400440100000002f700330100000004f100550100000002f700330100000002f700330100000001fa00220100000000b8056001000000000000000,0x10031422a460429000c0000000,7⟩,
  ⟨⟨[0,0,1,1,2,3,35],⟨[0,1],[]⟩⟩,[(29675,.height 6),(10140,.vote 4 5),(6938,.successor 1),(12204,.gap 2 5),(12204,.gap 3 5),(11369,.both 4 5),(17471,.successor 5)],0x1000000139ee31651000000137f36edd10000000e3a707f410000000d10a3fcd10000000e3a707f410000000d10a3fcd100000008c5bec94100000007ff39cfe10000000f00d2a1410000000f00d72e910000000917c50f110000000917c50f1100000004178366a100000013184aa6910000000c467c8bf10000000c467c8bf100000006d1d735410000000c466ee40100000006d1cbd40100000006d1cbd40100000002ba5188010000000c467c8bf100000006d1d7354100000006d1d7354100000002ba5aa2a100000006d1cbd40100000002ba51880100000002ba518801000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,1,2,3,39],⟨[0,1],[]⟩⟩,[(22340,.height 6),(10041,.vote 2 3),(14596,.vote 3 4),(8459,.vote 4 5),(1580,.successor 1),(11536,.both 3 4),(21492,.both 4 5),(9956,.successor 5)],0x100000016a27a207100000015979b24c10000000f0c25ec01000000113ab1c7e10000000ae538d5210000000ab7fedaa10000000982eaf2010000000955b0f7810000000cae3586910000000cae3249d1000000093a0770410000000589364fa10000000426e86c8100000012a71b05810000000dd70528c1000000093a05c9c100000006eb8388210000000a5953b20100000006eb89b8810000000426ed600100000002c49e4001000000084dcc470100000002c497c68100000002c49cba01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,1,1],⟨[0],[]⟩⟩,[(9049,.height 5),(14511,.vote 1 2),(21611,.vote 2 3),(22271,.vote 3 4),(16325,.vote 4 5),(2221,.both 1 2),(3554,.nested 2 3),(4750,.nested 3 4),(5708,.nested 4 5)],0x100000009103ede610000000689ca8d91000000062f55282100000005474ccda100000003d6d8e30100000004da1abeb1000000033317afa100000003330e87e10000000206d1620100000004cbfd2eb100000002ee7fdf2100000002b7faa231000000019972b9c100000002eea441310000000199897ea100000001998056e100000000bf2c6e01000000055460b8610000000332a3702100000002aa314ca1000000019953990100000002aa435f310000000155289ca100000001551f74e1000000008878860100000003327ea061000000019939de21000000015503fda10000000088628d01000000019956f961000000008874c42100000000886d7121000000000000000,0x183b406c06750000,8⟩,
  ⟨⟨[0,0,1,1,1,2],⟨[0],[]⟩⟩,[(5553,.height 5),(8612,.vote 1 2),(26305,.vote 2 3),(30891,.vote 3 4),(27640,.vote 4 5),(152,.nested 2 3),(273,.nested 3 4),(572,.both 4 5)],0x1000000061efcb881000000057496e3c100000004d8c1b38100000004189d244100000003901ed50100000003034e89410000000272f8c68100000002dd41534100000002525b2a8100000001edce7e010000000155a6c60100000001c7cc4481000000013514268100000001c7e7bbc100000001352a1f8100000001acb9b9c1000000011f6bb7810000000067322a01000000005b12d5810000000031dbae810000000025fbab61000000001383bb81000000002087a301000000000ad43781000000000adf3401000000000000000,0x7fdffcffdff9ffdc84a80fbb726f6ccc242f80c03fbe7e00f00001c00000000,17⟩,
  ⟨⟨[0,0,1,1,1,3],⟨[0],[]⟩⟩,[(275425,.height 5),(415795,.vote 1 2),(1334994,.vote 2 3),(1590895,.vote 3 4),(1363921,.vote 4 5),(836,.nested 2 3),(1504,.nested 3 4),(16631,.both 4 5)],0x1000001321a37f3010000011294252041000000f422dac7a1000000d222d6b471000000b5e58bace100000095388dd01100000078976b0a21000000946745271100000077e4083021000000584e0300b10000003b490fcf61000000577cc8fdb10000003a95bb9b61000000577ced9cb10000003a95d8e76100000056e77091b10000003a1e41ab610000000ba9d41a21000000078ac6aac1000000041f1c156100000003a784d96100000000b3458e01000000003bbcf801000000003bcb9e01000000000000000,0x1ffdfff9ffebffe7ffd5607f7397da661217f70100ff7c07000fb800000000,49⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,1,5],⟨[0],[]⟩⟩,[(5881,.height 5),(13300,.vote 1 2),(22115,.vote 2 3),(33157,.vote 3 4),(25185,.vote 4 5),(41,.both 1 2),(35,.nested 3 4),(286,.both 4 5)],0x100000006884afea100000005dbe077310000000535bb262100000003efc2f2c100000003e5b0084100000003d237a4a1000000032c30c7610000000299d2bc210000000292448c410000000327e7de0100000001e4e8b441000000014ca6874100000001465babc1000000031f24d34100000001dea688010000000146636401000000014159eec10000000029306be10000000021a23c0100000000149a2401000000000f90aec1000000000646ff61000000000280de81000000000284baa1000000000000000,0x7e069407b99107fb100ff65fb92f8007e00200000,12⟩,
  ⟨⟨[0,0,1,1,1,7,1],⟨[0],[]⟩⟩,[(10362,.height 6),(11255,.vote 1 2),(14759,.vote 2 3),(23489,.vote 3 4),(12814,.vote 4 5),(12152,.vote 5 6),(2660,.nested 3 4),(5472,.wait 4 5 4),(7037,.nested 5 6)],0x10000000d607e15810000000b3be755410000000a677cd801000000082cb82a41000000076e7b9a8100000006218500810000000533b6ecc10000000533b6ecc100000004757a5d01000000076e7914c10000000533bde74100000004b4e389c100000003b73c8a61000000047570dcc100000002f8f7bd4100000002f8f7bd41000000023abb2d8100000003b7544b0100000001dbaa258100000001dba5230100000000be420e0100000008eaf1c18100000006b032920100000004d48eeb41000000047573628100000003287cc8810000000299cfbbc10000000299cfbbc1000000023ab43301000000047570dcc100000002f8f7bd41000000027a1d5fc100000001db97676100000001db89abc1000000011d529a41000000011d529a4100000000be371181000000023ace2e0100000000be46100100000000be420e01000000000000000,0x7012004000000000000,5⟩,
  ⟨⟨[0,0,1,1,1,7,2],⟨[0],[]⟩⟩,[(6678,.height 6),(8359,.vote 1 2),(25254,.vote 2 3),(26380,.vote 3 4),(15034,.vote 4 5),(7870,.vote 5 6),(222,.nested 2 3),(1901,.nested 3 4),(3778,.both 4 5),(4524,.nested 5 6)],0x1000000086a35814100000007861ea4a100000006bdd4f581000000045a31c0a100000004d0bd07c100000003a814a631000000035ee2cbe100000002bdb225e100000002e3a26bc1000000048ff15841000000035edb89c100000002aea7a5c1000000026854c17100000002a2e0aca100000001ed0f43a1000000019c76f0a10000000171cc3541000000026861430100000001342e579100000001342669e1000000007b40bc0100000004e03a9aa1000000045591498100000002e3ba17c100000001af8039e10000000171e037c100000001ed186b61000000013432eb7100000000b8ed6da1000000007b4abd410000000171d9e001000000007b4abd41000000007b446581000000000000000,0x138001dc2020104c0a58024c112410000100000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,1,7,3],⟨[0],[]⟩⟩,[(6512,.height 6),(8367,.vote 1 2),(25370,.vote 2 3),(26693,.vote 3 4),(15323,.vote 4 5),(7772,.vote 5 6),(143,.nested 2 3),(1787,.nested 3 4),(3613,.both 4 5),(4421,.nested 5 6)],0x10000000839b13461000000071f8e0871000000069a44bc41000000044a72981100000004bb9a14a1000000038ebcb351000000034831b87100000002b540887100000002d7f7dc61000000046fcf5031000000034810dd3100000002a372f881000000025c809a6100000002914583d100000001e12949510000000197b0b151000000016bf7dca100000002564d2df1000000012b28e0e1000000012b1a21210000000077a5e201000000044407524100000002dd028ca100000001a56d2171000000017106366100000001e1202191000000013161e56100000000b60a9451000000007cac18a10000000166fe42c10000000077ae05210000000077a23881000000000000000,0x301dc20201023029600930449040000080000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,1,7,5],⟨[0],[]⟩⟩,[(6169,.height 6),(13055,.vote 1 2),(24045,.vote 2 3),(26690,.vote 3 4),(14376,.vote 4 5),(6269,.vote 5 6),(233,.both 1 2),(1622,.nested 3 4),(3399,.both 4 5),(4141,.nested 5 6)],0x1000000078ab2f7010000000698d6e5e100000006023f856100000004fc2d6e9100000004881c066100000002f84a67810000000280550911000000032c22f81100000002b815f12100000003eabbcd1100000002d64232d100000002ded1da9100000002441d1751000000021aab2451000000017a353f1100000001d01c3691000000015c1390e100000002440306b100000001220617310000000122126c4100000000740b080100000002f1fbca9100000002b7efe6610000000195fc5c11000000015bf4d9210000000182b0c291000000012201835100000000ae00a2910000000073fd80e1000000015bf763c10000000073f9d761000000007403b501000000000000000,0x3407300a00203181a58020000033004000019c04302440824004800010000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,1,7,7],⟨[0],[]⟩⟩,[(4845,.height 6),(13853,.vote 1 2),(22805,.vote 2 3),(26542,.vote 3 4),(16156,.vote 4 5),(9903,.vote 5 6),(1044,.nested 3 4),(2188,.both 4 5),(2665,.nested 5 6)],0x1000000060d8ea901000000055ebc5bc100000004e0300181000000038885aa8100000003b2d15a0100000002b9d5d8e1000000025b270301000000025b27030100000002561f71810000000347b2a8010000000264fd8c010000000237d1fe0100000001f277724100000002107d778100000001787491810000000178749181000000014419bf0100000001b3ec1e4100000000f940ec6100000000f9444181000000007cbd980100000001bfdafa0100000000dfe6a98100000000ba9d7641000000004a9e8f0100000000dfff4d01000000004aa98b81000000004aac3601000000000000000,0xefbb8404800000eb81a4c8109000000d301040220000eeee11830131855560880000026000000040000000000000,9⟩,
  ⟨⟨[0,0,1,1,1,7,9],⟨[0],[]⟩⟩,[(2737,.height 4),(2737,.height 5),(2737,.height 6),(18189,.vote 1 2),(29670,.vote 2 3),(26621,.vote 3 4),(13067,.vote 4 5),(4242,.vote 5 6)],0x1000000092d2f9a0100000008424471010000000757594801000000061e1fbc01000000058182f601000000050c0d61810000000448496a010000000448496a0100000003abaca40100000003f9fb070100000002c0c17b0100000002c0c17b01000000022424b50100000003abaca4010000000272731801000000027273180100000001d5d652010000000272731801000000018787ef0100000000eaeb2901000000009c9cc60100000002999a4981000000022424b501000000022424b50100000001d5d65201000000018787ef0100000000eaeb290100000000eaeb2901000000009c9cc601000000009c9cc601000000000000000,0x169c0002a020180120000a601200800000,6⟩,
  ⟨⟨[0,0,1,1,1,7,11],⟨[0],[]⟩⟩,[(3834,.height 5),(2170,.height 6),(17081,.vote 1 2),(27666,.vote 2 3),(26007,.vote 3 4),(15838,.vote 4 5),(5375,.vote 5 6),(113,.nested 2 3),(1917,.both 4 5)],0x100000006f97036e1000000063f24f0f100000005983538410000000497c069d10000000436fa39a100000003e52d9331000000034ec4b1b1000000033e9a82b100000002d5c45d61000000030077c7910000000214fdcc11000000020ce8b491000000019f3e3d2100000002d903ae9100000001e7126d1100000001defd5591000000016e173b2100000001da2bebd1000000012e6726e100000000b3c96401000000007c2b1c01000000019c2dcfb1000000016143096100000000b0a6a7110000000075c103210000000075c10321000000000000000,0x80000084248180000001000010110220180000000,8⟩,
  ⟨⟨[0,0,1,1,1,7,13],⟨[0],[]⟩⟩,[(3394,.height 5),(1915,.height 6),(13355,.vote 1 2),(26978,.vote 2 3),(30221,.vote 3 4),(15926,.vote 4 5),(6397,.vote 5 6),(116,.both 1 2),(1697,.both 4 5)],0x100000006282d3ce100000005810a7b3100000004f047ce41000000042a622a9100000003bf827c21000000035904f5b100000002d1c9887100000002ec566871000000028173bee100000002a776085100000001d7ce175100000001e5148751000000017a2ee2a10000000270ac275100000001a104365100000001ae4aa65100000001436501a100000001a8f75d11000000010b458f8100000000a45da301000000006d93c201000000016cd141710000000138b878e1000000009c59415100000000683d7da100000000683d7da1000000000000000,0x8c300002204c8124060000000800000a401088040100000000000,8⟩,
  ⟨⟨[0,0,1,1,1,7,15],⟨[0],[]⟩⟩,[(2468,.height 5),(2263,.height 6),(13623,.vote 1 2),(26344,.vote 2 3),(28975,.vote 3 4),(16939,.vote 4 5),(8154,.vote 5 6),(1234,.both 4 5)],0x100000005a8c238c100000005199e71e10000000494dbdd8100000003d808ce210000000380f58241000000033b226f3100000002c42272e100000002c42272e10000000267de8dc100000002b91462a100000001f0facca100000001f0facca1000000018f864e41000000027855ada100000001b03c17a100000001b03c17a1000000014ec79941000000017fbc0c2100000001009cbb1100000000c23c1f0100000000817d6a0100000000e3664fc1000000004bccc541000000004bccc541000000000000000,0xa8c04000051032a12480600000080008005460c1440902080000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,1,7,17],⟨[0],[]⟩⟩,[(3696,.height 5),(15312,.height 6),(4737,.vote 1 2),(17135,.vote 2 3),(45392,.vote 3 4),(6336,.nested 3 4),(3168,.successor 4),(4224,.slope 5 6)],0x10000001154f13d210000000f9adffd010000000e0301ed010000000aeaa5b00100000009bc85f0010000000714be8001000000059b16d001000000059b16d00100000004b87f00010000000c3e8968010000000996c1f8010000000760467001000000067daea0010000000529cae80100000003d5e7300100000003d5e7300100000002f34f6001000000063226b00100000002a7c77001000000046cf7100100000001c52fa00100000009a5385c810000000714be800100000005e69ec001000000046cf710010000000455a97c8100000002a7c7700100000002a7c7700100000001c52fa00100000001c52fa001000000000000000,0xf1cb853008000000000000,7⟩,
  ⟨⟨[0,0,1,1,1,7,19],⟨[0],[]⟩⟩,[(1915,.height 5),(16311,.height 6),(25229,.vote 2 3),(41752,.vote 3 4),(6076,.nested 3 4),(3038,.successor 4),(5679,.slope 5 6)],0x10000000f7f94af010000000f1b793e010000000d94667f010000000a67ed550100000008b565190100000006298a1901000000047701dd01000000055045fb01000000039dbdbf010000000af8e65e810000000848dcac810000000793bc44010000000550584a81000000047701dd0100000002c479a101000000039dbdbf0100000001eb35830100000005f0eb7801000000028bcc5a01000000043e66e58100000001b2883c0100000006ca458f01000000043e66e581000000028bcc5a0100000001b2883c0100000001b296e201000000000000000,0xf12830000000000000,7⟩,
  ⟨⟨[0,0,1,1,1,7,21],⟨[0],[]⟩⟩,[(2086,.height 5),(15954,.height 6),(19391,.vote 2 3),(43584,.vote 3 4),(4534,.both 1 2),(6013,.nested 3 4),(3007,.successor 4),(5431,.slope 5 6)],0x10000001025b68de10000000d785742e10000000c808135810000000c2fae499100000008b9e6a9810000000763e1edd1000000043137543100000006b7c0efa100000003af90bc010000000b808f076100000007c966596100000008ad749ae1000000055d9851e1000000059f41ab0100000002bf23a5c100000004a01fa9b10000000201691b0100000005e15ec1810000000285292201000000043330b7e100000001ae11a80100000006de9d0fa10000000433430761000000039bb20cc100000001ae204e0100000001ae155181000000000000000,0x1e328508020000000000000,7⟩,
  ⟨⟨[0,0,1,1,1,7,23],⟨[0],[]⟩⟩,[(2025,.height 5),(15602,.height 6),(19719,.vote 2 3),(44295,.vote 3 4),(4227,.both 1 2),(5875,.nested 3 4),(2938,.successor 4),(5320,.slope 5 6)],0x10000000fc4e6b2b10000000d3a6231710000000c41f92f210000000bd6c16f310000000884db8f810000000715f2e6a100000004243ac8910000000680e825910000000398138d010000000b277b27d100000007a494f741000000089b7aad71000000053c3a73210000000568b7f53100000002b7ecffe1000000049baae3e100000001f3c3740100000005bee51281000000027665d601000000041a8cbc2100000001a43a2001000000041a9f0ba100000001a448c60100000001a4367681000000000000000,0x78ca1420080000000000000,7⟩,
  ⟨⟨[0,0,1,1,1,7,25],⟨[0],[]⟩⟩,[(240,.height 5),(14716,.height 6),(33428,.vote 2 3),(44378,.vote 3 4),(7238,.slope 5 6)],0x10000000a29b328010000000add509a0100000009316b960100000006d1e9200100000005fbf69e010000000450119a01000000037a1f1801000000037a1f180100000002a42c960100000006d1e9200100000005fbf69e01000000037a1f180100000002a42c960100000002a42c960100000001ce3a140100000001ce3a140100000000f8479201000000042dbc8a010000000281d786010000000281d7860100000001abe504010000000357ca08010000000281d786010000000281d7860100000001abe50401000000000000000,0xd00800800000400000000000,6⟩,
  ⟨⟨[0,0,1,1,1,7,27],⟨[0],[]⟩⟩,[(15161,.height 6),(33526,.vote 2 3),(43732,.vote 3 4),(7581,.slope 5 6)],0x10000000b035dd0010000000b035dd00100000009519b5501000000079fe02d0100000005ee1db2010000000515401e0100000003637da301000000043c5b3701000000028a98bc01000000079fe02d0100000005ee1db201000000043c5b3701000000028a98bc0100000003637da30100000001b1bb2801000000028a98bc0100000000d8d64101000000043c53e401000000028a98bc01000000028a98bc0100000001b1bb2801000000028aaeb50100000001b1c9ce01000000000000000,0xd0200000000000000000,5⟩,
  ⟨⟨[0,0,1,1,1,7,29],⟨[0],[]⟩⟩,[(434,.height 5),(13963,.height 6),(21845,.vote 2 3),(52887,.vote 3 4),(4107,.both 1 2),(6764,.slope 5 6)],0x10000000aa09cf8b1000000091d8f95f100000007ffcc4be100000008b707c25100000005dfc84301000000062cc97a710000000333b75f510000000579a443d100000002a7fab50100000007a6dda5b100000005060cf8e10000000579a443d100000002a7fab501000000047b9f180100000001ce3f6ae1000000037c57e6d1000000010c13ee010000000405d341010000000269e527010000000269e52701000000019bee1a0100000003661627e1000000019bdf7401000000000000000,0xf04100000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,1,7,31],⟨[0],[]⟩⟩,[(471,.height 5),(13833,.height 6),(25647,.vote 2 3),(49459,.vote 3 4),(3910,.both 1 2),(6681,.slope 5 6)],0x10000000a8d2cea61000000091cb058e100000007fb8949c100000008a12e433100000005dbb83901000000060d0d7241000000033f5e8931000000056eb3033100000002a93cf901000000079e123361000000050c6e92c1000000056eb3033100000002a93cf901000000046b96f36100000001d9f352c100000003996a1ac1000000010fff590100000003ff1a10010000000265dc70010000000265dc700100000001993da00100000001993da001000000000000000,0x700000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,1,7,39],⟨[0],[]⟩⟩,[(10654,.height 6),(10093,.vote 1 2),(20545,.vote 2 3),(29776,.vote 3 4),(19083,.vote 4 5),(3222,.nested 3 4),(6627,.wait 4 5 4)],0x10000000bfdee98010000000a52a0e9a1000000094aa52bc1000000070a92608100000006975bbf810000000504197a91000000045748f441000000045748f44100000003e4125341000000070ab3b301000000053dd1dc01000000045755f40100000003e41f53010000000370e15f01000000028a741d01000000028a741d0100000002173d7c01000000065a1d4061000000041a0a0b91000000041a1a4b410000000261a0740100000002b343bf8100000000e667954100000000e6749501000000000000000,0x2a2020200010000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,1,7,47],⟨[0],[]⟩⟩,[(8889,.height 6),(4153,.vote 1 2),(18627,.vote 2 3),(41537,.vote 3 4),(22548,.vote 4 5),(4245,.wait 4 5 4)],0x100000009fe3bf62100000009353902e100000008424c654100000006b3bf6081000000062ee1b48100000005679e31f100000004a054afc100000004a054afc1000000041b7703c100000004dd1a568100000003d35efe81000000033a43700100000002c9a3a6810000000396a55701000000028ce9ff01000000028ce9ff0100000002080c53010000000593294ee100000003c7e5a27100000002faf2f10100000001fca1f6010000000109af58c1000000000000000,0x811000400000000000000,5⟩,
  ⟨⟨[0,0,1,1,1,7,55],⟨[0],[]⟩⟩,[(20764,.height 6),(22659,.vote 2 3),(38778,.vote 3 4),(11865,.nested 3 4),(5933,.successor 4)],0x10000001533f35be1000000146f1bd181000000131ba7cb410000000eeb05ad810000000d42b0870100000009f20290810000000849ad6a010000000849ad6a0100000006a15843810000001285cca2810000000f92dc4aa10000000d428f91810000000b0ccf6a41000000084997710100000006a145f40100000006a145f40100000004f8f477010000000b9a5b608100000004f9031d0100000008499c04e10000000350a2fa010000000350a6a381000000000000000,0x111040000,4⟩,
  ⟨⟨[0,0,1,1,1,7,63],⟨[0],[]⟩⟩,[(17768,.height 6),(7841,.vote 1 2),(18621,.vote 2 3),(55769,.vote 3 4)],0x1000000132f9e448100000011df1e78010000000fe2c5c0010000000de66d08010000000bea1450010000000d3a941c8100000009edbb980100000009edbb980100000007f162e0010000000f36ecd4810000000bea14500100000009edbb980100000007f162e0010000000b3e3b648100000007f162e00100000007f162e00100000005f50a280100000009edbb980100000005f50a280100000005f50a280100000003f8b17001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,1,9],⟨[0],[]⟩⟩,[(4005,.height 4),(11131,.height 5),(26097,.vote 1 2),(42173,.vote 2 3),(6894,.vote 3 4),(3731,.both 1 2),(5970,.nested 2 3)],0x10000000b6b42c4a100000008a823fef10000000794632fe100000007086c575100000004a2b1f201000000091a889ff1000000066af29ed1000000066ae7a251000000043a9c70010000000764014da100000004724cb6e10000000458eb5d510000000265c677010000000677a6c7c1000000043aa9c6d1000000043aa09f11000000027cebc2010000000479f5d2c1000000023cf8d1d1000000023cefaa1100000000e52afe0100000002af99aaa100000000e535a9e100000000e52e56e1000000000000000,0x18069c4038d380000,7⟩,
  ⟨⟨[0,0,1,1,1,11],⟨[0],[]⟩⟩,[(2076,.height 4),(9683,.height 5),(34336,.vote 1 2),(51264,.vote 2 3),(981,.vote 3 4),(1661,.nested 2 3)],0x1000000096d4f01c100000008063169c100000006c1a54e810000000541b24a81000000040907910100000005cc7b29210000000440a6c3610000000468129f010000000317a522010000000763b558010000000521e1c28100000003dd53d28100000002e00e2d0100000004681bc6c10000000317ac7501000000033f193b01000000022a10d2010000000128fdf7e10000000076ca28010000000076cdd181000000000000000,0x2069c6341c769e00000,8⟩,
  ⟨⟨[0,0,1,1,1,13],⟨[0],[]⟩⟩,[(1091,.height 4),(10416,.height 5),(26683,.vote 1 2),(58959,.vote 2 3),(1835,.vote 4 5),(1016,.both 1 2)],0x100000009656bddc10000000830be75c10000000706bb06410000000572cfe8c100000004b794a001000000071169bdc10000000481b7b301000000040a63c641000000036e5cd70100000007f8b64901000000059c286301000000041a08ef81000000037e03300100000005a4b42901000000034826430100000002d0d386010000000254022001000000009c0bae41000000003e6d7201000000003e68b301000000000000000,0x80d3800229c00000,7⟩,
  ⟨⟨[0,0,1,1,1,15,1],⟨[0],[]⟩⟩,[(20389,.height 6),(38555,.vote 2 3),(21072,.vote 5 6),(4301,.wait 4 5 4),(12423,.nested 5 6),(3262,.slope 4 5)],0x100000010784c913100000010936c69510000000eb07cf1f10000000d1ef700410000000aa42425510000000d1ef700410000000aa42425510000000aa424255100000007f8689eb10000000c76af2f810000000aaedf904100000008e70ff101000000071f4051c100000008e70ff101000000071f4051c1000000071f4051c1000000055770b281000000047393937100000001c7d1740100000008751e073100000007913721f100000006e399ea41000000054cae32a100000006e399ea41000000054cae32a1000000054cae32a10000000384db66010000000557695f810000000473827a41000000038f9b950100000002abb4afc1000000038f9b950100000002abb4afc100000002abb4afc100000001c7cdca8100000001c7d7cec1000000000000000,0x30000000800000000,4⟩,
  ⟨⟨[0,0,1,1,1,15,2],⟨[0],[]⟩⟩,[(12937,.height 6),(14616,.vote 1 2),(41113,.vote 2 3),(18600,.vote 5 6),(2169,.wait 4 5 4),(7899,.nested 5 6),(2666,.slope 4 5)],0x10000000afdcb76110000000aef405c91000000094a7192310000000787e6f3910000000664b2a81100000008bd32d1910000000664b2a81100000005f3b3a79100000004b43f9bf100000008915e134100000006c1c46f410000000514395c6100000004812bcac10000000650c56ec100000004812bcac100000004102cca410000000360df788100000002d0b959b1000000012046d40100000005de01a29100000004c95642310000000303dc84210000000303dc842100000001e38ce20100000002d0cc894100000001b07ab8c100000001b07ab8c1000000012051d08100000001204d73c1000000000000000,0x300000018260100000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,1,15,3],⟨[0],[]⟩⟩,[(12668,.height 6),(14435,.vote 1 2),(43307,.vote 2 3),(17110,.vote 5 6),(2011,.wait 4 5 4),(7738,.nested 5 6),(2730,.slope 4 5)],0x10000000ac17190510000000a4538abf1000000091787c011000000074d07d9d10000000630381e71000000088d29ff510000000630381e7100000005c186b77100000004890aa251000000086261e081000000069ccbb68100000004f84a2d410000000468842581000000062e1a4f81000000046884258100000003f9d2be81000000034e605d0100000002c1374011000000011a18cc0100000004af24901100000002e1ef13a100000002e1ef13a100000001c7cdfd8100000002c174ec8100000001a746278100000001a7462781000000011a2ec501000000011a136741000000000000000,0xc0000000c0260100000000000000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,5],⟨[0],[]⟩⟩,[(11503,.height 6),(23424,.vote 1 2),(40204,.vote 2 3),(13553,.vote 5 6),(1992,.wait 4 5 4),(7021,.nested 5 6),(2303,.slope 4 5)],0x1000000094976ab410000000909e29c2100000007c620a621000000073a5e030100000005b9b329410000000748950fc10000000555437dc100000005b9b329410000000439084f81000000073aac9541000000059e3aa54100000005023983010000000401c8b5410000000539caf9c1000000039d5909c10000000401c8b541000000030157e781000000028124fd010000000100764c0100000003b8c0860100000002b850d24100000002b850d24100000001b7e11e810000000200d69f010000000180a0f7410000000180a0f74100000001006b4f810000000100741801000000000000000,0x600004008200004004000000200000,6⟩,
  ⟨⟨[0,0,1,1,1,15,7],⟨[0],[]⟩⟩,[(9064,.height 6),(24722,.vote 1 2),(43795,.vote 2 3),(13496,.vote 5 6),(1500,.wait 4 5 4),(5535,.nested 5 6),(1889,.slope 4 5)],0x10000000750114481000000071e6f07a1000000061f22d42100000005436eb021000000047777c88100000005bc299c0100000004284a020100000004284a0201000000034887a8c100000005b13d96c1000000046c83b4c1000000038ec46ee10000000327c9d2c1000000041d55ee4100000002d89c0c4100000002d89c0c41000000025dd5fe8100000001f8e0a84100000000c9ee56010000000219aa3641000000014fb14181000000012ef5fbc100000000c9f9528100000000c9f89701000000000000000,0x1400000004041004000008008010000000000,6⟩,
  ⟨⟨[0,0,1,1,1,15,9],⟨[0],[]⟩⟩,[(4791,.height 4),(12031,.height 5),(8411,.height 6),(59608,.vote 2 3),(3128,.vote 5 6),(8186,.gap 1 3),(225,.nested 2 3),(3620,.slope 4 5)],0x10000000ea4ad41410000000c5f3116210000000a79151de10000000cae79698100000008b22223010000000fd1c086c10000000aa807dac10000000cb7bacc0100000007e6ccea010000000a68fd3e61000000072ad1228100000008ef215f0100000005397141010000000b431cdbc1000000070a0830c10000000919bb2201000000053971410100000004b334050100000001e148020100000009be2fa861000000058f5f8b810000000753afc801000000039dffaa0100000006202ffe6100000002e203e28100000004a6541f0100000001e148020100000001e1480201000000000000000,0x11100221880800000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,11],⟨[0],[]⟩⟩,[(3019,.height 4),(10886,.height 5),(6953,.height 6),(1120,.vote 1 2),(56861,.vote 2 3),(894,.vote 5 6),(9380,.both 1 2),(6953,.nested 2 3),(3934,.slope 4 5)],0x10000000cad075b210000000951e4b881000000084ef632810000000b1f228421000000067fb2fb810000000d1c1c150100000007d812cc010000000a4dbafc0100000005b8cd0381000000095dee6c210000000596bc818100000007d6dff6010000000408e69b81000000098b2d90810000000561466c0100000007d6ee9c010000000408edee8100000003e2a27701000000018dda960100000004049af3010000000276bdba010000000254bbde01000000018dcbf001000000018dda9601000000000000000,0x1100441d02000000000,6⟩,
  ⟨⟨[0,0,1,1,1,15,13],⟨[0],[]⟩⟩,[(2913,.height 4),(9281,.height 5),(6097,.height 6),(3662,.vote 1 2),(54110,.vote 2 3),(6431,.vote 5 6),(8226,.both 1 2),(6097,.nested 2 3),(3184,.slope 4 5)],0x10000000baa7d027100000008b910bb9100000007d602b6f10000000a4da293910000000665c394010000000ce2b5178100000007c2a110c100000009bbedc14100000005b753d10100000008c9a432c100000005737c0ec1000000076cc8bf4100000004169e920100000009e520528100000005737c0ec1000000076cc8bf4100000004169e920100000003682ecf01000000015cdf860100000005a54f2f41000000024f250201000000040499f041000000015cdf8601000000015cdf8601000000000000000,0x1400101800000000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,15],⟨[0],[]⟩⟩,[(2928,.height 4),(8120,.height 5),(5524,.height 6),(4294,.vote 1 2),(57645,.vote 2 3),(6853,.vote 5 6),(6516,.both 1 2),(5524,.nested 2 3),(2596,.slope 4 5)],0x10000000ac60d9be10000000842105be10000000757928521000000090dcf3da100000005e552b8010000000bf60ac9c10000000762e72e8100000008c17e288100000005571c78010000000820021981000000052201a2810000000680989c8100000003b441e80100000009171a41c1000000052201a2810000000680989c8100000003b441e801000000031636ec01000000013c15f8010000000240e58c01000000013c15f801000000013c15f801000000000000000,0x4001080e0080000000000,6⟩,
  ⟨⟨[0,0,1,1,1,15,17],⟨[0],[]⟩⟩,[(10394,.height 5),(10394,.height 6),(44920,.vote 2 3),(34293,.vote 3 4)],0x1000000116c9ef201000000116c9ef2010000000f19df16010000000cc71f3a010000000a745f5e010000000b9dbf4c010000000a113f64010000000a113f640100000007be7f88010000000b090f550100000009dfaf6701000000094aff700100000007be7f8801000000094aff700100000007be7f880100000007be7f880100000005cedfa601000000037c1fca010000000252bfdc0100000006f83f940100000005cedfa60100000004a57fb801000000037c1fca0100000004a57fb801000000037c1fca01000000037c1fca010000000252bfdc01000000000000000,0xc004000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,1,15,19],⟨[0],[]⟩⟩,[(10161,.height 5),(10161,.height 6),(45406,.vote 2 3),(34272,.vote 3 4)],0x10000001108a0cd010000001108a0cd010000000ec33607010000000c7dcb41010000000a38607b010000000c351de84100000009d7795a0100000009fe3c340100000007920e94010000000c1ce4200100000009a705c98100000009fe3c340100000007920e940100000009fe3c340100000007920e940100000007f2f5b50100000005ad8aef01000000036820290100000002456ac60100000005ad8aef010000000368202901000000036820290100000002456ac601000000000000000,0xc02000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,21],⟨[0],[]⟩⟩,[(8929,.height 5),(8929,.height 6),(41490,.vote 2 3),(31722,.vote 3 4),(8929,.both 1 2)],0x10000000f55cafc110000000c0c4e23d10000000b1f9ef0a10000000da7a9300100000008fb258b010000000ad8f5de0100000006900312c10000000b1f9ef0a100000006a71254010000000b6ab9efe10000000721c724a10000000b2902508100000006a7125401000000096bce09e10000000522db3ea10000000926f54a9100000004fd4dbf0100000002fe61d90100000001feebe60100000006ab6f8b0100000002fe61d9010000000522db3ea100000001feebe601000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,23],⟨[0],[]⟩⟩,[(8918,.height 5),(8918,.height 6),(50114,.vote 2 3),(29853,.vote 3 4),(2197,.both 1 2)],0x10000000f0a4a4c510000000e3b3d87110000000c806cc8210000000b9f4c42a100000008f85072010000000aed3776f100000008398455c100000009673a9dc100000006a4f938010000000b0db4c4510000000883d7402100000009673a9dc100000006a4f93801000000090f6a005100000006858c7c210000000780f9b82100000004fbbaea0100000002fd70260100000001fe4ac40100000002fd70260100000001fe4ac401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,1,15,25],⟨[0],[]⟩⟩,[(14341,.height 5),(14341,.height 6),(55533,.vote 2 3),(1443,.vote 5 6),(9119,.gap 1 3),(5222,.nested 2 3)],0x100000013a17ad3c100000010ed8e42410000000ee33455c10000000f9c901e010000000a7374fe0100000016006acdc10000000fe233440100000010767cb1010000000ad89cfd01000000116f7236410000000ceb874b810000000d66bd0b0100000008416c6081000000129cda66110000000cb5a7ca810000000d62a81f0100000008416c608100000004cee5dd010000000334993e010000000ac85274c10000000644678a0100000006d8b0f7010000000334993e01000000000000000,0x800808000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,27],⟨[0],[]⟩⟩,[(12688,.height 5),(12688,.height 6),(57379,.vote 2 3),(4557,.vote 5 6),(11649,.gap 1 3),(1040,.nested 2 3)],0x1000000118ebe8a810000000df9c08a810000000c787549810000000f20248e0100000009afa02e01000000133741d5810000000d0d7228010000000f5d9ed60100000009ed0bd0010000000fb9a8d9010000000afae22e810000000d3c3cea8100000007da8a7c8100000010ed269f010000000acf94fa010000000d4b2c288100000007da992281000000044105100100000002d6036001000000048b68080100000002d6036001000000000000000,0x80440400000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,29],⟨[0],[]⟩⟩,[(11526,.height 5),(11526,.height 6),(59686,.vote 2 3),(5735,.vote 5 6),(8527,.gap 1 3),(2999,.nested 2 3)],0x1000000104eaf0e210000000dda74c2e10000000c5057d1210000000d54df118100000009035e860100000011996818210000000c6e5bd6810000000d7fc5bc010000000904549e010000000eb23dd9a10000000ad0f48a010000000be25e6f810000000766ed51810000001029bcbe010000000ad0f48a010000000c17cedb010000000766ed518100000003dd48d601000000029385e40100000005c5341001000000029385e401000000000000000,0xc000000000,5⟩,
  ⟨⟨[0,0,1,1,1,15,31],⟨[0],[]⟩⟩,[(10860,.height 5),(10860,.height 6),(44858,.vote 2 3),(14558,.vote 3 4),(8003,.both 1 2),(10860,.nested 2 3)],0x100000010422d1bb10000000d76cb8b710000000c4cdabee10000000cb7809411000000087ef31c010000001178e21fb10000000c4cdabee10000000cd7f518e100000008176170010000000dd4c313b100000009df70b6e10000000a4a168c1100000006118914010000000f0b7817b100000009df70b6e10000000a6a8b10e1000000061189140100000003a41f0c01000000026d6a0801000000026d6a0801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,1,15,47],⟨[0],[]⟩⟩,[(8463,.height 6),(32413,.vote 1 2),(50741,.vote 2 3),(8287,.vote 4 5),(96,.wait 4 5 4)],0x10000000874b177010000000787cce6010000000695edfd0100000006946d730100000005a50bb6010000000695edfd0100000005a50bb60100000005a50bb60100000004b5a9f901000000077dcd0801000000059f098e0100000004afa7d10100000003c0461401000000059f098e0100000003c046140100000003c046140100000002d0e4570100000001f0460a0100000001e441ba010000000006022801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,1,15,63],⟨[0],[]⟩⟩,[(21370,.height 6),(6883,.vote 1 2),(71747,.vote 2 3)],0x10000001442975581000000131b34700100000010b7cde2010000000e546754010000000bf100c6010000000f7bca39810000000bf100c6010000000bf100c601000000098d9a380100000011df30c7810000000e546754010000000bf100c601000000098d9a38010000000d1863ab81000000098d9a3801000000098d9a3801000000072a33aa01000000072a33aa0100000004c6cd1c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,1,17],⟨[0],[]⟩⟩,[(4156,.height 1),(32537,.height 5),(11437,.gap 1 4),(12474,.nested 2 3),(22453,.nested 3 4),(16945,.successor 4)],0x10000001be199f3c100000012a81c0561000000132b0d23a1000000132b164b610000000b9df59e41000000132b1adf410000000b9dfb1c810000000b9e061901000000053a45a801000000186571ec610000000faee172c10000000faeec6f4100000008b678abe10000000faef1ed8100000008b67d3fc100000008b6866781000000037c2e70010000000faef76bc100000008b681d3a100000008b68afb61000000037c32198100000008b68f8f41000000037c35c301000000037c3d1601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,19],⟨[0],[]⟩⟩,[(32064,.height 5),(12757,.vote 2 4),(14913,.nested 2 3),(26844,.nested 3 4),(13422,.successor 4)],0x100000019002b4c6100000017d57ff2a100000016ead1366100000010aad0b0010000000de3ade80100000010aac5b3810000000e956b9d81000000085568580100000006400e420100000016ead1366100000012c01a4b410000000de3ade8010000000a6ac26e010000000de39d6d410000000a6ab4b26100000006400e4201000000042ab42c010000000a6ab4b261000000042ab42c01000000042aa92f81000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,1,1,21],⟨[0],[]⟩⟩,[(34987,.height 5),(2893,.vote 2 3),(5266,.vote 3 4),(17494,.gap 1 4),(4373,.nested 2 3),(17494,.nested 3 4),(17494,.successor 4)],0x10000001bbbc3ac410000001204dfb0e100000012a14eb021000000158171ebc10000000daf6fe20100000011e2ac46210000000958e442e10000000d089c5d0100000005dd6fad01000000181c2769410000000ec855ac41000000119885f58100000009c68042410000000e7585b8c1000000071637b28100000009c6771a8100000003e8f51e0100000009c69291c100000003e90b170100000003e903c401000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,1,23],⟨[0],[]⟩⟩,[(29041,.height 5),(15447,.vote 2 3),(25057,.vote 3 4),(5191,.gap 1 4),(15112,.nested 3 4),(10151,.successor 4)],0x10000001970c2d88100000015a469f2810000001488925f810000001364f29c810000000ec70426010000000c4bb28c010000000871b7a88100000009e501b501000000065548d4010000001506db79810000000fccec7d010000000f6d84a9010000000a8e3c760100000009e51404810000000655577a01000000077e5f84010000000438e4fc010000000438e4fc01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,25],⟨[0],[]⟩⟩,[(3074,.height 1),(34659,.height 5),(2043,.successor 0),(16814,.gap 1 4),(15910,.nested 2 3),(12728,.nested 3 4),(14771,.successor 4)],0x10000001a19d725c1000000118d8975810000001153126b0100000011c800800100000008e40040010000001872f788410000000ed14ac3810000000ed155c00100000006ab0030010000001872f788410000000ed14ac3810000000ed155c00100000006ab0030010000001400f593810000000b1cf728410000000b1d00500100000004720020010000000b1cf728410000000471f8cd010000000472002001000000000000000,0x4,4⟩,
  ⟨⟨[0,0,1,1,1,27],⟨[0],[]⟩⟩,[(31560,.height 5),(7215,.vote 2 3),(19145,.vote 3 4),(19127,.nested 2 3),(15302,.nested 3 4),(7651,.successor 4)],0x10000001a980d05e100000019a1cba42100000017ec0246e1000000100847cd010000000d5c3d0e010000001560524e8100000011d04225c10000000ab02afc010000000804203d01000000156062c94100000012b45635810000000ab03423c1000000080427900100000011d04225c10000000d5c3127210000000804203d010000000558157e01000000055811d481000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,1,29],⟨[0],[]⟩⟩,[(31704,.height 5),(2074,.vote 1 2),(12294,.vote 2 3),(4150,.vote 3 4),(7407,.successor 0),(19556,.gap 1 4),(5926,.nested 2 3),(4741,.nested 3 4),(12148,.successor 4)],0x100000015ce49db610000000ffe7e00a10000000dcf0a65e1000000122e03eae100000009700d376100000014d85d29510000000acfc2c0c10000000e91f1b901000000068e729e0100000014fea1c3010000000c9565bc010000000e920715c1000000068e84ed8100000010f730b08100000008365d91010000000aed821c01000000045f00d801000000045f00d801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,1,31],⟨[0],[]⟩⟩,[(22341,.height 5),(18082,.vote 2 3),(59577,.vote 3 4)],0x100000013f972f80100000013f972f801000000117a4499010000000efb163a010000000c7be7db010000000c7be7db0100000009fcb97c0100000009fcb97c01000000077d8b1d010000000efb163a010000000c7be7db0100000009fcb97c01000000077d8b1d0100000009fcb97c01000000077d8b1d01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,1,1],⟨[0],[]⟩⟩,[(12834,.height 6),(14855,.vote 2 3),(14266,.vote 3 4),(19159,.vote 4 5),(11526,.vote 5 6),(540,.successor 1),(2798,.nested 2 3),(5864,.both 3 4),(8822,.both 4 5),(9336,.nested 5 6)],0x10000000ce606c6410000000cc2b2bdc10000000bb9c0d04100000008fd6ab48100000007d12d39c10000000813f4374100000006a508439100000005dcef8bc100000004b0ba8c4100000006e5d5a9d10000000640f39cb100000003e899f2f100000003e8a307f100000002586183c10000000709383d2100000006a50aad61000000044cc6cfa100000003e8a1bb21000000044ccfe4a100000003849d58a1000000029b2b208100000001f459fbf100000003e89b8ac100000001f452594100000001f45b6e4100000000c8283c010000000899297c4100000007d0f7a4410000000578b5a68100000004b08c49c100000004f353474100000003e87b7191000000032062b9c1000000025841d84100000003e87e8e7100000001f4355cf100000001f43e71f100000000c8110bc10000000514dcc76100000004b0b3754100000002bc79fd610000000258592681000000029b20240100000001f450d431000000012c381c6100000000c81fc0c1000000025854330100000000c819a50100000000c820e901000000000000000,0x1c6830e10300724010000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,2,1,2],⟨[0],[]⟩⟩,[(9892,.height 6),(14563,.vote 2 3),(15856,.vote 3 4),(25583,.vote 4 5),(14482,.vote 5 6),(2002,.nested 2 3),(4197,.both 3 4),(5954,.both 4 5),(7470,.both 5 6)],0x100000008f01bfcd100000009f6e8fda100000008ea37972100000006535645b10000000603560be100000005dc8bace1000000051f0d9f910000000445c2459100000003aba637a1000000058886d4f100000004c372ac21000000030f142481000000030f02352100000001e33673810000000565fe09d100000004e2ec725100000003586c70b100000002eda3be01000000032d42b83100000002aca40bb100000001da0c8e9100000001878a8fa100000002ed9fc281000000018791899100000001877f9a3100000000aa012ac1000000064fe29281000000059831c161000000035b5160e100000002cc0989f100000001ada2b761000000033c33060100000002cc1f729100000001661139a10000000165ff4a41000000008f341e01000000035b61496100000001adb506e10000000166073ef1000000008f3a7b6100000001adb1d741000000008f401021000000008f31b701000000000000000,0xe68001d4f4c80007003ce3d29080200000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,1,3],⟨[0],[]⟩⟩,[(9832,.height 6),(14933,.vote 2 3),(16468,.vote 3 4),(26141,.vote 4 5),(14210,.vote 5 6),(1879,.nested 2 3),(3939,.both 3 4),(5588,.both 4 5),(7011,.both 5 6)],0x1000000090fef2f5100000009e9185c2100000008fab9a841000000067ce8d691000000062225814100000005fdc028f1000000053c398ed1000000047048025100000003cff6dec10000000579de7ed100000004ceb619a1000000032d542881000000032d461f81000000020438fb210000000576646e2100000004bd368bb10000000369c7a6c100000002e6be1a21000000033bf0097100000002b196c22100000001f3c5c1b10000000196a966d100000002e6ba64e10000000196ae90b10000000196a087b100000000bee7b4e10000000540331fe1000000032686adc100000002a00e95c100000001933fc02100000002a01cb881000000015010e451000000015002db51000000008669916100000003268cda61000000019349f9a1000000015006aa5100000000866c9d610000000193470241000000008670bee10000000086658481000000000000000,0x734000ea7a48001c00f38f1440802000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,1,5],⟨[0],[]⟩⟩,[(7850,.height 6),(20498,.vote 2 3),(19099,.vote 3 4),(26580,.vote 4 5),(14458,.vote 5 6),(398,.both 1 2),(2032,.both 3 4),(3786,.both 4 5),(5299,.both 5 6)],0x10000000852089b21000000084a626db10000000781293781000000065ec01e81000000058ddb4f6100000003fc5bc5c1000000034122f031000000044014d7c1000000036f2a9d21000000040a51da21000000037f83531100000002dca3e49100000001caa66e1100000001cd4b50e100000003fc4d49f100000003bdf5931100000002e4ca091100000002a66ce6b10000000241265af100000001bd1a018100000001e04bf781000000016e5c716100000002090ac931000000016e577b1100000000d0ff4a3100000000a84162e1000000036999e19100000002ecd5c3e100000001f32ffdb100000001766674810000000138006d61000000007cc88b2100000001b4dbfaa100000001767c228100000000bb3aa1e1000000007cd55e41000000007cd16601000000000000000,0x1200038a81901e0e12000072001e787810040100000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,2,1,7],⟨[0],[]⟩⟩,[(8102,.height 6),(19968,.vote 2 3),(19307,.vote 3 4),(28198,.vote 4 5),(13442,.vote 5 6),(2008,.both 3 4),(3740,.both 4 5),(5236,.both 5 6)],0x10000000845bfae8100000008bec7a94100000007e1fd89810000000647f4018100000005cc05380100000004701cc18100000003baf93cc1000000044a28548100000003a0078201000000046f33284100000003d00ce6c10000000305683c81000000022058ea4100000001ef61cb010000000493eeaba100000003e4d765810000000349fd27c100000002b6e61aa1000000026e7ad20100000001f441a3c100000001ef122dc100000001829e704100000002355c51c10000000182b2c361000000010100544100000000ba03d08100000002e3f5f6010000000171fc108100000001345eb341000000007b5a2a010000000171e77801000000007b47bc81000000007b57ff01000000000000000,0x80e50007870200000e403c70f00100400000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,1,9],⟨[0],[]⟩⟩,[(3233,.height 4),(7756,.height 6),(23950,.vote 2 3),(21643,.vote 3 4),(27744,.vote 4 5),(9003,.vote 5 6),(2586,.nested 2 3),(1074,.successor 3),(3011,.both 5 6)],0x10000000af4cfd9410000000ad8c0773100000009d5e8db210000000810e7b56100000006f200b741000000080e5819a100000006a85a588100000005ef651a4100000004c70fa66100000004b296b451000000040c3e4b41000000029a4d2f5100000003fb32c601000000027664bea1000000057e4995710000000521ca6271000000035355b67100000002f6d6837100000004289655d100000003790490d100000002a13c165100000001fda44b91000000029a4ffd7100000001285a847100000001fd9b23d100000000deb83ce10000000493772621000000039cd5837100000002e3e04531000000022ae6efc100000001ce662dd100000000b8f444e100000002689a578100000001ce72d74100000001157d990100000000b8fe660100000000b8f71301000000000000000,0x954e00030600769c8483b4e60c1a01d342000c000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,1,11],⟨[0],[]⟩⟩,[(5718,.height 5),(4985,.height 6),(22814,.vote 2 3),(21868,.vote 3 4),(27739,.vote 4 5),(11023,.vote 5 6),(2455,.nested 2 3),(539,.successor 3),(2859,.both 4 5)],0x10000000ad768a9410000000ae893dc6100000009d757bda10000000824fe46e10000000718e72f610000000843ca76a100000006e87787a1000000062cda61a1000000050a0f05a100000004a6aac3c100000003ed3dabf1000000028e09a3e100000004330570f100000002ac6bf5e1000000059cef0fc100000004f4ad2b11000000039a22bb4100000002e5daaab1000000049cae1261000000038c6c199100000002e48297610000000219864251000000028e03fa81000000012ecf880100000002197f2ea100000000fe66f401000000036e0f31a1000000020eda29a100000001b7040ef100000000af9e0de100000001b7040ef100000000af9e0de100000000af986481000000000000000,0x948e000210069810874c861406980000c000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,1,13],⟨[0],[]⟩⟩,[(8062,.height 6),(529,.vote 1 2),(21668,.vote 2 3),(21776,.vote 3 4),(29067,.vote 4 5),(10850,.vote 5 6),(185,.both 1 2),(137,.nested 2 3),(2699,.both 4 5),(5028,.both 5 6)],0x1000000092b95ec5100000008f1a14e71000000081c359ac1000000072ad1e491000000062ae5b6610000000558138c31000000045b7cf2410000000540be074100000004399396210000000351840ea100000002cefd5fe10000000252ad03a100000002625637e1000000022b452d610000000471823c8100000003f12a59f100000002f88b22c100000002a59e05f10000000307b001d100000002450ce8a1000000025417641100000001c2ad8e7100000001ace73761000000010724ed41000000010ef9876100000000c2c0ce8100000002971b348100000001f1512aa100000000a5c3906100000000f8b24b9100000000a5ca09e1000000000000000,0x341c002030600001d401d33060820040000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,2,1,15],⟨[0],[]⟩⟩,[(7815,.height 6),(26837,.vote 2 3),(20511,.vote 3 4),(27737,.vote 4 5),(9481,.vote 5 6),(2661,.both 4 5),(4958,.both 5 6)],0x100000008b16f8ce100000008bd647ec100000007e83ac42100000006d236f00100000005fdd12921000000051b0774a1000000043103a54100000004f2fe53210000000413678e210000000344a5740100000002c135f77100000002469a0a4100000002469a0a41000000021423de61000000046980811100000003df3733d1000000032dc26d1100000002984821b100000002d06c6e71000000022ecb85b1000000024094f12100000001b2bb709100000001a31f816100000000ffa4eb6100000000ffa4eb6100000000b854aac100000001ea698de100000000a37a88e100000000a3747c21000000000000000,0x1291c00200001a60421da730c34190040000400000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,1,18],⟨[0],[]⟩⟩,[(3645,.height 5),(8048,.height 6),(16297,.vote 2 3),(21675,.vote 3 4),(28043,.vote 4 5),(8589,.vote 5 6),(1708,.successor 1),(2916,.nested 2 3),(6112,.both 3 4),(2967,.successor 4)],0x10000000b3b8fc0010000000bc8c1f1010000000a6b0e040100000007f954c8010000000728cfa601000000079ec4cc0100000006a0f24f810000000587ab5e0100000004b722d60100000008ed5b978100000007668c768100000004e047e98100000004e043aa0100000003160afa0100000005dce5b0010000000574acbb01000000036b3c46010000000302ffeb01000000036b38e00100000002edf4d40100000001ca246a010000000161e4a90100000004799637010000000270261481000000027021d5010000000122bcb6010000000508510b010000000412e04501000000020970228100000002096be30100000000d0918e010000000271bb760100000000d094f40100000000d0918e01000000000000000,0x26a690e0014d5430010000000,7⟩,
  ⟨⟨[0,0,1,1,2,1,19],⟨[0],[]⟩⟩,[(3596,.height 5),(7787,.height 6),(15660,.vote 2 3),(18919,.vote 3 4),(30049,.vote 4 5),(10011,.vote 5 6),(1838,.successor 1),(2877,.nested 2 3),(6029,.both 3 4),(3233,.successor 4)],0x10000000ae07ebe510000000b6bc0b3610000000a12bfc72100000007a978adb100000006dbb7c961000000074bcc3101000000064f291b4100000005403a0e910000000472773d21000000087927b6210000000704bf2671000000048dce02e1000000048de27de100000002d6edc00100000005bbae40510000000554d12d2100000003526bf7b100000002eb8cf76100000003527c5a1100000002d275259100000001b6f12091000000015010332100000004493d2eb10000000246df0de10000000246f388e1000000010494fc010000000404b7adb10000000202598ce100000002026e07e100000000cdc3c8010000000269358fc100000000cdb70f2100000000cdc77181000000000000000,0x10a6d2860049b4a180080000000,7⟩,
  ⟨⟨[0,0,1,1,2,1,23],⟨[0],[]⟩⟩,[(3958,.height 5),(6326,.height 6),(22964,.vote 2 3),(21313,.vote 3 4),(29355,.vote 4 5),(8710,.vote 5 6),(1319,.successor 1),(3687,.both 3 4),(2368,.successor 4)],0x10000000a9dc54f710000000affac95e100000009bb6f36e100000007f655d8110000000713f12e2100000005c023a2b100000004ddb06761000000054ee660b1000000046c732561000000073cf0d89100000005f8bac241000000046c647a310000000318acce0100000002a76f8c01000000054ee6377100000004ddcd60e10000000389f144110000000318c9dc2100000002363c004100000001c5073db100000001c4fc50b10000000153c657610000000389e9dc7100000002363230310000000153b7c60100000000e27a8401000000023632303100000000e27a840100000000e27a6f61000000000000000,0x104a1000494830040000000,7⟩,
  ⟨⟨[0,0,1,1,2,1,27],⟨[0],[]⟩⟩,[(4215,.height 5),(6238,.height 6),(19228,.vote 2 3),(20002,.vote 3 4),(33783,.vote 4 5),(11814,.vote 5 6),(3372,.nested 2 3),(1349,.successor 3)],0x10000000ada5e35010000000acbe4270100000009df8ac8010000000806d0b701000000070bfd4a01000000089c551501000000075b919a81000000062e16a60100000005299ef601000000062e254c010000000541cbed01000000035f6d990100000005165670010000000320af960100000004f969a70100000004772dcf0100000003170b53010000000294cf7b0100000004386fcc01000000036aa72201000000022f806c0100000001a3a05101000000035f6d9901000000017d0f4501000000028b2b38010000000117c03601000000025af5e90100000000f12f2a0100000000f12f2a01000000000000000,0x1400001208ca5080a00060000000000,6⟩,
  ⟨⟨[0,0,1,1,2,1,31],⟨[0],[]⟩⟩,[(4873,.height 5),(4873,.height 6),(18917,.vote 2 3),(26035,.vote 3 4),(34678,.vote 4 5),(10625,.vote 5 6)],0x10000000ae45a5c010000000ae45a5c0100000009cd84860100000008b6aeb001000000079fd8da0100000007146def0100000005fd981901000000068903040100000005722d2e0100000005b7e2a38100000004a10ccd8100000003cfec6d0100000003cfec6d010000000344818201000000045b57580100000003cfec6d01000000034481820100000002b916970100000002b9169701000000022dabac01000000022dabac0100000001a240c10100000002b916970100000001a240c10100000001a240c1010000000116d5d6010000000116d5d601000000000000000,0x801210004000400000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,2,1,33],⟨[0],[]⟩⟩,[(5262,.height 2),(35411,.height 6),(575,.successor 1),(10948,.gap 2 5),(12968,.nested 3 5),(15635,.both 4 5),(19201,.successor 5)],0x100000023063ea2f10000001d4f0ff2a10000001cfc4ec5f100000018c233e52100000013ed749c4100000018c233e52100000013ed749c410000000fb35458910000000c13c0ac010000001416e151c100000013ed83c3310000000c13d2dab10000000c13d2dab1000000056f5348e10000001cfc535071000000195cb8fd8100000013ed776271000000104de0175100000013ed776271000000104de017510000000c13c7d341000000090eccc711000000104df24601000000090edbee01000000090edbee01000000039f8b2c0100000013ed776271000000104de017510000000c13c7d341000000090eccc7110000000c13c7d341000000090eccc711000000056f4ab271000000039f7f0ce1000000090edbee01000000039f8b2c01000000039f8b2c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,1,35],⟨[0],[]⟩⟩,[(5960,.height 2),(35654,.height 6),(10610,.gap 2 5),(13256,.nested 3 5),(15436,.both 4 5),(19084,.successor 5)],0x10000002377001c810000001e38a4a2810000001da148ddc10000001903639b81000000145ee758210000001903639b81000000145ee758210000000ffe0915410000000c588f5c0100000014aa8d3b01000000145edd58c10000000c58835cc10000000c58835cc1000000058e3ee98100000020172d2b7100000019ed0e432100000015795ed58100000010aab0bd4100000015795ed58100000010aab0bd410000000cb5a2cda1000000094265856100000010aaa4be0100000009425b860100000009425b860100000003b4249c0100000010aab0bd410000000942658561000000094265856100000003b42c9b8100000009425b860100000003b4249c0100000003b4249c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,1,37],⟨[0],[]⟩⟩,[(36949,.height 6),(6627,.vote 4 5),(667,.successor 1),(667,.gap 2 5),(18808,.gap 3 5),(18141,.both 4 5),(18141,.successor 5)],0x10000001f500c41e1000000197be79f9100000019a20679f10000001cb9ea8821000000171efa0131000000156dd9a821000000112690972100000012eacd2f610000000eb6995f610000001113895271000000112699ea010000000e034c7f510000000898111ae1000000064e4465210000001ce68efb91000000177e7b9561000000171f184e9100000012eadb2bb1000000126a66c2f10000000e2fd050b10000000e035128c10000000a8275e0610000000e2fde4d010000000a828188010000000674783a01000000043433d0010000000e035128c10000000a8275e061000000064e490e9100000004342a7d21000000043433d001000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,2,1,39],⟨[0],[]⟩⟩,[(36827,.height 6),(8585,.vote 4 5),(19066,.gap 3 5),(17761,.both 4 5),(17761,.successor 5)],0x10000001ee96418010000001991dc1e710000001991e40e710000001cc7e6f3a1000000177066ea1100000015043bf941000000110bf1134100000012e2bed4e10000000eea73eee1000000110be78cd1000000110beab9a10000000e349470910000000885f6280100000006647903a10000001cc7d3e6c10000001770570a0100000018b56ffbc1000000132d6184710000001266a98b110000000e34968e710000000e9fb96f310000000aa771b6010000000e348d08010000000aa769c601000000066472aa010000000442f71c010000000aa771b6010000000442fd75a10000000442f71c01000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,1,2,1,41],⟨[0],[]⟩⟩,[(5329,.height 2),(39238,.height 6),(763,.successor 1),(16195,.gap 2 5),(20761,.both 4 5),(17715,.successor 5)],0x100000023479607410000001de2adfb310000001cdd76a571000000180dda6881000000133e44c38100000020dfcf1ca10000001a75afbad100000014d8dbaeb10000001009431c0100000013c0e14891000000133e45bce1000000099f1b6c41000000100944921100000007375481a100000020dfd208c10000001a75b22a4100000014d8dcfb310000001009443ef10000001a75cc87d100000015a62aecf1000000100949f0c10000000c06f4e4c1000000100945b5010000000737557b010000000c06f61c8100000004cf8e520100000010095fe9c10000000c0707344100000007376af75100000004cf9bfea100000004cf9cf801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,1,43],⟨[0],[]⟩⟩,[(5355,.height 2),(39765,.height 6),(16619,.gap 2 5),(20469,.both 4 5),(17792,.successor 5)],0x100000023a006c2210000001eaa680d510000001d7802a3f100000018388dc86100000013a54eea61000000212b5df9210000001b0359daf10000001534eee6b1000000105f16cf01000000143e88653100000013a556a84100000009d2a4de21000000105f226bd1000000075dfc1521000000212b4940c10000001b034896a10000001534e53b51000000105f0ec0310000001c79f9e4510000001619ffdc3100000010da8757110000000c474bed21000000105f1a5d01000000075df52d010000000c47559a8100000004e94e1e010000000c475e3ca100000004e955062100000004e95cc401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,1,45],⟨[0],[]⟩⟩,[(38118,.height 6),(5944,.vote 4 5),(4803,.successor 0),(774,.successor 1),(13016,.gap 2 5),(21073,.both 4 5),(16270,.successor 5)],0x10000001f3d6326810000001aca1d3641000000197da22ff1000000186aae42c1000000138895d8c10000001e688ec7a1000000186418b49100000015f99b38e1000000111782cee10000001105d10ea10000000f7fb6597100000009c44ba9810000000d6745bd810000000753389fa10000001e5d7a3ca100000018537d465100000015293ec3b1000000104729eb7100000018e2523cd100000013ac13537100000010471a78c10000000c355f31810000000d6748340100000007533a98010000000a3c02a80100000004e227100100000007532af5d100000004e22517a1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,1,47],⟨[0],[]⟩⟩,[(38513,.height 6),(6789,.vote 4 5),(4616,.successor 0),(13097,.gap 2 5),(20800,.both 4 5),(16184,.successor 5)],0x10000001f8eebdb810000001b5db4f0010000001a13859801000000189cd9d28100000013f6aa52810000001e9c47e40100000018ded95481000000161e0413010000001177d4930100000011625df2010000000fd62ab30100000009fb5642810000000da41b7e01000000077c8083010000001e9c50ae0100000018cbad8de1000000158cc63d0100000010a2e6cf0100000019a5f50f01000000140d387e0100000011205db4810000000c7a2cbd810000000da41f2781000000077c8371010000000a69ee070100000004fdacf60100000004fdaa0801000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,2,1,51],⟨[0],[]⟩⟩,[(1095,.height 2),(41209,.height 6),(20883,.gap 2 5),(17582,.nested 3 5),(19232,.successor 5)],0x10000001fede824410000001f8f7e38410000001d792772c1000000161ac9e70100000013a6093581000000161ad13a0100000013a61088810000000c47bfce0100000009d2ff1c810000001d1abd86c10000001b0466c141000000105fc19981000000105fcc9601000000075e3e6b010000001d794fbb410000001b048b604100000013a62a2b01000000105fd2b08100000013a6317e01000000105fddad0100000009d3116c01000000075e4d1101000000161b0828810000000c47deeec10000000c47e8168100000004e988b6010000000c47f13e4100000004e990090100000004e9975c01000000000000000,0x10,4⟩,
  ⟨⟨[0,0,1,1,2,1,55],⟨[0],[]⟩⟩,[(35680,.height 6),(5327,.vote 3 5),(21590,.vote 4 5),(1722,.gap 2 5),(23213,.gap 3 5),(12467,.successor 5)],0x10000001d7f86eb010000001c43f6018100000019b409bf0100000019f117a101000000160cf4a48100000012bc889901000000100bccae010000000f90a1eb010000000cf88827010000001836bc3881000000159e9b21810000001228ca55010000000adb9ccf8100000007c8549f01000000184f7f5501000000159ebc170100000014c108b801000000114b8744010000000d8c725d010000000adbaf1f010000000a60845c0100000007c863450100000011be7bfa010000000cf8a57301000000082aebe1010000000530422e010000000530422e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,1,59],⟨[0],[]⟩⟩,[(47618,.height 6),(2629,.vote 4 5),(33169,.gap 2 5),(16584,.successor 5)],0x100000023bf56eb810000002399bee5810000002021db17810000001565abef8100000011c8301b81000000204776c7010000001ca9faf30100000011edcbcb010000000e504ff7010000001fb10bb2810000001c3927e4810000000ddf7ce88100000017d67290010000000a679cc4010000001fb12ca8010000001c3948da0100000011577306010000000ddf8f38010000001c3948da0100000017d683a7010000000ddf8f38010000000a67ab6a0100000017d683a7010000000a67ab6a0100000011f0280a8100000006efc79c010000000769f20601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,1,63],⟨[0],[]⟩⟩,[(32825,.height 6),(55590,.vote 4 5),(7723,.gap 2 5),(3862,.successor 5)],0x10000001c7c2936810000001c0da6328100000018d104120100000016a89fb781000000136bf50b81000000193f82340100000015945d0f81000000136bf8b501000000102f4e09010000001602c8e20100000012c62589010000000cf29fb3810000000f1b040e0100000009b5f8b10100000016712d618100000012c60f9001000000102f30bd010000000cf28d640100000012c60f90010000000f1af1be810000000cf28d640100000009b5ea0b010000000f1af1be8100000009b5ea0b010000000b6fd3ed01000000067946b201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,2],⟨[0],[1]⟩⟩,[(952,.height 0),(34676,.vote 0 1),(19614,.vote 1 2),(14885,.vote 2 3),(11310,.vote 3 4),(13425,.vote 4 5),(181,.nested 2 3),(380,.both 3 4),(463,.nested 4 5),(4114,.late 1 6)],0x10000000481117f8100000004006e8741000000039179da8100000002f8291f810000000299a985810000000242d36b4100000001d5a20681000000021583b00100000001aecb66010000000104d294810000000111c25f8100000000eae1c90100000000eacddd0100000000d0e972010000000054540641000000004dd412810000000026ed2f810000000020656561000000000cf882010000000026ee3f410000000026ea8c81000000000cfc2b81000000000cf23581000000000000000,0x61239e71932469a24180007efc894e47db26f4924867fbfc800ff7ffec954c7d5d6f5427fdfff6100ff9ff9ffcfff7fff7c8607e47df001006,37⟩,
  ⟨⟨[0,0,1,1,2,3,1],⟨[0],[]⟩⟩,[(11318,.height 6),(15892,.vote 2 3),(16395,.vote 3 4),(16074,.vote 4 5),(16755,.vote 5 6),(2541,.nested 2 3),(5326,.both 3 4),(7556,.both 4 5),(8142,.nested 5 6)],0x10000000ab52b07e10000000b9dca2a810000000aa663d0c1000000077e5368a100000007199769c100000006f1dfb4010000000608eca73100000004fd3ae2e100000004428a1c41000000064a85147100000005ae028151000000038cc17c51000000038cbd9f4100000002213eff810000000608f91421000000038ccfea110000000331e3222100000001c663bc91000000038cbea5c100000001c65d08f100000001c6592be100000000b5bb700100000006cda41fe10000000719baa0c1000000044c87f0a10000000442a9a9c1000000041af1f401000000038cdc9f3100000002812adae1000000022157cc41000000038cce812100000001c66ce45100000001c669074100000000b5c81f8100000004429a22c10000000221514b4100000001c668507100000000b5c78d410000000221437b0100000000b5c230c100000000b5bf1981000000000000000,0x11024c2020064420080000000,6⟩,
  ⟨⟨[0,0,1,1,2,3,2],⟨[0],[1]⟩⟩,[(2236,.height 2),(28920,.vote 0 1),(5528,.vote 2 3),(7296,.vote 4 5),(8414,.vote 5 6),(4635,.nested 0 1),(1853,.nested 2 3),(5968,.both 3 4),(9391,.both 4 5),(10603,.nested 5 6),(15156,.late 1 7)],0x10000000a982e56610000000e8fabb7310000000c36438cb100000007a1f09a8100000008a66ce92100000007a1dc200100000008a65350010000000598da7081000000061b155e210000000a34be034100000008243ed8f10000000516ab5591000000051691bc71000000030d92d6e100000007a1e30cd1000000049452489100000004943390d1000000028b3b73710000000516a9ad61000000028b5bb481000000028b421b6100000001048656010000000a0a768af100000008242a34b1000000051696bc2100000005167d2301000000030d825c2100000006a4e576c10000000516a97771000000028b5b7e91000000028b41e5710000000104862ae100000005169549d1000000028b4750f1000000028b2db7d10000000104760661000000030d9b018100000001048fd40100000001047b5981000000000000000,0x4000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,2,3,3],⟨[0],[1]⟩⟩,[(15341,.vote 2 3),(11143,.vote 3 4),(7971,.vote 4 5),(4960,.vote 5 6),(4414,.nested 2 3),(9251,.both 3 4),(13123,.both 4 5),(14140,.nested 5 6),(19657,.late 1 7)],0x10000001039ea9ef1000000111050db51000000117841ecb10000000b6f158d110000000c24e050010000000b23d556f10000000a7b421fa100000007dff73c31000000076607a18100000009bf2d76f100000009dd7a1ab1000000062a63cab1000000062a6de3d100000003b3078ee10000000a7b403911000000062a597df1000000058c95312100000003152d37b1000000062a746af1000000031535a19100000003153fbac1000000013baf6e010000000c54aebb810000000765f8a901000000062a5c1ea100000003b2f95781000000062a6c010100000003152d37b100000003153750d1000000013ba8b2e100000007660bf00100000003b2fe90610000000315365f71000000013ba7f1c100000003b3141ac1000000013baeace1000000013bb6c101000000000000000,0x2c0441084000,5⟩,
  ⟨⟨[0,0,1,1,2,3,5],⟨[0],[1]⟩⟩,[(21998,.vote 2 3),(19669,.vote 3 4),(15125,.vote 4 5),(11103,.vote 5 6),(534,.nested 2 3),(3838,.both 3 4),(6652,.both 4 5),(9081,.both 5 6),(12000,.late 1 7)],0x10000000b216c99a10000000bc07a76710000000b3886e641000000085aff8fe10000000803d09a2100000005fb318f210000000535b8ffd1000000059493348100000004cf1afc61000000058a7a50710000000569182f610000000401fd5c2100000002ce355c7100000002679807610000000602cd47110000000401dc6b5100000002abf0fca10000000200f182910000000334d33d310000000201053fb10000000133d4975100000000cd37f0a100000004bf83d51100000004cef0d7a100000002c64f6a510000000267732a810000000200f1829100000000cd282621000000026778654100000000cd22de4100000000cd32a8c1000000000000000,0x8000008004000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,3,7],⟨[0],[1]⟩⟩,[(21616,.vote 2 3),(20284,.vote 3 4),(15507,.vote 4 5),(9495,.vote 5 6),(551,.nested 2 3),(3956,.both 3 4),(6858,.both 4 5),(9362,.both 5 6),(12371,.late 1 7)],0x10000000b2ac678410000000c1d7953c10000000b9152c8c1000000084e618f4100000008433b7181000000062aacd701000000055f1032e1000000059965c2c100000004f52d858100000005b61d6e610000000593bb45c10000000421967e2100000002e4720e21000000027a98cc0100000006326a5d0100000004219d781100000002c12faee10000000210db0301000000034e0bac610000000210c78c31000000013d5cae2100000000d38cd74100000004f5081481000000027a86ffc10000000210b6640100000000d37f1d81000000027a8abc0100000000d388c4c100000000d3793281000000000000000,0x400000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,3,9],⟨[0],[1]⟩⟩,[(31752,.vote 2 3),(12200,.vote 3 4),(7016,.vote 4 5),(5602,.nested 2 3),(3247,.successor 3),(6523,.both 4 5),(12152,.both 5 6),(21508,.late 1 7)],0x1000000121d3751c10000001008070bc100000011386814510000000c44961cc10000000b467451710000000dcb7064210000000bbcf61c71000000096ddae4b100000007d346d24100000008515e3b61000000089b7cacd100000005376e9b51000000070afbde5100000003e9a0f3d10000000af49c63110000000642a42e31000000070b0e0fd100000003e9b01d11000000057a388b810000000258ef268100000003e9b134010000000190aae101000000096de219b100000007d34cd3c100000005d8a33e4100000004b1f42da100000003e9a6f5510000000190a2aee100000003e9b61e910000000190aecfe10000000190afaf01000000000000000,0x303400022911030320620800000000,7⟩,
  ⟨⟨[0,0,1,1,2,3,11],⟨[0],[1]⟩⟩,[(32821,.vote 2 3),(12736,.vote 3 4),(6775,.vote 4 5),(5446,.nested 2 3),(3157,.successor 3),(6341,.both 4 5),(11814,.both 5 6),(20910,.late 1 7)],0x100000012093e81410000000fe1267ca100000010b9d666f10000000c5a36b6410000000b0f4be5510000000d97efc5910000000b696436f1000000094b2538a1000000079b952181000000081646e1c1000000085e524771000000051260e25100000006d8da73f100000003cdccff010000000aa68c6351000000061604643100000006d8d3395100000003cdc6f8d10000000553496ee100000002484247e100000003cdcef6f1000000018584bbc1000000079b98431100000004908c2be100000003cdd02091000000018585a9e100000003cdca1a61000000018580d8210000000185873d01000000000000000,0x60500008a88818190041000000000,7⟩,
  ⟨⟨[0,0,1,1,2,3,13],⟨[0],[1]⟩⟩,[(30169,.vote 2 3),(20370,.vote 3 4),(15247,.vote 4 5),(7060,.vote 5 6),(4682,.both 4 5),(8723,.both 5 6),(13749,.late 1 7)],0x10000000e517572410000000e13f222410000000de938efe10000000b3ebc14410000000a8a6e048100000008c30b4341000000075fb75af100000008a14edbe1000000072ba3192100000004ec7ff4e100000004d89eb3510000000400ec6f910000000400ec6f9100000003a82878e100000006cfe8a5510000000490b8b11100000003d71a15a100000002fcd7936100000002e151787100000001c1ba6c7100000001c1ba6c71000000014446c0e100000004325738d1000000035eced681000000011f9af721000000011f98e841000000000000000,0x1000000010000900000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,3,15],⟨[0],[1]⟩⟩,[(31296,.vote 2 3),(19179,.vote 3 4),(17317,.vote 4 5),(4658,.vote 5 6),(4750,.both 4 5),(8850,.both 5 6),(13950,.late 1 7)],0x10000000ea2580e710000000dc8f094e10000000d9a4974410000000b841e5a710000000a2ee3098100000008e3e5e201000000077b5f6361000000089c6d4081000000074682fa8100000004ff053c6100000004ead5c7a1000000040ff8f8a1000000040ff8f8a100000003b5e41e8100000006e9618c4100000004a1c84d8100000003e57c81a10000000308061c0100000002ec2bcca100000001c858c4a100000001c858c4a100000001490b7941000000036b608ec10000000123cd2c010000000123c636c1000000000000000,0x200000008400008004000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,2,3,18],⟨[0],[1]⟩⟩,[(15313,.vote 2 3),(10623,.vote 2 4),(6819,.vote 3 4),(8921,.nested 2 3),(18698,.both 3 4),(8662,.successor 4),(11151,.late 1 6),(19813,.late 1 7)],0x10000001577dc933100000018c0a73f21000000166eb5bf610000000dcaa549c10000000db56ca3f10000000dcaa483010000000db56bab81000000088eb26381000000084ee799a1000000145e76e5d100000012b19042010000000b3751ed610000000b3750c341000000063b29d10100000010338693c100000008b947dbc100000008b947150100000003bd1d87410000000c76634e81000000063b2f5d51000000063b2e64e1000000027e10ba010000000d894a39210000000c76634e81000000063b2f5d51000000063b2e64e1000000027e10ba01000000077a3eb801000000027e152a41000000027e146381000000000000000,0x2404000000,5⟩,
  ⟨⟨[0,0,1,1,2,3,19],⟨[0],[1]⟩⟩,[(9887,.vote 2 3),(9933,.vote 2 4),(12168,.nested 2 3),(22671,.both 3 4),(10502,.successor 4),(12168,.late 1 6),(22671,.late 1 7)],0x10000001673ece7310000001b12540f91000000186faa70310000000e818130a10000000ef59729610000000f2f7e6c410000000fcf13b3f10000000910e980410000000910ebd571000000180e07c151000000156b5924210000000c3d5cc9910000000d4258a30100000006ccb7c781000000117779abe1000000091108ce010000000a3308dbc100000004146f45610000000e7322377100000006cccfebf100000007a64c768100000002b850d6010000000e730fe7f100000006ccbd9c7100000007a63a270100000002b842300100000008d6fdbcc100000002b8558061000000036652bc01000000000000000,0x4890000,5⟩,
  ⟨⟨[0,0,1,1,2,3,23],⟨[0],[1]⟩⟩,[(25223,.vote 2 3),(31333,.vote 3 4),(10147,.both 3 4),(4701,.successor 4),(8784,.late 1 6),(17703,.late 1 7),(2109,.slope 5 6)],0x1000000151d5e1a0100000014c3e2012100000012deba2ac10000000f071811210000000d6443bec10000000ae97b950100000009bd503bf100000008f0d2084100000007b929e2b100000010ec1dc7910000000f06fbd5a10000000a5dff31d100000007b91c2301000000057f68a1810000000d64477d610000000885a3b5a100000004dea9971100000003a6ffede100000009bd2e8f3100000006163dfe9100000003a6f42501000000026f4d6e0100000006163dfe91000000026f4d6e01000000026f4a90e1000000000000000,0x80080000000000,5⟩,
  ⟨⟨[0,0,1,1,2,3,27],⟨[0],[1]⟩⟩,[(12046,.vote 2 3),(26591,.vote 3 4),(10687,.nested 2 3),(9955,.both 3 4),(4612,.successor 4),(8578,.late 1 6),(22750,.late 1 7),(4780,.slope 5 6)],0x100000015fedafe31000000153eb048a100000013686ddbe10000000e87e68e410000000cb0917fc1000000129dec57c100000010078580610000000ada8e7941000000090ff451b100000012422de121000000106bf086d1000000090fe33ab10000000c19c04ac10000000620fc28010000000d6fb4a2e10000000776f05aa100000009f3f26871000000047a90e2e10000000a733c6041000000047a823ce10000000776ee4da100000002fc59d4010000000776ee4da100000002fc59d40100000002fc64d081000000000000000,0x2400000000000,5⟩,
  ⟨⟨[0,0,1,1,2,3,31],⟨[0],[1]⟩⟩,[(38958,.vote 2 3),(30653,.vote 3 4),(6059,.late 1 6),(18239,.late 1 7),(6090,.slope 5 6)],0x10000001132c07e010000000f83541dc10000000e41a64d810000000e7b94a0010000000b8a7a6f810000000ce3d8be010000000a2cace0010000000a2cace00100000007758102010000000ccc283fc10000000b8a7a6f810000000775810201000000077581020100000004be552401000000098119890100000006c9edab01000000056e57bc010000000412c1cd0100000006c9edab010000000412c1cd010000000412c1cd0100000002b72bde0100000002b72bde01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,2,3,35],⟨[0],[1]⟩⟩,[(17202,.height 2),(893,.successor 1),(16632,.gap 3 5),(16024,.both 4 5),(15739,.successor 5),(570,.late 1 4),(32941,.late 1 7)],0x10000001c18acce010000001e82047bc10000001e75be3c8100000014680ff60100000014e5c309c100000014680ff60100000014e5c309c10000000cb7731e010000000c9de32201000000151f02ac610000001525a6ad810000000cd1015f810000000cd1015f8100000005c4722d010000001aea1ee741000000114d5bb681000000114d5bb681000000099cbfbbc1000000114d60e601000000099cc40e01000000099cc40e0100000003d84e6c01000000114d5bb681000000099cbfbbc1000000099cbfbbc100000003d84af701000000099cc40e0100000003d84e6c0100000003d84e6c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,3,39],⟨[0],[1]⟩⟩,[(1738,.height 3),(4560,.nested 0 1),(18530,.gap 3 5),(18881,.both 4 5),(12933,.successor 5),(43358,.late 1 7)],0x10000001ce25a85a10000001ce25433f10000001ce25f307100000019accb95610000001a0d34c81100000013d2dd75a100000013d2e12c41000000109d4e8561000000109d523c0100000013d2d2059100000013d2d622a1000000109d41ad910000000ac35caf0100000007ee3246a10000001e973361d100000017cab23771000000134363fd710000000e29e659810000001343536f010000000e29d88d810000000a3366110100000006cceeb6010000000b536a20010000000487c991a10000000487be8801000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [] [0,0,1,1,2,3,39,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated30) (Vetted.all validated31)) (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34)))) (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.all validated36)) (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated40) (Vetted.all validated41)) (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44)))) (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.all validated46)) (Vetted.join (Vetted.all validated47) (Vetted.join (Vetted.all validated48) (Vetted.all validated49))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H1_R1.H1 := by
  intro tables d s pre c a b3 v high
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
  exact ⟨Or.inl rfl,Or.inr high⟩
